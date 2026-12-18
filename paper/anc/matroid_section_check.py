#!/usr/bin/env python3
"""Finite exact checks for the section reduction and the local coefficient matrix.

Run with Python 3.10 or later, without dependencies:
    python3 matroid_section_check.py

The small checks enumerate Boolean assignments, permutation-grouped terms,
and local coefficient columns. Additional seeded evaluations use GF(256).
All comparisons are exact. These checks do not estimate the compactness bound.
"""
from collections import Counter
from itertools import combinations, product
from random import Random

RNG = Random(141205)
TOTAL = Counter()


def verify(ok, message):
    if not ok:
        raise AssertionError(message)


# GF(2^8) in the basis 1,x,...,x^7 modulo x^8+x^4+x^3+x+1.
def multiply(a, b):
    c = 0
    while b:
        if b & 1:
            c ^= a
        a <<= 1
        if a & 256:
            a ^= 0x11B
        b >>= 1
    return c


MUL = [bytes(multiply(i, j) for j in range(256)) for i in range(256)]
INV = [0] + [MUL[i].index(1) for i in range(1, 256)]


def xor_sum(terms):
    s = 0
    for t in terms:
        s ^= t
    return s


def field_product(terms):
    x = 1
    for t in terms:
        x = MUL[x][t]
    return x


def square(n, value):
    return [[value(i, j) for j in range(n)] for i in range(n)]


def identity(n):
    return square(n, lambda i, j: int(i == j))


def add(A, B):
    return [[x ^ y for x, y in zip(a, b)] for a, b in zip(A, B)]


def matmul(A, B):
    return [[xor_sum(MUL[x][y] for x, y in zip(row, col))
             for col in zip(*B)] for row in A]


def shift(A, t):
    return square(len(A), lambda i, j: A[i][j] ^ (t[i] if i == j else 0))


def subset(n, mask):
    return tuple(i for i in range(n) if mask >> i & 1)


def masks(n, size):
    return tuple(sum(1 << i for i in c) for c in combinations(range(n), size))


def pairs(n, d):
    return [(i, j) for k in range(min(n, d) + 1)
            for i in masks(n, k) for j in masks(n, k)]


def minor(A, rows, cols):
    """Gaussian elimination over the binary extension field."""
    work = [[A[i][j] for j in cols] for i in rows]
    result = 1
    for j in range(len(work)):
        p = next((i for i in range(j, len(work)) if work[i][j]), None)
        if p is None:
            return 0
        work[j], work[p] = work[p], work[j]
        result = MUL[result][work[j][j]]
        scale = MUL[INV[work[j][j]]]
        pivot = [scale[x] for x in work[j]]
        for i in range(j + 1, len(work)):
            if work[i][j]:
                m = MUL[work[i][j]]
                work[i] = [x ^ m[y] for x, y in zip(work[i], pivot)]
    return result


def determinant(A):
    return minor(A, range(len(A)), range(len(A)))


def inverse(A):
    n = len(A)
    work = [a[:] + b for a, b in zip(A, identity(n))]
    for j in range(n):
        p = next((i for i in range(j, n) if work[i][j]), None)
        if p is None:
            return None
        work[j], work[p] = work[p], work[j]
        scale = MUL[INV[work[j][j]]]
        pivot = work[j] = [scale[x] for x in work[j]]
        for i in range(n):
            if i != j and work[i][j]:
                m = MUL[work[i][j]]
                work[i] = [x ^ m[y] for x, y in zip(work[i], pivot)]
    return [row[n:] for row in work]


def rank(rows):
    basis = {}
    for row in rows:
        for j in range(len(row)):
            if not row[j]:
                continue
            if j not in basis:
                scale = MUL[INV[row[j]]]
                basis[j] = [scale[x] for x in row]
                break
            m = MUL[row[j]]
            row = [x ^ m[y] for x, y in zip(row, basis[j])]
    return len(basis)


def q_matrix(R, d):
    """Q[U,V;T] = [U union V subset T] det R[T minus V,T minus U]."""
    n = len(R)
    sets = [subset(n, x) for x in range(1 << n)]
    return {(u, v): [minor(R, sets[t ^ v], sets[t ^ u])
                     if not ((u | v) & ~t) else 0
                     for t in range(1 << n)] for u, v in pairs(n, d)}


def boolean_transform(values, n):
    """Multilinear coefficients from Boolean values, or conversely."""
    out = values[:]
    for i in range(n):
        for t in range(1 << n):
            if t >> i & 1:
                out[t] ^= out[t ^ (1 << i)]
    return out


def local_check(n, d):
    while True:
        B = square(n, lambda i, j: RNG.randrange(256))
        Y = inverse(B)
        if Y is not None:
            break
    S = RNG.sample(range(n), RNG.randint(1, min(5, n)))
    s = len(S)
    R = [[Y[i][j] for j in S] for i in S]
    Q = q_matrix(R, d)
    # Compute the original complementary minors at every local Boolean point.
    points = []
    for t in range(1 << s):
        z = [0] * n
        for i, j in enumerate(S):
            z[j] = (t >> i) & 1
        points.append(shift(B, z))
    sets = [subset(n, x) for x in range(1 << n)]
    all_n = (1 << n) - 1
    F = []
    for u, v in pairs(n, d):
        values = [minor(P, sets[all_n ^ v], sets[all_n ^ u]) for P in points]
        F.append(boolean_transform(values, s))
    q = list(Q.values())
    verify(rank(F) == rank(q) == rank(F + q), "local row-space equality")
    TOTAL["local matrices"] += 1
    TOTAL["direct complementary minors"] += len(F) * len(points)
    # Test the effect of adding one diagonal coordinate.
    k = RNG.randrange(s)
    scalar = RNG.randrange(1, 256)
    D = [0] * s
    D[k] = scalar
    shear = q_matrix(shift(R, D), d)
    left = [RNG.randrange(1, 256) for _ in range(s)]
    right = [RNG.randrange(1, 256) for _ in range(s)]
    scaled = q_matrix(square(s, lambda i, j: MUL[MUL[left[i]][R[i][j]]][right[j]]), d)
    for (u, v), row in Q.items():
        for t, value in enumerate(row):
            x = value
            if t >> k & 1:
                x ^= MUL[scalar][row[t ^ (1 << k)]]
            verify(shear[u, v][t] == x, "diagonal shear")
            y = field_product(left[i] for i in subset(s, t & ~v))
            z = field_product(right[i] for i in subset(s, t & ~u))
            verify(scaled[u, v][t] == MUL[MUL[value][y]][z], "scaling")
            TOTAL["shear and scaling entries"] += 1


def random_instance(r, s, m, graphic):
    """Return primary and secondary tags and fixed surplus affine factors.

    Every tag is (block, coefficient bit mask, constant bit).
    The first r tags have unit coefficient columns. In the graphic cases
    these units are endpoint differences in the coordinates of a tree.
    """
    if not graphic:
        tags = [(i, 1 << i, RNG.randrange(2)) for i in range(r)]
        tags += [(RNG.randrange(r), RNG.randrange(1 << r), RNG.randrange(2))
                 for _ in range(m)]
        extra = [(RNG.randrange(1 << r), RNG.randrange(2)) for _ in range(s)]
        return tags, extra
    paths = [0]
    edges = []
    for i in range(r):
        u = RNG.randrange(i + 1)
        edges.append((u, i + 1))
        paths.append(paths[u] ^ (1 << i))
    signs = [[RNG.randrange(2) for _ in paths] for _ in range(r)]
    tags = [(i, 1 << i, signs[i][u] ^ signs[i][v])
            for i, (u, v) in enumerate(edges)]
    choices = [(i, a, b) for i in range(r)
               for a, b in combinations(range(r + 1), 2) if (a, b) != edges[i]]
    for i, a, b in RNG.sample(choices, min(m, len(choices))):
        tags.append((i, paths[a] ^ paths[b], signs[i][a] ^ signs[i][b]))
    extra = []
    for _ in range(s):
        a, b = RNG.sample(range(r + 1), 2)
        extra.append((paths[a] ^ paths[b], RNG.randrange(2)))
    return tags, extra


def cube_value(r, tags, extra, t):
    weights = [1] * r + list(t)
    value = 0
    for x in range(1 << r):
        if any(not (((x & a).bit_count() & 1) ^ c) for a, c in extra):
            continue
        row = [0] * r
        for (i, a, c), w in zip(tags, weights):
            if ((x & a).bit_count() & 1) ^ c:
                row[i] ^= w
        value ^= field_product(row)
    return value


def minor_coefficients(r, tags, extra):
    """Expand cube terms via good primary rows and section minors.

    A coordinate used once by a primary row is good. Sort the coordinates
    on those rows and sum the suppressed permutations by a determinant.
    A marked row chooses an actual tag; arithmetic is binary in this step.
    """
    s = len(extra)
    m = len(tags) - r
    A = [[(a >> i) & 1 for _, a, _ in tags[r:]] for i in range(r)]
    P = [[int(j == i) for j in range(r)] for i, _, _ in tags[r:]]
    G = A + identity(m)
    options = [[[] for _ in range(r + 1)] for _ in range(r)]
    for tag, (i, a, c) in enumerate(tags):
        for j in subset(r, a):
            options[i][j].append(tag)
        if c:
            options[i][r].append(tag)
    extra_indices = [subset(r, a) + ((r,) if c else ()) for a, c in extra]
    terms = set()
    for word in product(*([range(r + 1)] * r + extra_indices)):
        counts = [word.count(j) for j in range(r)]
        if 0 in counts:
            continue
        good = [i for i in range(r) if word[i] < r and counts[word[i]] == 1]
        good_coords = [word[i] for i in good]
        if good_coords != sorted(good_coords):
            continue
        marked = tuple(i for i in range(r) if i not in good)
        verify(len(marked) <= 2 * s, "surplus order bound")
        omitted = tuple(j for j in range(r) if j not in good_coords)
        for L in product(*(options[i][word[i]] for i in marked)):
            terms.symmetric_difference_update([(L, omitted)])
            TOTAL["tagged grouped terms"] += 1
    # X = [I;0] + [A;I] Y P. Expand by identity rows, then Cauchy-Binet.
    coeff = set()
    for L, J in terms:
        order = len(L)
        for use in range(1 << order):
            rows = tuple(L[i] for i in range(order) if use >> i & 1)
            fixed = tuple(t for t in L if t not in rows)
            if any(t >= r or t not in J for t in fixed):
                continue
            cols = tuple(j for j in J if j not in fixed)
            h = len(rows)
            us = [u for u in masks(m, h) if minor(G, rows, subset(m, u))]
            vs = [v for v in masks(m, h) if minor(P, subset(m, v), cols)]
            for u, v in product(us, vs):
                coeff.symmetric_difference_update([(u, v)])
    return A, P, coeff


def section_check(r, s, m, graphic):
    tags, extra = random_instance(r, s, m, graphic)
    m = len(tags) - r
    A, P, coeff = minor_coefficients(r, tags, extra)
    PA = matmul(P, A)
    Q = q_matrix(PA, 2 * s)
    expected = [xor_sum(Q[key][mask] for key in coeff) for mask in range(1 << m)]
    # Check the entire polynomial by its values on the Boolean cube.
    direct = [cube_value(r, tags, extra, [(t >> i) & 1 for i in range(m)])
              for t in range(1 << m)]
    verify(expected == boolean_transform(direct, m), "all section coefficients")
    TOTAL["graphic instances" if graphic else "arbitrary binary instances"] += 1
    TOTAL["Boolean coefficient comparisons"] += len(direct)
    TOTAL["nonzero cube polynomials"] += int(any(direct))
    if m == 0:
        return
    for t in [[1] * m, [RNG.randrange(1, 256) for _ in range(m)]]:
        U = [[MUL[x][v] for x in row] for row, v in zip(P, t)]
        M = add(identity(r), matmul(A, U))
        D = shift(PA, [INV[v] for v in t])
        weight = field_product(t)
        verify(determinant(M) == MUL[weight][determinant(D)], "determinant factor")
        full = (1 << m) - 1
        rev = xor_sum(minor(D, subset(m, full ^ v), subset(m, full ^ u))
                      for u, v in coeff)
        verify(cube_value(r, tags, extra, t) == MUL[weight][rev],
               "reciprocal section evaluation")
        TOTAL["nonzero-coordinate evaluations"] += 1
        Y = inverse(D)
        if Y is None:
            TOTAL["singular evaluations"] += 1
        else:
            V = matmul(Y, P)
            X = matmul(identity(r) + U, inverse(M))
            verify(X == add(identity(r), matmul(A, V)) + V, "section identity")
            TOTAL["invertible section comparisons"] += 1


if __name__ == "__main__":
    for n in range(1, 7):
        for d in range(min(3, n) + 1):
            for _ in range(3):
                local_check(n, d)
    for r in range(1, 5):
        for s in range(3):
            for m in range(7):
                for graph in (False, True):
                    for _ in range(3):
                        section_check(r, s, m, graph)
    for name in sorted(TOTAL):
        print(f"{name} = {TOTAL[name]}")
    print("PASS")
