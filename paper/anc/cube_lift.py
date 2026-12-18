"""Exact checks of Section 3, including every zero-coordinate specialization.

Bits y are the disagreements on two tree edges. Each remaining affine form
on y is encoded by a three-bit integer. The high bit is the constant.
All polynomials in t are multiaffine, so their values on the binary cube
determine their formal coefficients, including over a field of order two.
"""
from functools import lru_cache
from itertools import product


def parity(x):
    return x.bit_count() & 1


def form(code, y):
    return parity(code & (y | 4))


def insert(basis, vector):
    while vector:
        pivot = vector.bit_length() - 1
        if pivot not in basis:
            basis[pivot] = vector
            return True
        vector ^= basis[pivot]
    return False


def eval_inputs(groups, labels, t):
    # Return a truth table on the four values of y.
    word = 0
    for y in range(4):
        val = 1
        for i, group in enumerate(groups):
            row = ((y >> i) & 1) * int((t & group) == group)
            for a, label in enumerate(labels):
                if group >> a & 1:
                    reduced = group ^ (1 << a)
                    if (t & reduced) == reduced:
                        row ^= form(label, y)
            val &= row
        word |= val << y
    return word


def eval_lift(groups, labels, t):
    # Parity pinning reconstructs y separately for each auxiliary z.
    word = 0
    for z in range(1 << len(labels)):
        y = sum((1 ^ parity(g) ^ parity(z & g)) << i for i, g in enumerate(groups))
        if all(((t & z) >> a & 1) ^ form(label, y) for a, label in enumerate(labels)):
            word ^= 1 << y
    return word


@lru_cache(None)
def span(rows, d):
    # Each square complementary determinant is represented by its binary
    # truth table on t. A binary square determinant is one exactly at full rank.
    n = len(rows)
    basis = {}
    for drop_rows in range(1 << n):
        if drop_rows.bit_count() > d:
            continue
        for drop_cols in range(1 << n):
            if drop_cols.bit_count() != drop_rows.bit_count():
                continue
            values = 0
            for t in range(1 << n):
                pivots = {}
                for b, row in enumerate(rows):
                    if not (drop_rows >> b & 1):
                        insert(pivots, (row ^ (t & (1 << b))) & ~drop_cols)
                if len(pivots) == n - drop_rows.bit_count():
                    values |= 1 << t
            insert(basis, values)
    return basis


def main():
    cases = values = with_zero = 0
    # All partitions of up to three labelled positions by row sizes, up
    # to permutation of positions and swapping the two primary rows.
    for m in range(4):
        for cut in range(m // 2 + 1):
            groups = ((1 << cut) - 1, (1 << m) - (1 << cut))
            owners = [0]*cut + [1]*(m-cut)
            for labels in product(range(8), repeat=m):
                D = tuple(sum(((code >> i) & 1) << a for a, code in enumerate(labels))
                          for i in owners)
                direct = [eval_inputs(groups, labels, t) for t in range(1 << m)]
                lifted = [eval_lift(groups, labels, t) for t in range(1 << m)]
                if direct != lifted:
                    raise ValueError(("row identity", groups, labels))
                # Select no surplus row, or one arbitrary affine surplus row.
                for extra in [None, *range(8)]:
                    mask = 15 if extra is None else sum(form(extra, y) << y for y in range(4))
                    word = sum(parity(w & mask) << t for t, w in enumerate(direct))
                    if insert(span(D, 0 if extra is None else 2).copy(), word):
                        raise ValueError(("minor span", groups, labels, extra))
                    cases += 1
                    values += 1 << m
                    with_zero += (1 << m)-1
    print("Affine tests with zero or one surplus row:", cases)
    print("Cube evaluations:", values)
    print("Evaluations with a zero coordinate:", with_zero)
    print("All lifted sums agree and all polynomials lie in the required minor span.")


if __name__ == "__main__":
    main()
