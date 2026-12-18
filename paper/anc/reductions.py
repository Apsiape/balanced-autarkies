"""Exhaustive checks of the reductions in Section 4 on three variables.

Each signed row is a pair of masks (scope, negations), with the first
literal positive by NAE symmetry. Families are sets of such rows. We use
exhaustive truth tables as recognition oracles on these tiny inputs. No
identity testing or oracle for the infinite-array argument is simulated.
"""
from functools import cache
from itertools import product

def canonical(scope, neg):
    neg &= scope
    return scope, (neg ^ scope) if neg & (scope & -scope) else neg

rows = sorted({canonical(s, neg) for s in range(1, 8) for neg in range(8)})
assert len(rows) == 13

def mask(F):
    result = 0
    for s, _ in F:
        result |= s
    return result

def proper(F):
    for row in sorted(F):
        yield F - {row}

def delta(F):
    return len(F) - mask(F).bit_count()

@cache
def maximum(F):
    return max([delta(F)] + [maximum(G) for G in proper(F)])

@cache
def strict(F):
    return not F or (delta(F) < 0 and all(strict(G) for G in proper(F)))

def valid(F, support, values):
    for s, neg in F:
        active = s & support
        if active and ((values ^ neg) & active) in (0, active):
            return False
    return True

@cache
def models(F):
    return tuple(x for x in range(8) if valid(F, mask(F), x))

@cache
def available(F):
    """Union of all supports found by the 27 ternary partial assignments."""
    chosen = 0
    for choice in product((-1, 0, 1), repeat=3):
        support = sum(1 << i for i, v in enumerate(choice) if v >= 0) & mask(F)
        values = sum(1 << i for i, v in enumerate(choice) if v == 1)
        if valid(F, support, values):
            chosen |= support
    return chosen

@cache
def decide(F, use_lean):
    """Only the two indicated oracle lines inspect truth tables."""
    d = maximum(F)
    if d == 0 and strict(F):
        return True
    A = F
    for row in sorted(F):
        G = A - {row}
        if (maximum(G) == d if d else not strict(G)):
            A = G
    H = F - A
    assert A and delta(A) == d and maximum(H) == 0
    if d:
        for G in proper(A):
            assert maximum(G) < d
            if not decide(G, use_lean):
                return False
    else:
        assert all(strict(G) for G in proper(A))
    if use_lean:
        reject = not available(A)                  # leanness oracle
    else:
        reject = not models(A) and all(models(G) for G in proper(A))  # minimality oracle
    return not reject and decide(H, use_lean)

def recover(F):
    remaining = mask(F)
    G = F
    while not decide(G, True):
        core = G
        for row in sorted(G):
            if not decide(core - {row}, True):
                core = core - {row}
        assert core and not available(core)
        before = maximum(G)
        remaining &= ~mask(core)
        G = frozenset(canonical(s & remaining, sign)
                      for s, sign in G - core if s & remaining)
        assert maximum(G) <= before
    x = models(G)[0]  # a full-model subroutine on the final residual
    assert valid(F, remaining, x)
    return remaining

count = feasible = 0
for bits in range(1 << len(rows)):
    F = frozenset(row for i, row in enumerate(rows) if bits >> i & 1)
    assert decide(F, False) == decide(F, True) == bool(models(F))
    assert recover(F) == available(F)
    if not available(F):
        assert delta(F) == maximum(F)
    count += 1
    feasible += bool(models(F))
print(f"Normalized signed families: {count}, feasible: {feasible}.")
print("Both recognition reductions and all maximum supports agree with exhaustive search.")
