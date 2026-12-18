"""Check the depth-eight example for the d=2 diagonal-shift theorem.
Uses Python 3.10+ and no external packages. Matrix entries are bit encodings
of polynomials in z, reduced modulo z^16 + z^12 + z^3 + z + 1.
Run with python3 depth8.py (assertions enabled).
"""
from functools import cache

B = [
    [39387, 43551, 40889, 27584, 19065, 36559, 8268, 57674],
    [2458, 60256, 31822, 19656, 19777, 57083, 56195, 40418],
    [34807, 17250, 8160, 122, 32452, 32746, 17495, 8503],
    [20083, 39337, 55389, 16078, 12379, 59283, 28084, 5341],
    [39498, 39534, 44949, 64088, 14306, 11324, 50064, 59613],
    [62940, 32216, 63556, 59729, 24535, 52407, 10643, 20818],
    [18894, 42881, 58620, 43998, 62513, 54541, 15120, 52072],
    [39207, 8852, 41173, 50565, 23163, 18352, 8486, 38717],
]
q = 1 << 16
log = [None] * q
power = []
v = 1
for k in range(q - 1):
    assert log[v] is None and v != 0
    log[v] = k
    power.append(v)
    v <<= 1
    if v & q:
        v ^= 0x1100B
assert v == 1  # every nonzero element is a power of z, hence a unit
power *= 2

def mul(a, b):
    return power[log[a] + log[b]] if a and b else 0

def inv(a):
    return power[q - 1 - log[a]]

@cache
def minor(rows, cols):
    """Determinant by expansion on largest row. The arguments are bit masks."""
    if not rows:
        return 1
    i = rows.bit_length() - 1
    out = 0
    for j, entry in enumerate(B[i]):
        if cols >> j & 1:
            out ^= mul(entry, minor(rows ^ (1 << i), cols ^ (1 << j)))
    return out

def insert(row, basis):
    """Add a row to a normalized echelon basis if independent."""
    for t in range(len(row)):
        if row[t]:
            if t not in basis:
                c = inv(row[t])
                basis[t] = [mul(c, a) for a in row]
                return
            u = basis[t]
            c = row[t]
            for s in range(t, len(row)):
                row[s] ^= mul(c, u[s])

size = 1 << len(B)
basis = {}
lower = {}
count = 0
for r in range(size):
    for c in range(size):
        if r.bit_count() != c.bit_count():
            continue
        assert minor(r, c)
        count += 1
        if r.bit_count() >= len(B) - 2:
            # Coefficients of det((B + diag x)[r, c]) in the subset basis.
            row = [minor(r ^ t, c ^ t) if r & c & t == t else 0
                   for t in range(size)]
            insert(row[:-1], lower)
            insert(row, basis)
assert count == 12870
assert len(lower) == 254
assert len(basis) == 255
insert([0] * (size - 1) + [1], basis)
assert len(basis) == 255
print("All 12870 square minors are nonzero, including the empty minor.")
print("Coefficient rank 255, unchanged upon adjoining the top monomial.")

print("Rank on columns of degree at most seven: 254.")
