#!/usr/bin/env python3
"""Independent arithmetic check of the four-label example in Appendix A.
No Lean or symbolic algebra package is needed. This is an exhaustive calculation
for the displayed family only. It is separate from the Lean proofs.
"""
from functools import reduce
from itertools import combinations, permutations, product
from operator import xor

N = tuple(range(4))
subsets = [list(combinations(N,k)) for k in range(5)]
minors = [list(product(ss, repeat=2)) for ss in subsets]

def table(q, modulus):
    def multiply(a,b):
        z = 0
        while b:
            if b & 1:
                z ^= a
            b >>= 1
            a <<= 1
            if a & q:
                a ^= modulus
        return z
    return [[multiply(i,j) for j in range(q)] for i in range(q)]

def det(m, A, I, J):
    if not I:
        return 1
    if len(I) == 1:
        return A[I[0]][J[0]]
    if len(I) == 2:
        a,b = I
        c,d = J
        return m[A[a][c]][A[b][d]] ^ m[A[a][d]][A[b][c]]
    return reduce(xor, (m[A[I[0]][j]][det(m,A,I[1:],J[:i]+J[i+1:])]
                        for i,j in enumerate(J)))

def example(x,y,u,v,a,b,c,d):
    return [[a,1,1,1],[1,b,x,u],[1,y,c,v],[1,u,v,d]]

def search8():
    # Multiply row zero by u and columns 1,2,3 by 1/u. This makes u=1
    # and preserves the form, pairwise distinctness and nonzero minors.
    m = table(8, 0b1011)
    counts = [0,0,0,0,0]
    for x,y,v in permutations(range(2,8),3):
        for diag in product(range(1,8), repeat=4):
            A = example(x,y,1,v,*diag)
            counts[1] += 1
            for k in range(2,5):
                if not all(det(m,A,I,J) for I,J in minors[k]):
                    break
                counts[k] += 1
    print('GF(8) candidates surviving through orders 1, 2, 3, 4:', counts[1:])
    if counts[1] != 288120 or counts[-1]:
        raise ValueError('Unexpected outcome in GF(8)')

def verify16():
    m = table(16,0b10011)
    Y = example(4,11,15,3,11,10,15,2)
    def matmul(A,B):
        return [[reduce(xor,(m[A[i][k]][B[k][j]] for k in N)) for j in N] for i in N]
    def drop(i):
        return N[:i]+N[i+1:]
    invdet = m[det(m,Y,N,N)].index(1)
    D = [[m[invdet][det(m,Y,drop(j),drop(i))] for j in N] for i in N]
    H = [[Y[i][j] if {i,j} in ({1,3},{2,3}) else 0 for j in N] for i in N]
    C = matmul(matmul(D,H),D)
    CY = matmul(C,Y)
    c = reduce(xor,(CY[i][i] for i in N))
    if matmul(D,Y) != [[int(i==j) for j in N] for i in N]:
        raise ValueError('inverse check failed')
    for A in (Y,D):
        if sum(bool(det(m,A,I,J)) for group in minors for I,J in group) != 70:
            raise ValueError('unexpected zero minor')
    values = []
    for bits in product([0,1], repeat=4):
        B = [[D[i][j] ^ (bits[i] if i==j else 0) for j in N] for i in N]
        v = m[c][det(m,B,N,N)] ^ reduce(xor,(m[C[i][j]][det(m,B,drop(i),drop(j))]
                                                 for i in N for j in N))
        values.append(v)
    if values != [0]*15+[10]:
        raise ValueError('wrong query values')
    print('GF(16) checks passed. Each matrix has 70 nonzero square minors including the empty minor.')
    print('Values on the Boolean cube in lexicographic order:', values)

if __name__ == '__main__':
    verify16()
    search8()
