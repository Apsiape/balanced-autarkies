"""A small reference implementation for the order-one theorem.

Run with Python 3.10+ and assertions enabled. No third-party packages.
All arithmetic is in GF(65536), with the representation from depth8.py.
The fixed field is enough for the greedy bound when 1+n^2+binom(n,2)^2
is below 65536. The exhaustive comparison at the end is only a test.
"""
from collections import deque
from functools import cache
from itertools import combinations
from random import Random

Q=1<<16
LOG=[-1]*Q
EXP=[]
v=1
for j in range(Q-1):
    assert LOG[v]<0 and v!=0
    LOG[v]=j
    EXP.append(v)
    v<<=1
    if v&Q:
        v^=0x1100b
assert v==1
EXP*=2

def mul(a,b):
    return EXP[LOG[a]+LOG[b]] if a and b else 0

def inv(a):
    assert a
    return EXP[Q-1-LOG[a]]

def independent(columns):
    """Gaussian elimination of column vectors."""
    basis={}
    for vector in columns:
        a=list(vector)
        for j,c in enumerate(a):
            if c:
                if j not in basis:
                    basis[j]=[mul(x,inv(c)) for x in a]
                    break
                b=basis[j]
                for k in range(j,len(a)):
                    a[k]^=mul(c,b[k])
        else:
            return False
    return True

def transversal(choices):
    """Common basis for a partition matroid and a represented matroid.

    Starting nodes have unused colors. Alternating arcs exchange a
    selected element for an unselected one. Endpoints can be added
    without losing linear independence. Use a shortest augmenting path.
    """
    items=[(j,x) for j,opts in enumerate(choices) for x in opts]
    chosen=set()
    for _ in choices:
        used={items[i][0] for i in chosen}
        outside=[i for i in range(len(items)) if i not in chosen]
        parent={i:None for i in outside if items[i][0] not in used}
        todo=deque(parent)
        while todo:
            node=todo.popleft()
            if node in chosen:
                nxt=[i for i in outside if items[i][0]==items[node][0]]
            else:
                if independent(items[i][1] for i in chosen|{node}):
                    while node is not None:
                        chosen.symmetric_difference_update({node})
                        node=parent[node]
                    break
                nxt=[i for i in chosen if i not in parent and
                     independent(items[j][1] for j in (chosen-{i})|{node})]
            for i in nxt:
                if i not in parent:
                    parent[i]=node
                    todo.append(i)
        else:
            return False
        assert len(chosen)==len({items[i][0] for i in chosen})
        assert independent(items[i][1] for i in chosen)
    return True

def surviving(D,R,C,values):
    """Is the determinant on R,C nonzero as a polynomial in the suffix?"""
    choices=[]
    for j in C:
        v=tuple(D[i][j]^(values[j] if i==j and j<len(values) else 0) for i in R)
        options=[v]
        if j in R and j>=len(values):
            options.append(tuple(int(i==j) for i in R))
        choices.append(options)
    return transversal(choices)

def minors(n,d):
    for omitted in range(min(d,n)+1):
        sets=list(combinations(range(n),n-omitted))
        for R in sets:
            for C in sets:
                yield R,C

def faithful(D):
    """The pencil D+diag(t) has a faithful inverse at the returned point."""
    n=len(D)
    active=[(R,C) for R,C in minors(n,2) if surviving(D,R,C,())]
    if len(active)>=Q:
        raise ValueError("Use a larger extension for the greedy point.")
    p=()
    for i in range(n):
        # Only a determinant keeping both copies of i sees this variable.
        affected=[(R,C) for R,C in active if i in R and i in C]
        p+= (next(a for a in range(len(affected)+1)
                  if all(surviving(D,R,C,p+(a,)) for R,C in affected)),)
    return p

def hitting_set(D):
    """Points detecting all linear combinations of the order-one vector."""
    p=faithful(D)
    for size in range(min(4,len(p))+1):
        for A in combinations(range(len(p)),size):
            yield tuple(a^int(i in A) for i,a in enumerate(p))

def idx(S):
    return sum(1<<i for i in S)

def coeff_rows(D,point,d):
    """Independent Laplace calculation. Exponential, for checking only."""
    n=len(D)
    @cache
    def det(r,c):
        if not r:
            return 1
        i=r.bit_length()-1
        a=0
        for j,entry in enumerate(D[i]):
            if (c>>j)&1:
                a^=mul(entry^(point[j] if i==j else 0),det(r^(1<<i),c^(1<<j)))
        return a
    for R,C in minors(n,d):
        r,c=idx(R),idx(C)
        yield [det(r^T,c^T) if T&r&c==T else 0 for T in range(1<<n)]

def rank(vectors):
    basis={}
    for a in vectors:
        a=list(a)
        for j,c in enumerate(a):
            if not c:
                continue
            if j not in basis:
                basis[j]=[mul(x,inv(c)) for x in a]
                break
            b=basis[j]
            for k in range(j,len(a)):
                a[k]^=mul(c,b[k])
    return len(basis)

def test(D):
    n=len(D)
    points=list(hitting_set(D))
    p=points[0]
    low=[j for j in range(1<<n) if j.bit_count()<=4]
    assert {idx([i for i in range(n) if z[i]!=p[i]]) for z in points}==set(low)
    before=list(coeff_rows(D,[0]*n,2))
    after=list(coeff_rows(D,p,2))
    for row,translated,(R,C) in zip(before,after,minors(n,2)):
        assert bool(any(row))==surviving(D,R,C,())==bool(translated[0])
    # The first n*n+1 rows comprise det and all one-row deletions.
    full=after[:n*n+1]
    assert rank(full)==rank([a[i] for i in low] for a in full)
    return len(after),len(points)

if __name__=='__main__':
    rng=Random(141205)
    total=tests=pts=0
    for n in range(1,8):
        pairs=[(i,j) for i in range(n) for j in range(n) if i!=j]
        # Exhaust small binary off-diagonals, then use seeded matrices.
        for code in range(1<<len(pairs) if n<=3 else 5):
            D=[[0]*n for _ in range(n)]
            for a,(i,j) in enumerate(pairs):
                D[i][j]=(code>>a)&1 if n<=3 else rng.randrange(2 if code<4 else Q)
            count,h=test(D)
            total+=1
            tests+=count
            pts+=h
    print("Checked pencils",total)
    print("Complementary determinant identity comparisons",tests)
    print("Hitting set points across pencils",pts)
    print("All order-one rank comparisons passed.")
