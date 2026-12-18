"""Independent finite checks of the cube sum to inverse-minor reduction.
Python 3.9+, no dependencies. All operations over GF(2^8).
"""
from itertools import combinations, permutations
from functools import reduce, lru_cache
from operator import xor
from random import Random

def multiply(a,b):
    z=0
    while b:
        if b&1:z^=a
        a=(a<<1) ^ (0x11b if a&128 else 0)
        b>>=1
    return z

M=[[multiply(i,j) for j in range(256)] for i in range(256)]
INV=[0]+[row.index(1) for row in M[1:]]
def mul(a,b):return M[a][b]
def prod(L):return reduce(mul,L,1)
def dot(a,b):return reduce(xor,(M[x][y] for x,y in zip(a,b)),0)
def transpose(A):return list(zip(*A))
def identity(n):return [[int(i==j) for j in range(n)] for i in range(n)]
def matmul(A,B):
    Bt=transpose(B)
    return [[dot(x,y) for y in Bt] for x in A]
def invdet(A):
    n=len(A);Z=[list(a)+b for a,b in zip(A,identity(n))]
    d=1
    for i in range(n):
        h=next((j for j in range(i,n) if Z[j][i]),None)
        if h is None:return 0,None
        Z[i],Z[h]=Z[h],Z[i];a=Z[i][i];d=mul(d,a)
        Z[i]=[M[INV[a]][x] for x in Z[i]]
        for j in range(n):
            if j!=i and Z[j][i]:
                t=M[Z[j][i]]
                Z[j]=[x^t[y] for x,y in zip(Z[j],Z[i])]
    return d,[a[n:] for a in Z]
def det(A):
    if len(A)==1:return A[0][0]
    if len(A)==2:return mul(A[0][0],A[1][1])^mul(A[1][0],A[0][1])
    return invdet(A)[0]

@lru_cache(None)
def patterns(n,s):
    # Index n+s factors. Choose constants, then canonically partition the rest.
    out=[]
    labels=set(range(n+s))
    for b in range(s+1):
        for C in combinations(range(n+s),b):
            others=sorted(labels-set(C))
            def recurse(u,blocks):
                if len(blocks)+len(others)-u<n:return
                if u==len(others):
                    if len(blocks)!=n:return
                    E=tuple(tuple(B) for B in blocks if len(B)>1 or B[0]>=n)
                    Q=tuple(sorted(i for i in C+sum(E,()) if i<n))
                    assert len(Q)==len(E) and len(Q)<=2*s
                    out.append((C,E,Q))
                    return
                for G in blocks:
                    G.append(others[u]);recurse(u+1,blocks);G.pop()
                if len(blocks)<n:
                    recurse(u+1,blocks+[[others[u]]])
            recurse(0,[])
    return out

def run(n,s,rng):
    # Anchor vertex 0, with one labelled ternary row for each non-root vertex.
    # The first pair of each row is prescribed to form a tree.
    rows=[];paircoeff=[];const=[];wt=[]
    for i in range(n):
        u=i+1;v=rng.randrange(u)
        w=rng.choice([j for j in range(n+1) if j not in [u,v]])
        row=[(j,rng.randrange(2)) for j in [u,v,w]]
        rows.append(row)
        C=[];a=[]
        for (j,t),(k,h) in combinations(row,2):
            C.append([int(p in [j,k]) for p in range(1,n+1)])
            a.append(t^h)
        paircoeff.append(C);const.append(a);wt.append([1,rng.randrange(1,256),rng.randrange(1,256)])
    pins=[(j,rng.randrange(2)) for j in rng.sample(range(n),s)]
    direct=0
    for x in range(1<<n):
        if any((x>>j&1)!=t for j,t in pins):continue
        word=[0]+[x>>j&1 for j in range(n)]
        value=1
        for row,weights in zip(rows,wt):
            bits=[word[j]^h for j,h in row]
            value=mul(value,dot(weights,[a^b for a,b in combinations(bits,2)]))
        direct^=value
    T=invdet(transpose([C[0] for C in paircoeff]))[1]
    assert T is not None
    U=[transpose(matmul(T,transpose(C))) for C in paircoeff]
    G=transpose([[dot(w,row) for row in transpose(C)] for C,w in zip(U,wt)])
    d=det(G)
    if not d:return None
    A=transpose([v for C in U for v in C[1:]])
    # R has two copies of each indicator row.
    R=[u for u in identity(n) for _ in range(2)]
    D=matmul(R,A);weights=[t for ts in wt for t in ts[1:]]
    for j,t in enumerate(weights):D[j][j]^=INV[t]
    Y=invdet(D)[1];assert Y is not None
    lower=matmul(Y,R);upper=matmul(A,lower)
    for j in range(n):upper[j][j]^=1
    # Gamma contracts an exceptional primary block against the selected X rows.
    Gamma=[]
    for j in range(n):
        block=[upper[j],lower[2*j],lower[2*j+1]]
        Gamma.append(matmul(transpose(U[j])+[const[j]],block))
    pinned=[list(transpose(T)[j])+[1^b] for j,b in pins]
    normalized=0;terms=0
    for C,E,Q in patterns(n,s):
        for J in permutations(range(n),len(E)):
            ass={i:n for i in C}
            for G0,v in zip(E,J):
                for i in G0:ass[i]=v
            scalar=prod(pinned[i][ass[i+n]] for i in range(s))
            if not scalar:continue
            small=[[Gamma[i][ass[i]][j] for j in J] for i in Q]
            normalized^=mul(scalar,det(small));terms+=1
    assert direct==mul(d,normalized), (n,s,rows,pins,direct,mul(d,normalized))
    return bool(direct),terms

if __name__=="__main__":
    rng=Random(14125);total=nonzero=terms=0
    for r in range(2,6):
        for surplus in range(3):
            for _ in range(32):
                out=None
                while out is None:out=run(r,surplus,rng)
                total+=1;nonzero+=out[0];terms+=out[1]
    print("All",total,"nonsingular evaluations agree,",nonzero,"nonzero,",terms,"terms.")
