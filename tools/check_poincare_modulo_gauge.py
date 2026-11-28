"""Exact finite certificates for the compact-fiber symmetry extension.
The Lie-algebra restriction, complete reducibility and global integration
are hand arguments, not consequences of running this program.
"""
from itertools import combinations, product
import sympy as S

eta = S.diag(-1, 1, 1, 1)
L = []
for i, j in combinations(range(1, 4), 2):
    a = S.zeros(4); a[i, j] = 1; a[j, i] = -1; L.append(a)
for i in range(1, 4):
    a = S.zeros(4); a[0, i] = a[i, 0] = 1; L.append(a)
assert all(a.T*eta+eta*a == S.zeros(4) for a in L)
# Build the ten-dimensional affine Lie algebra and its structure constants.
def flatten(a): return S.Matrix(list(a))
def comm(a, b): return a*b-b*a
basis = [S.diag(a, S.zeros(1)) for a in L]
for i in range(4):
    a = S.zeros(5); a[i, 4] = 1; basis.append(a)
B = S.Matrix.hstack(*(flatten(a) for a in basis))
assert B.rank() == 10
C = {(i,j): B.gauss_jordan_solve(flatten(comm(a,b)))[0]
     for i,a in enumerate(basis) for j,b in enumerate(basis)}
assert all(C[i,j] == -C[j,i] for i,j in product(range(10),repeat=2))
assert all(C[i,j] == S.zeros(10,1) for i,j in product(range(6,10),repeat=2))
# No Lorentz-invariant vector covectors or alternating 2-forms.
assert S.Matrix.vstack(*(a.T for a in L)).rank() == 4
pairs4 = list(combinations(range(4),2))
forms = []
for i,j in pairs4:
    a = S.zeros(4); a[i,j] = 1; a[j,i] = -1; forms.append(a)
M = S.Matrix.hstack(*(S.Matrix.vstack(*(flatten(a.T*f+f*a) for a in L)) for f in forms))
assert M.rank() == 6
print('PASS invariant covectors: rank 4/4; invariant alternating forms: rank 6/6')
# A second check on the compact quotient obstruction: every invariant
# symmetric Gram form on so(1,3) has trace zero in this basis.
ad = [S.Matrix.hstack(*(C[i,j][:6,0] for j in range(6))) for i in range(6)]
syms = []
for i in range(6):
    for j in range(i,6):
        a = S.zeros(6); a[i,j] = a[j,i] = 1; syms.append(a)
G = S.Matrix.hstack(*(S.Matrix.vstack(*(flatten(a.T*f+f*a) for a in ad)) for f in syms))
assert G.rank() == 19
assert all(sum(c*S.trace(f) for c,f in zip(v,syms)) == 0 for v in G.nullspace())
print('PASS Lorentz invariant symmetric Gram space: dimension 2, trace identically zero')
# Independent check of the known vanishing H^2(iso(1,3), R).
pairs = list(combinations(range(10),2)); triples = list(combinations(range(10),3))
ix = {p:n for n,p in enumerate(pairs)}
d1 = S.Matrix.vstack(*(-C[i,j].T for i,j in pairs))
d2 = S.zeros(len(triples),len(pairs))
def put(row,a,b,c):
    if a<b: d2[row,ix[a,b]] += c
    elif a>b: d2[row,ix[b,a]] -= c
for row,(i,j,k) in enumerate(triples):
    for a in range(10):
        put(row,a,k,-C[i,j][a]); put(row,a,j,C[i,k][a]); put(row,a,i,-C[j,k][a])
assert d2*d1 == S.zeros(len(triples),10)
r1,r2=d1.rank(),d2.rank()
assert (r1,r2)==(10,35)
assert len(pairs)-r2-r1==0
print('PASS central extension cross-check: d1 rank 10, d2 rank 35, H^2 dimension 0')
# A noncentral Maxwell-type abelian kernel Lambda^2 V does admit a
# Lorentz action, but the boost action has a nonzero real eigenvalue.
a=L[3]  # boost in the 01 plane
W=S.zeros(6)
for col,(i,j) in enumerate(pairs4):
    for row,(p,q) in enumerate(pairs4):
        W[row,col]=(a[p,i]*int(q==j)-a[q,i]*int(p==j)
                    +int(p==i)*a[q,j]-int(q==i)*a[p,j])
assert S.expand(W.charpoly().as_expr() - (S.Symbol('lambda')**2-1)**2*S.Symbol('lambda')**2) == 0
print('PASS Maxwell kernel boost spectrum: -1,-1,0,0,1,1 (not compact-fiber isotropy)')
