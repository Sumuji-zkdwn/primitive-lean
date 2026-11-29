from itertools import permutations, product
import sympy as S
from collections import Counter

A,B,C,b=S.symbols('A B C b', positive=True)
a=(A,)*3+(B,)*4+(C,)
# [T_i,T_j]=f_ijk T_k with T_i=-i lambda_i/2.
f={}
for triple,val in { (1,2,3):1,(1,4,7):S.Rational(1,2),(1,5,6):-S.Rational(1,2),(2,4,6):S.Rational(1,2),(2,5,7):S.Rational(1,2),(3,4,5):S.Rational(1,2),(3,6,7):-S.Rational(1,2),(4,5,8):S.sqrt(3)/2,(6,7,8):S.sqrt(3)/2}.items():
    for p in permutations(range(3)):
        sign=(-1)**sum(p[i]>p[j] for i in range(3) for j in range(i+1,3))
        f[tuple(triple[i]-1 for i in p)]=sign*val
I=range(8)
F=lambda i,j,k:f.get((i,j,k),S.Integer(0))
# Verify Lie algebra, Killing form and preservation of diagonal family by SU2 x U1.
for i,j,k,l in product(I,repeat=4):
    assert S.simplify(sum(F(i,j,m)*F(m,k,l)+F(j,k,m)*F(m,i,l)+F(k,i,m)*F(m,j,l) for m in I))==0
K=S.Matrix(8,8,lambda i,j:sum(F(i,m,n)*F(j,n,m) for m,n in product(I,repeat=2)))
assert K==-3*S.eye(8)
ad=[S.Matrix(8,8,lambda k,j:F(i,j,k)) for i in I]
G=S.diag(*a)
for i in [0,1,2,7]: assert ad[i].T*G+G*ad[i]==S.zeros(8)
# Ricci in orthonormal frame, unimodular Lie group formula.
c=lambda i,j,k:F(i,j,k)*S.sqrt(a[k]/(a[i]*a[j]))
R=S.Matrix(8,8,lambda i,j:S.simplify(-sum(c(i,m,n)*c(j,m,n) for m,n in product(I,repeat=2))/2-K[i,j]/(2*S.sqrt(a[i]*a[j]))+sum(c(m,n,i)*c(m,n,j) for m,n in product(I,repeat=2))/4))
r=(S.factor(R[0,0]),S.factor(R[3,3]),S.factor(R[7,7]))
assert (R-S.diag(*([r[0]]*3+[r[1]]*4+[r[2]]))).applyfunc(S.simplify)==S.zeros(8)
# independently verify each expression using Koszul curvature at arbitrary diagonal weights
from functools import lru_cache
@lru_cache(None)
def conn(i,j,k):return (c(i,j,k)-c(j,k,i)+c(k,i,j))/2
R2=S.Matrix(8,8,lambda j,k:S.simplify(sum(conn(j,k,m)*conn(i,m,i)-conn(i,k,m)*conn(j,m,i)-c(i,j,m)*conn(m,k,i) for i,m in product(I,repeat=2))))
assert (R-R2).applyfunc(S.simplify)==S.zeros(8)
print('PASS Lie algebra, invariant blocks, two independent Ricci formulas:',r)
mult=(3,4,1); scalar=S.factor(sum(n*q for n,q in zip(mult,r)))
init={A:b*b,B:2*b*b,C:b*b}
assert S.simplify(scalar.subs(init)-S.Rational(33,8)/b**2)==0
# diagonal left-invariant K has zero momentum: every connection coefficient <nabla_ei ei,ej> is zero.
assert all(S.simplify(conn(i,i,j))==0 for i,j in product(I,repeat=2))
x,y,z=S.symbols('x y z', real=True); h=(x,y,z)
theta=sum(n*q for n,q in zip(mult,h)); norm=sum(n*q*q for n,q in zip(mult,h)); con=scalar+theta**2-norm
rates=tuple(2*q*H for q,H in zip((A,B,C),h)); accel=tuple(-q-theta*H for q,H in zip(r,h))
flow=lambda expr:S.simplify(sum(S.diff(expr,q)*v for q,v in zip((A,B,C,x,y,z),rates+accel)))
assert S.simplify(flow(con)+2*theta*con)==0
assert S.simplify(flow(theta)+scalar+theta**2)==0
p=S.sqrt(22)/(8*b); initial=init|{x:p,y:0,z:-3*p}
assert S.simplify(con.subs(initial))==0 and S.simplify(theta.subs(initial))==0
assert S.simplify(norm.subs(initial)-S.Rational(33,8)/b**2)==0
print('PASS vacuum constraints, propagation, initial shape rates:',p,0,-3*p)
# volume and kinetic coefficient ratio of right SU2 and U1, fixed generator normalization.
V=A**S.Rational(3,2)*B**2*S.sqrt(C)
assert S.simplify(flow(V)/V-theta)==0
assert S.simplify((flow(flow(V))/V).subs(initial)+S.Rational(33,8)/b**2)==0
assert S.simplify((flow(A/C)/(A/C)).subs(initial)-S.sqrt(22)/b)==0
# scalar identity from constraint: at any point 8 max|H|^2 >= norm = R+theta^2.
assert S.simplify(norm-(scalar+theta**2)+con)==0
print('PASS volume acceleration, kinetic ratio, nonadiabatic lower bound')
print('R scalar =',scalar)
