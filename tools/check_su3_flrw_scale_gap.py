"""Exact algebra checks for the FLRW SU3 vacuum scale-gap obstruction."""
from itertools import product
import sympy as s

A,B,C,a,b=s.symbols('A B C a b',positive=True)
H,x,y,z=s.symbols('H x y z',real=True)
rA=(A*A+2*B*B)/(4*A*B*B)
rB=-3*(A-4*B+C)/(8*B*B)
rC=3*C/(4*B*B)
R=3*rA+4*rB+rC
S=3*x+4*y+z
N=3*x*x+4*y*y+z*z
T=3*H+S
Q=R+T*T-3*H*H-N
rates=(H,x,y,z)
vars=(a,A,B,C,*rates)
flow=(a*H,2*A*x,2*B*y,2*C*z,-T*H,-rA-T*x,-rB-T*y,-rC-T*z)
assert s.cancel(sum(s.diff(Q,v)*f for v,f in zip(vars,flow))+2*T*Q)==0
assert s.expand(Q-(R-N-S*S/2+6*(H+S/2)**2))==0
shape={A:b*b,B:2*b*b,C:b*b}
R0=33/(8*b*b)
assert s.cancel(R.subs(shape)-R0)==0
print('PASS full FLRW constraint propagation and square completion')
# Eleven independently bounded spatial expansion eigenvalues: multi-affine
# objective attains its maximum at a cube vertex. Odd dimension gives 10.
weights=(3,3,4,1)
assert max(11-sum(v)**2 for v in product((-1,1),repeat=11))==10
assert max(11-sum(d*v for d,v in zip(weights,sgn))**2 for sgn in product((-1,1),repeat=4))==10
m=s.sqrt(R0/10)
assert s.simplify(Q.subs(shape).subs(dict(zip(rates,(m,m,-m,-m)))))==0
n=s.sqrt(R0/40)
assert s.simplify(Q.subs(shape).subs(dict(zip(rates,(4*n,-n,-n,-n)))))==0
assert s.expand((Q-(R+6*H*H-N)).subs(z,-3*x-4*y))==0
print('PASS sharp joint and internal-only rate bounds, including expanding witnesses')
# Fundamental representation: -sum T_i^2 / block weight.
I=s.I
L=[s.Matrix(v) for v in (
[[0,1,0],[1,0,0],[0,0,0]],[[0,-I,0],[I,0,0],[0,0,0]],[[1,0,0],[0,-1,0],[0,0,0]],
[[0,0,1],[0,0,0],[1,0,0]],[[0,0,-I],[0,0,0],[I,0,0]],[[0,0,0],[0,0,1],[0,1,0]],[[0,0,0],[0,0,-I],[0,I,0]],
[[1/s.sqrt(3),0,0],[0,1/s.sqrt(3),0],[0,0,-2/s.sqrt(3)]])]
cas=sum((M*M/4 for M in L),s.zeros(3))
assert cas==4*s.eye(3)/3
lap=sum((M*M/(4*d) for M,d in zip(L,[A]*3+[B]*4+[C])),s.zeros(3))
assert lap==s.diag(3/(4*A)+1/(2*B)+1/(12*C),3/(4*A)+1/(2*B)+1/(12*C),1/B+1/(3*C))
assert lap.subs(shape)==s.diag(13/(12*b*b),13/(12*b*b),5/(6*b*b))
# For nonfundamental nontrivial representations p+q>=2,
# C2 >= ((3/4)*(p+q)^2+3*(p+q))/3 >=3.
p,q=s.symbols('p q',nonnegative=True)
C2=(p*p+q*q+p*q+3*p+3*q)/3
assert s.expand(C2-((p+q)**2/4+p+q)-(p-q)**2/12)==0
u=s.symbols('u',nonnegative=True)
assert s.expand(((u+2)**2/4+u+2)-3)==u*u/4+2*u
lam=5/(6*b*b)
assert s.cancel(m*m/lam)==s.Rational(99,200)
assert s.cancel(n*n/lam)==s.Rational(99,800)
print('PASS fundamental Laplacian, Casimir comparison and exact gap ratios')
