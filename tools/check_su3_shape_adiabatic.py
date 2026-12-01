import sympy as s
from itertools import product
A,B,C=s.symbols('A B C', positive=True)
I=s.I; rt=s.sqrt(3)
M=s.Matrix
L=[M([[0,1,0],[1,0,0],[0,0,0]]),M([[0,-I,0],[I,0,0],[0,0,0]]),s.diag(1,-1,0),M([[0,0,1],[0,0,0],[1,0,0]]),M([[0,0,-I],[0,0,0],[I,0,0]]),M([[0,0,0],[0,0,1],[0,1,0]]),M([[0,0,0],[0,0,-I],[0,I,0]]),s.diag(1,1,-2)/rt]
T=[-I*l/2 for l in L]; n=range(8); g=[A]*3+[B]*4+[C]
f={(i,j,k):s.simplify(-2*s.trace((T[i]*T[j]-T[j]*T[i])*T[k])) for i,j,k in product(n,repeat=3)}
assert all(f[i,j,k]==-f[j,i,k]==-f[i,k,j] for i,j,k in product(n,repeat=3))
# Orthonormal structure coefficients and unimodular Ricci formula.
c={(i,j,k):f[i,j,k]*s.sqrt(g[k]/(g[i]*g[j])) for i,j,k in product(n,repeat=3)}
rA=(A*A+2*B*B)/(4*A*B*B); rB=-3*(A-4*B+C)/(8*B*B); rC=3*C/(4*B*B)
rr=[rA]*3+[rB]*4+[rC]
for i,j in product(n,repeat=2):
    ric=sum(-c[i,k,l]*c[j,k,l]/2-c[i,k,l]*c[j,l,k]/2+c[k,l,i]*c[k,l,j]/4 for k,l in product(n,repeat=2))
    assert s.simplify(ric-(rr[i] if i==j else 0))==0
print('PASS all 64 Ricci entries from matrix commutators')
# Adjoint matrix coefficient with T8 as right vector; nontrivial irrep.
Ad=[M(8,8,lambda k,j:f[i,j,k]) for i in n]
W=-sum((Ad[i]**2/g[i] for i in n),s.zeros(8)); e=s.eye(8)[:,7]
assert (W*e-3*e/B).applyfunc(s.simplify)==s.zeros(8,1)
# Also independent fundamental trial vector at the scalar-flat example.
F=-sum((T[i]**2/g[i] for i in n),s.zeros(3))
assert s.simplify(F[2,2]-1/B-1/(3*C))==0
assert F[:2,2]==s.zeros(2,1)
print('PASS exact adjoint eigenvalue 3/B and fundamental trial eigenvalue')
# rA >= 1/(sqrt(2)*B): squared identity with positive factors.
assert s.factor(rA**2-1/(2*B**2))==(A**2-2*B**2)**2/(16*A**2*B**4)
H,x,y,z=s.symbols('H x y z', real=True)
R=3*rA+4*rB+rC; U=3*H+3*x+4*y+z
Q=R+U**2-3*H**2-3*x**2-4*y**2-z**2
rates=[2*A*x,2*B*y,2*C*z,-U*H,-rA-U*x,-rB-U*y,-rC-U*z]
assert s.simplify(sum(s.diff(Q,v)*d for v,d in zip([A,B,C,H,x,y,z],rates))+2*U*Q)==0
pt={A:B,C:9*B,H:0,x:0,y:0,z:0}
assert s.simplify(Q.subs(pt,simultaneous=True))==0
assert [s.simplify(t.subs(pt,simultaneous=True)*B) for t in [rA,rB,rC]]==[s.Rational(3,4),-s.Rational(9,4),s.Rational(27,4)]
assert s.simplify(F[2,2].subs(pt,simultaneous=True)*B)==s.Rational(28,27)
print('PASS uniform curvature inequality identity, constraint propagation, scalar-flat zero-rate witness')
