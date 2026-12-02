"""Exact finite checks for the noncompact vacuum obstruction (not the global theorem)."""
import sympy as s
from itertools import product
r,R=s.symbols('r R',positive=True)
a,b=s.Function('a')(r),s.Function('b')(r)
# radial coordinate, circle, four Minkowski coordinates
x=(r,*s.symbols('theta t x y z',real=True))
g=s.diag(1,b**2,-a**2,a**2,a**2,a**2)
N=6; I=range(N); gi=g.inv()
G={(i,j,k):s.simplify(sum(gi[i,l]*(s.diff(g[l,k],x[j])+s.diff(g[l,j],x[k])-s.diff(g[j,k],x[l]))/2 for l in I)) for i,j,k in product(I,repeat=3)}
Ric=s.Matrix(N,N,lambda j,k:s.simplify(sum(s.diff(G[i,j,k],x[i])-s.diff(G[i,j,i],x[k])+sum(G[i,i,l]*G[l,j,k]-G[i,k,l]*G[l,j,i] for l in I) for i in I)))
H=s.diff(a,r)/a; J=s.diff(b,r)/b
ext=s.diff(H,r)+4*H**2+H*J
expected=s.diag(-4*s.diff(a,r,2)/a-s.diff(b,r,2)/b,-b**2*(s.diff(J,r)+J**2+4*H*J),a**2*ext,-a**2*ext,-a**2*ext,-a**2*ext)
assert (Ric-expected).applyfunc(s.simplify)==s.zeros(N)
phi=-4*s.log(a)
lap=lambda f:s.diff(f,r,2)+J*s.diff(f,r)
assert s.simplify(lap(phi)-s.diff(phi,r)**2+4*ext)==0
assert s.simplify(lap(a**4)-4*a**4*ext)==0
assert s.simplify(Ric[0,0]-s.diff(phi,r,2)+s.diff(phi,r)**2/4+s.diff(b,r,2)/b)==0
print('PASS all 36 Ricci entries and weighted potential equations in radial model')
# Incomplete exact vacuum on (0,1) x S^1. Warp a=r^(2/5), radius b=r^(-3/5).
p,q=s.Rational(2,5),s.Rational(-3,5)
subs={a:r**p,b:r**q}
assert Ric.subs(subs).doit().applyfunc(s.simplify)==s.zeros(N)
assert 4*p+q==1 and 4*p*p+q*q==1
# External Einstein coefficient and circle gauge coefficient (period 2*pi).
assert s.integrate(r**(2*p+q),(r,0,1))==s.Rational(5,6)
assert s.integrate(r**(3*q),(r,0,1))==s.oo
# Orthogonal sectional curvatures for radial power-law metric; square contraction.
ps=[q,p,p,p,p]
K=s.simplify(4*(sum((v*(v-1))**2 for v in ps)+sum((ps[i]*ps[j])**2 for i in range(5) for j in range(i+1,5)))/r**4)
assert K==s.Rational(768,125)/r**4
print('PASS singular incomplete warped witness: finite Einstein coefficient, infinite circle gauge norm, K=',K)
# Flat incomplete 10-ball; volume and rotation norms. Exact subgroup containment
# U(3) x SU(2) in SO(10) is by realification, not exact full isometry group.
n=10; V=s.pi**5*R**10/s.factorial(5)
assert s.integrate(10*s.pi**5/s.factorial(5)*r**9,(r,0,R))==V
moment=s.integrate(r**2*10*s.pi**5/s.factorial(5)*r**9,(r,0,R))/n
assert s.simplify(2*moment-V*R**2/6)==0
assert s.limit(V,R,s.oo)==s.oo and s.limit(moment,R,s.oo)==s.oo
print('PASS flat 10-ball finite volume and rotation norms; both diverge on complete R^10')
print('LIMIT: Case theorem, volume comparison, and cutoff Bochner argument are hand-proof inputs, not checked by this script')
