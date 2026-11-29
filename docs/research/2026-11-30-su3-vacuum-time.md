# 2026-11-30 — A time-dependent pure-vacuum SU(3) compactification and its rate obstruction

## Question and result

Following #299, relax actual external Poincare symmetry while retaining an exactly flat four-dimensional quotient metric, smooth closed positive-definite fibers and pure 12D Einstein vacuum. Reuse the compact SU(3) metric of #178 rather than add fields. Construct a local-in-time Ricci-flat metric with internal isometries containing SU(3)_L x SU(2)_R x U(1)_R (finite kernel ignored). Prove that for the positive-curvature initial metric of #178, internal shape evolution cannot be parametrically slow relative to its inverse length scale while the external quotient remains flat in this ansatz. Thus an actual vacuum bypass exists, but it is not a stationary low-energy Standard Model compactification.

## 1. Ansatz and exact curvature

Let t be proper time, x in R^3, and sigma^i the globally defined left-invariant coframe on SU(3) normalized by [T_i,T_j]=f_ijk T_k with T_i=-i lambda_i/2 (Gell-Mann matrices). Write

    ds^2 = -dt^2 + sum_j dx_j^2 + A(t) sum_{i=1}^3 (sigma^i)^2
           + B(t) sum_{i=4}^7 (sigma^i)^2 + C(t) (sigma^8)^2.

All three coefficients positive. This is the product of flat Euclidean R^3 with a Lorentzian nine-dimensional homogeneous vacuum candidate, not an isometric product of Minkowski4 and a time-independent internal space. The quotient four-metric is exactly eta. Left SU(3) and right S(U(2)xU(1)) act by genuine spacetime isometries for every A,B,C, because the adjoint actions of T1,T2,T3,T8 preserve the block metric. The commuting left and right actions have at most a finite common kernel (the center); their Lie algebra contains the desired twelve generators. Neither the global Standard Model group, particle spectrum nor a consistent truncation to four-dimensional Yang-Mills is claimed.

In an orthonormal left-invariant frame, the intrinsic internal Ricci tensor is diagonal with eigenvalues, multiplicities 3,4,1,

    r_A = (A^2+2B^2)/(4 A B^2),
    r_B = -3(A-4B+C)/(8 B^2),
    r_C = 3C/(4B^2).

The oracle checks Jacobi for all indices, the Killing form -3 I, the four right invariance identities, and all 64 Ricci entries by both the unimodular Ricci formula and the independent Koszul connection/curvature formula. The scalar curvature R=3r_A+4r_B+r_C, so at (A,B,C)=(b^2,2b^2,b^2), b>0, R=33/(8b^2), matching #178.

## 2. Exact local vacuum existence (not just constraint data)

Define h=(x,y,z)=(A'/2A,B'/2B,C'/2C) and theta=3x+4y+z, N=3x^2+4y^2+z^2. Use K=(1/2)g_internal' with mixed eigenvalues h, the sign convention of expanding positive K. The momentum constraint is identically zero for the entire diagonal family: in the left-invariant orthonormal frame, all <nabla_ei ei,ej>=0, the K eigenvalues are spatially constant, hence div K=d theta=0. The external spatial K and curvature vanish. The remaining Hamiltonian constraint is

    Q=R+theta^2-N=0.

The spatial vacuum Ricci equations in Gaussian time are exactly the six-dimensional autonomous ODE

    A'=2Ax, B'=2By, C'=2Cz,
    x'=-r_A-theta*x, y'=-r_B-theta*y, z'=-r_C-theta*z.

Indeed Ric^i_j = (Ric_internal)^i_j + (K^i_j)' + theta K^i_j for this homogeneous product; in the fixed left-invariant coframe the mixed K remains diagonal. The time-time equation is Ric_tt=-theta'-N; taking the trace of the ODE gives theta'=-R-theta^2 and thus Ric_tt=Q. The mixed time-space equations are the momentum constraints. All external R^3 Ricci entries and cross terms are zero by the product. These standard Gaussian-time formulas establish all 12D vacuum components, not merely a reduced variational stationarity claim. The oracle verifies symbolically Q'=-2 theta Q for arbitrary positive A,B,C and arbitrary rates. Therefore Q(0)=0 implies Q=0 throughout the local ODE solution. Smooth local existence and uniqueness follows from the standard ODE theorem on the positive octant; coefficients are analytic there. No global solution, numerical time integration or nonlinear perturbation stability is assumed.

Set p=sqrt(22)/(8b), and initial rates (x,y,z)=(p,0,-3p). Then theta=0 and N=12p^2=33/(8b^2)=R, so the constraint is exactly satisfied. A pure 12D vacuum metric exists on an open interval about t=0 with the stated compact non-Abelian internal isometries, with no independent gauge field, spinor, flux, matter, cosmological constant or additional time direction. In particular the static no-go is not contradicted: the full metric is not invariant under external boosts or time translations. For example L_{t partial_x + x partial_t} g has internal components x g_internal', which are nonzero.

## 3. Quantitative obstruction to slow evolution

More generally in this fixed-external-flat synchronous homogeneous class, the constraint implies
    8 max(|x|,|y|,|z|)^2 >= N = R+theta^2 >= R.
At the positive-curvature starting metric this yields
    max |h_i| >= sqrt(33)/(8b).
No tuning of initial expansion rates makes all shape rates o(1/b) at fixed shape. This is a geometric bound in proper time relative to the internal curvature length; it is not a spectral theorem for the lightest KK mass or a universal observational bound. Scaling b large also lowers inverse compactification lengths, so it cannot independently establish a low-energy separation.

The internal volume V is a constant Haar normalization times A^(3/2) B^2 C^(1/2). The ODE implies V'/V=theta and on Q=0,
    theta'=-N <= -theta^2/8.
For the explicit initial rates, V'(0)=0 but V''(0)/V(0)=-33/(8b^2). The coefficient of the external Ricci scalar in the unredefined four-dimensional metric (Jordan frame) is proportional to V, so this coefficient is not stationary even when its first derivative vanishes. This is not a direct prediction for a measured Newton constant: scalar exchanges and choice of physical frame matter. Since theta'(0)<0, the usual focusing inequality bounds the proper-time length of a smooth positive-volume continuation in this ansatz to the future once theta<0, and likewise to the past by time reversal. No curvature singularity or inextendibility of the full spacetime is inferred from focusing alone.

As a further diagnostic, the classical metric reduction's background kinetic Gram coefficients of the right generators are proportional to int_K g(K_i,K_j) dvol. Right action generators are left-invariant vector fields; in a fixed normalization the SU2 and U1 diagonal coefficients are V*A and V*C respectively. Thus their ratio is A/C up to time-independent constants and
    (log(A/C))'(0)=2(x-z)=sqrt(22)/b.
This is the ratio of inverse-squared gauge kinetic coefficients before any matter phenomenology or truncation proof, not an observed running coupling. It changes even when the volume derivative vanishes. The time-dependent background selects a preferred frame; an approximately Lorentz-invariant four-dimensional low-energy theory with slowly varying constants is not established by the exact flat quotient. For this positive-curvature compact geometry the rate lower bound is a specific obstruction to an adiabatic KK interpretation. Chiral fermions, quantum theory, anomalies, equivalence principle, local stability and phenomenology remain unproved.

## 4. Prior work and verification scope

Time-dependent compactification from higher-dimensional homogeneous vacuum equations is established territory: Sato and Tsuyuki, Spatially homogeneous solutions of vacuum Einstein equations in general dimensions, arXiv:2304.10193 (almost Abelian groups); Eingorn and Zhuk, Remarks on gravitational interaction in Kaluza-Klein models, arXiv:1201.1756 (volume variation and effective gravity). Our concrete SU3 metric, exact vacuum initial rates and rate bound extend the repository's #178 example; no universal novelty claim is made.

Actually executed tools/check_su3_vacuum_time.py using local Python/SymPy. Three printed check groups passed, including two independent Ricci formulas, all Jacobi and right invariance checks, momentum and constraint propagation, initial rates, volume acceleration and kinetic coefficient ratio. Initial structural equality between differently factored Ricci expressions failed; simplified component differences and reran successfully. SHA256 0a244efad0279c2ce51a339a4fe3f51bcceafed77efe312dc5bdc2303fd945c1; Git blob 5c8566199c7ede1d528c975a2dc6084ab16f7b1a; fetched uploaded blob matches. Standard ODE existence and Gaussian-time Ricci identities are analytic inputs, not Lean kernel proofs. No Lean proof or numerical evolution in this iteration. Dedicated CI included.

## 5. Cross-branch verification ledger (2026-11-30)

Original heads re-fetched. Approval-blocked action_required workflows are not failed compilations; returned job lists were empty on queried runs. No actual source failure identified, so no speculative source changes.
- #176 ba1dc78f9be0ca3867fcaeb5b51dde01687c3ff2, dedicated 44952037270 and 44952037252 action_required; magnetic run jobs empty.
- #177 8a84ab5a623150c1dc2df6f8614e4b5f0df7d485, 44953750468 action_required, jobs empty.
- #178 5ce3ddc293417ffea43c79b99b16e36ff1594186, 44954103336 action_required, jobs empty.
- #179 cb0549a92dc2d7293196788d6936f21418098, commit run list returned empty this time; previously identified 44955089236 job list still empty, prior action_required status not freshly reconfirmed via that endpoint.
- #183 8a6ffd4b9d91a5e3f41238da841b2a64b70a846c, integration 44958061416 action_required, jobs empty, no dedicated run returned; original kernel/axiom audit remains unconfirmed. Related gel #217 exact 34e63926f591fc23797c7f47091a69b0ed81d007 dedicated 45150887605 success and #221 exact 121da387b03c96373fb7863f4ba48f1e4c139ed7 dedicated 45111361398 success rechecked. Separate effective model, not pure gravity. Next gel test remains unpinned long-chain coupling of nonconvex bump; mobile continuum defects, Lorentz, equivalence principle, quantum physics open.
- #270 a64d9e20dfb7e74ddf7f228bc81573c75d66206d dedicated 45500923284 and #274 160baa4c027728e6a1df1e1de26b8fc9e2dbd976 dedicated 45710839538 action_required, jobs empty.
- A/B: #279 70a470e9019982164f488b4c42f5019a99a94513, 45719459506 success rechecked, compact small exact constraint-compatible data with local invariant nonlinear curvature blow-up. General canonical energy, global extension and genericity remain open.
- C: #286 568fed86bb9f16c8f2c7f778f3a85426b7d3f4f5, 45722510960 success; #291 44c24a1cb2091b93ca09ea82a589b0e68a3fabdc, 45903521710 success rechecked. Fixed analytic-background inner linear uniqueness modulo flat gauge, smooth exterior rigidity in stated classes. Nonlinear inner rigidity, horizon formation, causal selection and physical time orientation open. Next finite C test remains smooth unique continuation or counterexample under weaker assumptions.
- #299 eb5563e61e6561575c2dc084aaefdde7aea38843, 46196954064 success rechecked. This note evades its actual Poincare hypothesis, not its conclusion under that hypothesis.

Next gate for compactification: test whether allowing external expansion or warping can produce a controlled ratio of background variation rate to KK gap without extra primitive fields, or derive an invariant lower bound/obstruction. Do not assume external metric flatness means Lorentz invariance of the full background. Main unchanged; all branches remain separate.
