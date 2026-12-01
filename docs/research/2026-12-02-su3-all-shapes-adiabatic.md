# 2026-12-02 — Uniform adiabatic obstruction over the full three-scale SU(3) vacuum family

## Finite question, assumptions, verdict
Continue #306. Can varying the positive internal shape parameters, including approaching zero scalar curvature, make BOTH all external/internal expansion rates and their proper-time derivatives arbitrarily small in units of the instantaneous first scalar Laplace eigenfrequency? No, uniformly over the three-scale SU(3) family. There is nevertheless a genuine constraint-compatible zero-rate example. The obstruction is therefore second-order, not an unconditional rate bound.

Use the same 12D metric, flat external spatial slices, Gaussian proper time, full compact SU(3), and internal metric diag(A,A,A,B,B,B,B,C) in the fixed Gell-Mann coframe; A,B,C>0. This is the SU(3)-left, U(2)-right invariant three-scale family, not the set of all metrics on SU(3). Set H=a'/a, x=A'/2A, y=B'/2B, z=C'/2C, T=3H+3x+4y+z. Let lambda>0 be the first positive eigenvalue of the scalar Laplace-Beltrami operator of the instantaneous compact metric, and m=sqrt(lambda). No independent scalar field is introduced. Let M=max(|H|,|x|,|y|,|z|) and J=max(|H'|,|x'|,|y'|,|z'|). The success criterion was a family of vacuum data for which M/m and J/lambda both tend to zero; failure is proved below.

## 1. Independent intrinsic curvature and eigenfunction calculation
The oracle computes all structure constants from the eight anti-Hermitian matrices T_i=-i lambda_i/2, then all 64 orthonormal Ricci components with the standard unimodular Lie group formula. This independently verifies #302 and #306:
    r_A=(A^2+2B^2)/(4AB^2), r_B=-3(A-4B+C)/(8B^2), r_C=3C/(4B^2).
In particular r_A=A/(4B^2)+1/(2A) >= 1/(sqrt(2) B) by AM-GM. Equality A=sqrt(2)B, regardless of C. The script checks the equivalent squared polynomial identity exactly.

On this compact unimodular group the scalar Laplacian is the negative weighted sum of squared left-invariant derivatives (positive sign convention for -Delta). In a matrix coefficient of the adjoint representation the weighted Casimir acts on the right vector. The vector T_8 is invariant under the adjoint action of T_1,T_2,T_3,T_8. Direct multiplication in the adjoint matrices gives
    -sum_{i=4}^7 ad(T_i)^2 T_8 = 3 T_8.
Thus the matrix coefficient phi(g)=<T_8, Ad(g) T_8> (with the fixed bi-invariant inner product) is a scalar Laplace eigenfunction of eigenvalue 3/B. It is nonconstant: its value at identity is positive, and its Haar average is zero by absence of nonzero invariant vectors in the adjoint representation of the simple Lie algebra. This is an explicit eigenfunction, not an approximation to the entire spectrum. Consequently
    lambda <= 3/B,
    r_A/lambda >= 1/(3 sqrt(2)).
This argument works at every positive A,B,C even if the actual scalar gap switches representation. There is no assumption of a uniform lower bound on lambda; it may tend to zero in a degenerating shape.

## 2. Uniform obstruction, including a physical tidal version
The vacuum spatial evolution equations of #306 are x'=-r_A-Tx, y'=-r_B-Ty, z'=-r_C-Tz, H'=-TH. The Hamiltonian constraint Q=R+T^2-3H^2-3x^2-4y^2-z^2=0 propagates by Q'=-2TQ, verified symbolically again. Momentum constraints vanish: the second fundamental form is diagonal in the homogeneous frame and all connection coefficients with repeated appropriate indices vanish by antisymmetry of the original structure constants. Local ODE existence holds on the positive-scale domain, and Ric_tt=Q as in #306. These are actual local vacuum data, not merely a variational test.

Since |T|<=11 M, r_A<=J+11M^2. Hence for every such vacuum solution, at every proper time,
    J/lambda + 11 (M/m)^2 >= 1/(3 sqrt(2)).
Equivalently max(M/m,sqrt(J/lambda)) >= sqrt(1/(36 sqrt(2))) ~0.14015. The constant is not claimed optimal. Overall scaling cannot defeat the bound. No assumption that R>0 was used.

There is also a tidal version of the same argument. In the scaled orthonormal spatial frame along Gaussian normal timelike geodesics, the frame is parallel transported and the time-space sectional curvature components have magnitude |h_i'+h_i^2|, where h_i=H,x,y,z with multiplicities 3,3,4,1. This follows directly from nabla_{e_i} partial_t=h_i e_i and nabla_{partial_t} e_i=0. Let P=max_i |h_i'+h_i^2|. The x equation gives r_A=-(x'+x^2)-(T-x)x, so
    P/lambda+10(M/m)^2 >= 1/(3 sqrt(2)).
In particular max(M/m,sqrt(P/lambda)) >= sqrt(1/(33 sqrt(2))) ~0.14638. This concerns a specified physical freely falling observer family and orthonormal tidal components, not coordinate divergences or a universal Lorentz-invariant norm. The tidal identity is a hand derivation, not an extra tensor check in the oracle. Neither bound by itself excludes fast oscillations, averaged effective dynamics or other internal geometries.

## 3. Counterexample to extending #306's first-derivative bound alone
Take arbitrary B>0, A=B, C=9B, a>0 and H=x=y=z=0 at t=0. Then
    (r_A,r_B,r_C)=(3/4,-9/4,27/4)/B,
    R=3r_A+4r_B+r_C=0.
Q=0, and by the constraint propagation and local existence just described there is an exact local 12D vacuum metric with these initial values. The internal isometry group persists; at the instant t=0 every rate is exactly zero. But z'=-27/(4B), and the fundamental matrix coefficient with right vector e_3 has eigenvalue 1/B+1/(3C)=28/(27B). Therefore P/lambda=J/lambda >=729/112 (~6.509) at this point. Vanishing scalar curvature permits a momentarily static internal geometry, not a slowly evolving geometry on all derivative scales. This both invalidates a universal positive first-rate bound across shapes and explains why the new derivative test is required. No claim that the solution is globally complete or dynamically stable.

## 4. Literature and physical limits
Coquereaux, arXiv:2107.12285 (2021), studies precisely left-invariant SU(3) curvature, SU(3)xU(2)-invariant Laplace spectra and modified Casimirs. The weighted Casimir method and Ricci formula are established mathematics, not a new compactification mechanism. Townsend and Wohlfarth PRL 91,061302 (2003), DOI 10.1103/PhysRevLett.91.061302, give earlier time-dependent vacuum compactification context. The inequality and scalar-flat witness above are a repository extension; no priority claim. The spectral gap is only a scalar geometric diagnostic, not the full graviton/gauge spectrum. Proper-time rate bounds are not Einstein-frame observables. Time dependence breaks exact external Poincare symmetry even if the external spatial metric is flat. Classical constraint conservation holds, but effective Yang-Mills truncation, stable couplings, equivalence principle, chiral fermions, anomalies, quantum theory and physical stability are not established. No additional fields or fluxes have been introduced.

Next compactification gate: leave the three-scale homogeneous family, e.g. test complete noncompact Ricci-flat internal spaces with finite effective Planck mass and normalizable non-Abelian Killing modes, with boundary terms explicitly controlled. Do not infer universal no-go from the present family. Maintain independent gel and time branches.

## 5. Reproducibility
Executed python tools/check_su3_shape_adiabatic.py locally with SymPy 1.14.0: three groups passed (all 64 Ricci entries; adjoint and fundamental eigenvectors; inequality identity, constraint propagation and witness). SHA256 211f305b3ffa16a84d1332fcefbcf6691728ae8f8b47c31e08ed75754fd74ffd, Git blob 396bdcb15f4c6ea5efbe3970af83fb1223865646 verified on uploaded commit 37835445f0817d835305e9085ed53ea814c730f9. Hand proof uses standard matrix-coefficient spectral argument and ODE existence. No Lean binary locally; no Lean kernel proof or numerical evolution claimed. Dedicated CI added. Predecessor #306 head d5eefa75f58d332d3da3b0a38d7b27ffc95975ad run 46531819109 job 142247425514 success, exact check and artifact upload successful.

## 6. Cross-branch audit, 2026-12-02
Fresh exact heads and dedicated runs:
- #176 ba1dc78f9be0ca3867fcaeb5b51dde01687c3ff2 runs 44952037270,44952037252 action_required; jobs empty.
- #177 8a84ab5a623150c1dc2df6f8614e4b5f0df7d485 run 44953750468 action_required; jobs empty.
- #178 5ce3ddc293417ffea43c79b99b16e36ff1594186 run 44954103336 action_required; jobs empty.
- #179 cb0549a92dc2d7297093196788d6936f21418098 run 44955089236 action_required; jobs empty.
- #183 8a6ffd4b9d91a5e3f41238da841b2a64b70a846c integration 44958061416 action_required; jobs empty; dedicated workflow exists (passive-gel-delay.yml, includes Lean trust=0 compilation and allowed-axiom audit) but no dedicated run returned for head; actual kernel/axiom results remain unconfirmed. Related gel #217 34e63926f591fc23797c7f47091a69b0ed81d007 run 45150887605 success; #221 121da387b03c96373fb7863f4ba48f1e4c139ed7 run 45111361398 success. Independent effective-medium branch; next unpinned long-chain coupling of nonconvex bump, not pure gravity. No job failure identified in blocked original heads; no speculative repair or approval bypass.
- #270 a64d9e20dfb7e74ddf7f228bc81573c75d66206d run 45500923284 and #274 160baa4c027728e6a1df1e1de26b8fc9e2dbd976 run 45710839538 action_required, jobs empty.
- A/B #279 70a470e9019982164f488b4c42f5019a99a94513 run 45719459506 success: small compact exact constraint-compatible data, local invariant nonlinear blow-up. General canonical energy, genericity, global extension still open.
- C #286 568fed86bb9f16c8f2c7f778f3a85426b7d3f4f5 run 45722510960 success, #291 44c24a1cb2091b93ca09ea82a589b0e68a3fabdc run 45903521710 success. Fixed analytic-background inner linear uniqueness modulo flat gauge and stated smooth exterior result. General smooth nonlinear inner rigidity, horizon formation, causal selection, thermodynamic and physical time orientation remain open. Next C gate smooth unique continuation or counterexample. No universal chronology protection conclusion.
- #302 9d2de01b9fcae7af504ccd96a153a6945ed6eae3 run 46317840559 success; #306 as above.
All older branches left unchanged. Draft only, no main merge, no new automation.
