# 2026-11-29 — Exact Poincare symmetry modulo vertical isometries still splits

## Bounded problem and result

Continue #296, which assumed an actual lifted Poincare action. Can exact external Poincare symmetry close only modulo internal gauge isometries, with noncommuting lifted translations supplying a background field strength, and thereby evade the compact vacuum no-go?

NO under the following explicit hypotheses. Let (M,g) be a connected Lorentzian manifold of index one, pi a smooth surjective submersion onto Minkowski4, and every fiber connected, compact, boundaryless and Riemannian in its induced metric. Assume a finite-dimensional Lie group G acts effectively and smoothly by actual isometries of g, with a smooth surjective homomorphism p:G -> Poincare^+(1,3), and pi equivariant for p. No choice of a group section, product coordinates, block diagonal metric, or compactness of the full vertical kernel is assumed. The group may be replaced by its identity component, which maps onto the connected base group. The assumption is about actual isometries of the chosen background, not arbitrary gauge equivalence classes of metrics, approximate symmetries, or a group acting on all solutions.

The Lie algebra exact sequence 0 -> k -> g_Lie -> iso(1,3) -> 0 splits with a commuting ideal complement. Integrating the complement supplies the genuine lifted connected spin-cover Poincare action required in #296. Consequently the same warped-product conclusion follows and vacuum Ric=0 forces constant warp and Ric_K=0. This is a hand proof using standard Lie theory, supported by exact finite algebra checks; no priority or Lean proof claim.

## 1. Restrict the isotropy preimage to a single fiber

Write K=pi^-1(0), l=so(1,3), V=R^4 translations. Write h=p_*^-1(l), k=ker p_*. Restrict the vector fields in h to K: these are Killing fields tangent to K, since the corresponding base transformations fix the origin. Use the compatible bracket sign convention for infinitesimal actions. Restriction is a Lie homomorphism r:h -> kill(K). The restriction r|_k is injective, as follows.

If a vertical Killing vector X vanishes on K, then its covariant derivative at a point of K vanishes on all tangent vectors to K. Moreover X is a section of the vertical tangent distribution near that point; since X itself is zero there, its covariant derivative in *any* direction is vertical (expand X in a local vertical frame). Skewness of the Killing derivative and its vanishing on vertical arguments imply its image is orthogonal to the vertical distribution. The vertical distribution is positive definite, so the intersection with its orthogonal complement is zero. Thus X and nabla X vanish at one point. A Killing field on a connected pseudo-Riemannian manifold is determined by this first jet, via the Jacobi equation on geodesics and propagation through normal neighborhoods. It follows X=0 everywhere; effectiveness gives injectivity. No assertion about compactness of the entire group G is needed.

The image a=r(h) is a finite-dimensional compact-type Lie algebra: its invariant positive definite inner product is the L2 integral over the compact Riemannian K of its Killing fields. The subalgebra b=r(k) is an ideal of a. The quotient a/b also admits an invariant positive definite inner product, by identifying it with the orthogonal complement of b (invariance makes that complement stable). There is a surjective homomorphism
    l=h/k -> a/b.
It is zero: l is real simple, so a nonzero map would be injective, giving l a positive definite invariant inner product. This is impossible for the real noncompact Lorentz algebra; for instance ad of a boost has real nonzero eigenvalues, incompatible with skew-adjointness. The exact Gram test independently gives rank 19 on 21 symmetric entries, with trace zero for every invariant form.

Thus a=b. For each H in h there is a unique K0 in k with r(H)=r(K0). Consequently h0=ker r maps isomorphically onto l, and h=h0 direct_sum k as vector spaces. Since [h0,k] lies in k and restricts to zero, injectivity shows [h0,k]=0. In particular the actual lifted Lorentz algebra acts trivially on the kernel, without assuming the kernel is Abelian or its global group compact.

## 2. Select translations equivariantly; no mixed curvature survives

Let t=p_*^-1(V). The adjoint action of h0 makes the short exact sequence
    0 -> k -> t -> V -> 0
one of finite-dimensional real l-modules, with k a trivial module and V the standard four-vector module. Complete reducibility for semisimple real Lie algebras (equivalently complexify and use Weyl complete reducibility, then take a real equivariant projection) provides an equivariant linear section j:V->t. It is unique because Hom_l(V,k)=0 (there is no invariant covector on V; explicit rank 4/4 below). In particular [H,j(v)]=j(Hv).

The bracket of two lifted translations lies in k, since their projections commute. Jacobi makes (v,w) -> [j(v),j(w)] an equivariant alternating map Lambda² V -> k. Since k is trivial and there is no nonzero invariant alternating 2-form on the Lorentz four-vector representation (rank 6/6 below), this map vanishes. Likewise for any fixed Z in k, v -> [j(v),Z] is equivariant with trivial target k, so is zero. Hence
    [j(V),j(V)]=0, [j(V),k]=0.
The subalgebra h0 semidirect j(V) maps isomorphically onto iso(1,3) and commutes with k. Together they span g_Lie, proving the claimed Lie algebra splitting. In particular this proof is not restricted to central extensions or to a kernel whose group is a torus. An arbitrary non-equivariant choice of lifts can still have nonzero commutators; the result is the existence of an actual commuting translation lift, not that every arbitrary connection is flat.

The section integrates to a homomorphism from the simply connected group R^4 semidirect Spin^+(1,3) to G, whose composition with p is the standard covering map (by uniqueness from its differential). The resulting actual isometric action on M meets #296's assumptions. Alternatively its Lorentz subgroup fixes K pointwise because its infinitesimal fields vanish there and it is connected. Translating K gives the global equivariant product diffeomorphism, as in #296. The covering center acts trivially on all M in those coordinates; no global projective phase is claimed for separate matter fields.

## 3. Vacuum conclusion and falsification check

Apply #296 to obtain g=e^{2A(y)} eta+g_K in the equivariant product coordinates. The orthogonal horizontal distribution of this metric is integrable: its horizontal lifts of the four coordinate translations commute. Thus there is no nonzero curvature of the background metric's orthogonal bundle connection hidden by the modulo-gauge lift in this class. This is a statement about the metric connection of this background, not an arbitrary separately chosen connection or all fluctuations.

Ric_M=0 now implies Delta_K(e^{4A})=0, hence constant A on connected closed K, and Ric_K=0. By integrated Killing Bochner, all internal Killing fields are parallel and commute. The continuous ordinary Killing-vector KK gauge sector has only an Abelian algebra, so cannot supply SU(3) or SU(2). It may supply U(1) factors but their phenomenology is not established. No matter, independent spinor, gauge field, flux or extra time direction was added.

The restriction to geometric compact-fiber isotropy is necessary in the extension argument. The known Maxwell algebra is a noncentral extension of Poincare with [P_mu,P_nu]=Z_mu_nu, an Abelian six-dimensional kernel transforming as an antisymmetric Lorentz tensor, not a trivial module. Our exact boost spectrum on Lambda² V is (-1,-1,0,0,1,1), hence that action cannot preserve a positive definite inner product. It cannot arise in the above compact-fiber exact isometric extension, but is not an algebraic impossibility in general. This is a sharp obstruction to this specific escape, not a proof that noncompact realizations are physically viable.

Prior work: Bonanos and Gomis, A note on the Chevalley–Eilenberg Cohomology for the Galilei and Poincare Algebras (2009), arXiv:0808.2243, DOI 10.1088/1751-8113/42/14/145206, treats central and noncentral extensions. Gomis and Kleinschmidt, On free Lie algebras and particles in electro-magnetic fields (2017), arXiv:1705.05854, DOI 10.1007/JHEP07(2017)085, treats Maxwell and higher extensions. Our script separately verifies the known trivial scalar H^2 result; the new repository contribution is the geometric restriction and split argument for arbitrary vertical-isometry kernels satisfying the above hypotheses. No novelty priority claim relative to all literature.

## 4. Exact computational audit

Actually run locally with Python and SymPy 1.14.0: python -B tools/check_poincare_modulo_gauge.py. Four groups passed:
- invariant covectors rank 4/4 and invariant alternating forms rank 6/6;
- invariant Lorentz Gram space dimension 2 and trace identically zero;
- Chevalley–Eilenberg d2*d1=0; ranks d1=10, d2=35, so H^2 dimension 45-35-10=0;
- Maxwell kernel boost characteristic polynomial lambda²(lambda²-1)².
The first run passed the first three groups but failed a structural equality test comparing two equivalent factorizations of the characteristic polynomial; corrected to expand their difference and reran, all four passed. SHA256 ef0978cce2bb08830864cdd26ac5b8621ba69e8baa9920a90db51ac96619de4c, Git blob 4ab335d1906a2bbe40eed180a159ebba7ba12f73; fetched uploaded blob matched. Dedicated CI reruns this exact script. No Lean kernel proof or numerical simulation in this iteration. Standard complete reducibility, Killing first-jet uniqueness and the global Lie integration are used analytically, not proved by the rank calculations.

## 5. Cross-branch verification ledger, checked 2026-11-29

All following original PR heads fetched again. Dedicated workflow status action_required with zero returned jobs is not a compilation failure, and no compiler log or failed axiom audit was observed. Do not rewrite code to manufacture a fix for a blocked runner.
- #176 ba1dc78f9be0ca3867fcaeb5b51dde01687c3ff2; 44952037270 and 44952037252 action_required, both jobs empty.
- #177 8a84ab5a623150c1dc2df6f8614e4b5f0df7d485; 44953750468 action_required, jobs empty.
- #178 5ce3ddc293417ffea43c79b99b16e36ff1594186; 44954103336 action_required, jobs empty.
- #179 cb0549a92dc2d7297093196788d6936f21418098; 44955089236 action_required, jobs empty.
- #183 8a6ffd4b9d91a5e3f41238da841b2a64b70a846c; only integration/dependency/reachability runs returned, all action_required; integration 44958061416 jobs empty. Re-read dedicated workflow and Lean source: seven theorem declarations, --trust=0 compilation and #print axioms check allowing only propext, Classical.choice, Quot.sound. These are the workflow specification, not evidence of its execution. No dedicated latest-head run returned. #217 34e63926f591fc23797c7f47091a69b0ed81d007, dedicated 45150887605 success; independent #221 121da387b03c96373fb7863f4ba48f1e4c139ed7, 45111361398 success. Neither certifies original #183 exact head. Effective gel branch remains distinct from metric-only vacuum. Next gel finite test: nonconvex bump stability under coupling to arbitrarily long unpinned chain; mobile positive-energy localized objects, continuum/non-spherical stability, Lorentz symmetry, equivalence principle and quantum theory remain open.
- #270 a64d9e20dfb7e74ddf7f228bc81573c75d66206d; 45500923284 action_required, jobs empty.
- #274 160baa4c027728e6a1df1e1de26b8fc9e2dbd976; 45710839538 action_required, jobs empty.
- A: #275 finite-norm compact linear data, #279 small exact nonlinear vacuum data, head 70a470e9019982164f488b4c42f5019a99a94513, 45719459506 success rechecked. No general global canonical-energy or genericity claim.
- B: #279 invariant local nonlinear curvature blow-up, #280 coexistence with chronology violation; general nonlinear stability/inextendibility open.
- C: #281 one-way barrier, #283 formal symmetry, #286 smooth exterior rigidity, head 568fed86bb9f16c8f2c7f778f3a85426b7d3f4f5, 45722510960 success rechecked; #291 inner fixed analytic background linear uniqueness modulo gauge, head 44c24a1cb2091b93ca09ea82a589b0e68a3fabdc, 45903521710 success rechecked. General smooth nonlinear inner rigidity, horizon formation, causal selection and time orientation open. Next finite time test: inspect smooth unique continuation or construct counterexample under weaker assumptions, not assume causality.
- #260 f251f656b04f8991c468f6df234c94a0df095f4e, 45278639134 dedicated and integration 45278639027 success rechecked; noncompact warped obstruction under its finite kinetic norm hypotheses.
- #296 f91874f2b0daa5bbd7fe6e64bec5bae6530924ea, 46076133495 success rechecked, all dedicated job steps successful. This PR strengthens its lift assumption to modulo actual vertical isometries, not symmetry merely on equivalence classes without an isometric group action.

Next compactification gate: investigate a quantitative relaxation of exact background Lorentz invariance or an explicit noncompact internal metric with non-Abelian Killing fields and finite kinetic norms beyond the #260 hypotheses. Do not conflate representation algebras with physical particle spectra. No chiral fermions, quantum mechanics, anomaly cancellation or known interactions reconstructed by this no-go. No main merge; keep all branches separate.
