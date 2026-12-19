import Mathlib

/-!
# Odor topology: independent extension of PR #305

A split tower is represented by stage homeomorphisms
`X (n+1) ≃ₜ X n × C n`, with bonding maps equal to the first
projection after this identification. The inverse limit has the subtype
topology inherited from the product. No import from PR #305 is required.

Status: candidate formalization; only a successful Lean build and axiom
audit certify it. In particular, the representative/cardinal recursion
of #305 is not reproved here.
-/

namespace OdorTopology

open Set Filter Topology TopologicalSpace
universe u v w

noncomputable section

section Tower

variable {X : ℕ → Type u} {C : ℕ → Type v}
variable [∀ n, TopologicalSpace (X n)] [∀ n, TopologicalSpace (C n)]
variable (e : ∀ n, X (n + 1) ≃ₜ X n × C n)

abbrev Threads :=
  {a : (n : ℕ) → X n // ∀ n, (e n (a (n + 1))).1 = a n}

def assemble (p : X 0 × ((n : ℕ) → C n)) : (n : ℕ) → X n
  | 0 => p.1
  | n + 1 => (e n).symm (assemble p n, p.2 n)

theorem assemble_coherent (p : X 0 × ((n : ℕ) → C n)) (n : ℕ) :
    (e n (assemble e p (n + 1))).1 = assemble e p n := by
  simp [assemble]

theorem continuous_assemble (n : ℕ) :
    Continuous (fun p : X 0 × ((n : ℕ) → C n) => assemble e p n) := by
  induction n with
  | zero => exact continuous_fst
  | succ n ih =>
    change Continuous (fun p : X 0 × ((n : ℕ) → C n) =>
      (e n).symm (assemble e p n, p.2 n))
    exact (e n).symm.continuous.comp
      (ih.prodMk ((continuous_apply n).comp continuous_snd))

/-- The actual subtype inverse limit, not merely an equivalent set. -/
def threadHomeo : Threads e ≃ₜ X 0 × ((n : ℕ) → C n) where
  toFun a := (a.1 0, fun n => (e n (a.1 (n + 1))).2)
  invFun p := ⟨assemble e p, assemble_coherent e p⟩
  left_inv a := by
    apply Subtype.ext
    funext n
    change assemble e (a.1 0, fun k => (e k (a.1 (k + 1))).2) n = a.1 n
    induction n with
    | zero => rfl
    | succ n ih =>
      simp only [assemble, ih]
      rw [← a.2 n]
      exact (e n).symm_apply_apply _
  right_inv p := by
    apply Prod.ext
    · rfl
    · funext n
      change (e n (assemble e p (n + 1))).2 = p.2 n
      simp [assemble]
  continuous_toFun := by
    refine ((continuous_apply 0).comp continuous_subtype_val).prodMk
      (continuous_pi ?_)
    intro n
    exact continuous_snd.comp
      ((e n).continuous.comp ((continuous_apply (n + 1)).comp continuous_subtype_val))
  continuous_invFun := by
    exact (continuous_pi (fun n => continuous_assemble e n)).subtype_mk _

/-- All factors are nonempty; compactness is exactly that of the seed. -/
theorem compact_threads_iff [∀ n, CompactSpace (C n)] [∀ n, Nonempty (C n)] :
    CompactSpace (Threads e) ↔ CompactSpace (X 0) := by
  constructor
  · intro h
    letI : CompactSpace (Threads e) := h
    letI : CompactSpace (X 0 × ((n : ℕ) → C n)) := (threadHomeo e).compactSpace
    exact Function.Surjective.compactSpace
      (f := (Prod.fst : X 0 × ((n : ℕ) → C n) → X 0))
      continuous_fst
      (fun x => ⟨(x, fun n => Classical.choice (inferInstance : Nonempty (C n))), rfl⟩)
  · intro h
    letI : CompactSpace (X 0) := h
    exact (threadHomeo e).symm.compactSpace

/-- Compact Hausdorff factors also preserve local compactness both ways. -/
theorem locallyCompact_threads_iff
    [∀ n, CompactSpace (C n)] [∀ n, T2Space (C n)] [∀ n, Nonempty (C n)] :
    LocallyCompactSpace (Threads e) ↔ LocallyCompactSpace (X 0) := by
  rw [(threadHomeo e).locallyCompactSpace_iff]
  constructor
  · intro h
    letI : LocallyCompactSpace (X 0 × ((n : ℕ) → C n)) := h
    letI : Nonempty ((n : ℕ) → C n) :=
      ⟨fun n => Classical.choice (inferInstance : Nonempty (C n))⟩
    exact (isOpenQuotientMap_fst (X := X 0) (Y := ((n : ℕ) → C n))).locallyCompactSpace
  · intro h
    letI : LocallyCompactSpace (X 0) := h
    infer_instance

end Tower

section Cube

/-- Product of binary function spaces is a binary function space on a sigma type. -/
def flatten (D : ℕ → Type w) :
    ((n : ℕ) → D n → Bool) ≃ₜ ((Σ n, D n) → Bool) where
  toFun g i := g i.1 i.2
  invFun g n i := g ⟨n, i⟩
  left_inv g := by
    funext n i
    rfl
  right_inv g := by
    funext i
    cases i
    rfl
  continuous_toFun := by
    apply continuous_pi
    intro i
    exact (continuous_apply i.2).comp (continuous_apply i.1)
  continuous_invFun := by
    apply continuous_pi
    intro n
    apply continuous_pi
    intro i
    exact continuous_apply ⟨n, i⟩

def cubeCongr {I : Type u} {J : Type v} (h : I ≃ J) :
    (I → Bool) ≃ₜ (J → Bool) where
  toFun b j := b (h.symm j)
  invFun c i := c (h i)
  left_inv b := by funext i; simp
  right_inv c := by funext j; simp
  continuous_toFun := continuous_pi (fun j => continuous_apply (h.symm j))
  continuous_invFun := continuous_pi (fun i => continuous_apply (h i))

def cubeThreadHomeo {X : ℕ → Type u}
    [∀ n, TopologicalSpace (X n)] (D : ℕ → Type v)
    (e : ∀ n, X (n + 1) ≃ₜ X n × (D n → Bool)) :
    Threads e ≃ₜ X 0 × ((Σ n, D n) → Bool) :=
  (threadHomeo e).trans ((Homeomorph.refl (X 0)).prodCongr (flatten D))

/-- A single constrained cylinder in the ambient binary product. -/
abbrev Cylinder {A : Type u} (T : Set A) (fixed : A → Bool) :=
  {b : A → Bool // ∀ i ∈ T, b i = fixed i}

/-- The cylinder topology is the ambient subtype topology, not the discrete topology. -/
def cylinderHomeo {A : Type u} (T : Set A) (fixed : A → Bool) :
    Cylinder T fixed ≃ₜ ({i : A // i ∉ T} → Bool) := by
  classical
  refine {
    toFun := fun b i => b.1 i.1
    invFun := fun c => ⟨fun i => if hi : i ∈ T then fixed i else c ⟨i, hi⟩,
      by intro i hi; simp [hi]⟩
    left_inv := ?_
    right_inv := ?_
    continuous_toFun := ?_
    continuous_invFun := ?_ }
  · intro b
    apply Subtype.ext
    funext i
    by_cases hi : i ∈ T
    · simp [hi, b.2 i hi]
    · simp [hi]
  · intro c
    funext i
    simp [i.2]
  · exact continuous_pi (fun i => (continuous_apply i.1).comp continuous_subtype_val)
  · apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    by_cases hi : i ∈ T
    · simpa [hi] using
        (continuous_const : Continuous (fun _ : ({j : A // j ∉ T} → Bool) => fixed i))
    · simpa [hi] using
        (continuous_apply (⟨i, hi⟩ : {j : A // j ∉ T}))

variable {A : Type u} [TopologicalSpace A] {I : Type v}

theorem cube_compact : CompactSpace (I → Bool) := inferInstance

theorem component_model (x : A) (b : I → Bool) :
    connectedComponent (x, b) = connectedComponent x ×ˢ {b} := by
  rw [connectedComponent_prod, connectedComponent_eq_singleton]

theorem countable_cube_firstCountable [Countable I] :
    FirstCountableTopology (I → Bool) := inferInstance

theorem countable_model_metrizable [MetrizableSpace A] [Countable I] :
    MetrizableSpace (A × (I → Bool)) := inferInstance

/-- Every open neighborhood of b contains a cylinder fixing finitely many bits. -/
theorem finite_support_neighborhood (b : I → Bool) (U : Set (I → Bool))
    (hU : U ∈ 𝓝 b) :
    ∃ F : Finset I, ∀ c : I → Bool, (∀ i ∈ F, c i = b i) → c ∈ U := by
  obtain ⟨V, hVU, hVo, hbV⟩ := mem_nhds_iff.mp hU
  obtain ⟨F, W, hW, hWV⟩ := isOpen_pi_iff.mp hVo b hbV
  refine ⟨F, fun c hc => hVU (hWV ?_)⟩
  intro i hi
  rw [hc i hi]
  exact (hW i hi).2

/-- A countable sequence of neighborhoods cannot be a local base if I is uncountable.
This explicitly formalizes the obstruction, independently of filter-base API. -/
theorem no_countable_local_base (hI : ¬ Countable I) (b : I → Bool)
    (U : ℕ → Set (I → Bool)) (hU : ∀ n, U n ∈ 𝓝 b) :
    ∃ V : Set (I → Bool), V ∈ 𝓝 b ∧ ∀ n, ¬ U n ⊆ V := by
  classical
  choose F hF using fun n => finite_support_neighborhood b (U n) (hU n)
  have hcount : (⋃ n : ℕ, (↑(F n) : Set I)).Countable :=
    Set.countable_iUnion fun n => (F n).finite_toSet.countable
  have hex : ∃ i : I, i ∉ ⋃ n : ℕ, (↑(F n) : Set I) := by
    by_contra! hall
    have heq : (⋃ n : ℕ, (↑(F n) : Set I)) = Set.univ := Set.eq_univ_of_forall hall
    rw [heq] at hcount
    exact hI (Set.countable_univ_iff.mp hcount)
  obtain ⟨i, hi⟩ := hex
  let V : Set (I → Bool) := {c | c i = b i}
  refine ⟨V, ?_, ?_⟩
  · have ho : IsOpen V :=
      (isOpen_discrete ({b i} : Set Bool)).preimage (continuous_apply i)
    exact ho.mem_nhds rfl
  · intro n hsub
    let c : I → Bool := fun j => if j = i then !(b i) else b j
    have hc : c ∈ U n := hF n c (by
      intro j hj
      have hji : j ≠ i := by
        intro he
        subst j
        exact hi (Set.mem_iUnion.mpr ⟨n, hj⟩)
      simp [c, hji])
    have he : c i = b i := hsub hc
    cases hb : b i <;> simp [c, hb] at he

/-- Explicit countably infinite-coordinate Cantor factor.
Finite nonempty discrete seed absorption is separately proved in the research note. -/
def countablyInfiniteCubeCantor (h : I ≃ ℕ) : (I → Bool) ≃ₜ (ℕ → Bool) :=
  cubeCongr h

theorem real_model_locallyCompact : LocallyCompactSpace (ℝ × (I → Bool)) :=
  inferInstance

theorem real_model_not_compact : ¬ CompactSpace (ℝ × (I → Bool)) := by
  intro h
  letI : CompactSpace (ℝ × (I → Bool)) := h
  have hr : CompactSpace ℝ :=
    Function.Surjective.compactSpace
      (f := (Prod.fst : ℝ × (I → Bool) → ℝ)) continuous_fst
      (fun x => ⟨(x, fun _ => false), rfl⟩)
  letI : CompactSpace ℝ := hr
  obtain ⟨M, hM⟩ := (isCompact_univ : IsCompact (Set.univ : Set ℝ)).bddAbove
  have hle : M + 1 ≤ M := hM (Set.mem_univ (M + 1))
  linarith

theorem real_model_component (x : ℝ) (b : I → Bool) :
    connectedComponent (x, b) = Set.univ ×ˢ {b} := by
  rw [component_model, PreconnectedSpace.connectedComponent_eq_univ]

end Cube
end
end OdorTopology
