import Mathlib

/-!
# Cantor mirror tower (合わせ鏡)
A diagonal witness is promoted to a cylinder of witnesses. Taking the product
with that cylinder and lifting the old observation preserves its image up to
equivalence while creating new free coordinates. No topology is implicit.
-/

namespace CantorMirror

universe u v

noncomputable section

def diagonal {X : Type u} (f : X → Set X) : Set X :=
  {x | x ∉ f x}

theorem diagonal_not_image {X : Type u} (f : X → Set X) (x : X) :
    diagonal f ≠ f x := by
  intro h
  have e : (x ∈ f x ↔ x ∉ f x) := by
    have q : (x ∈ diagonal f ↔ x ∉ f x) := Iff.rfl
    rw [h] at q
    exact q
  by_cases p : x ∈ f x
  · exact (e.mp p) p
  · exact p (e.mpr p)

def Covers {X : Type u} (f : X → Set X) (T : Set X) : Prop :=
  ∀ x, ∃ t, t ∈ T ∧ f t = f x

def UniqueRep {X : Type u} (f : X → Set X) (T : Set X) : Prop :=
  ∀ a b, a ∈ T → b ∈ T → f a = f b → a = b

def Cylinder {X : Type u} (f : X → Set X) (T : Set X) :=
  {A : Set X // ∀ t ∈ T, (t ∈ A ↔ t ∉ f t)}

def diagonalPoint {X : Type u} (f : X → Set X) (T : Set X) :
    Cylinder f T :=
  ⟨diagonal f, by intro t ht; rfl⟩

theorem cylinder_not_image {X : Type u} (f : X → Set X) (T : Set X)
    (hT : Covers f T) (A : Cylinder f T) (x : X) : A.val ≠ f x := by
  intro h
  obtain ⟨t, ht, heq⟩ := hT x
  have e := A.property t ht
  rw [h.trans heq.symm] at e
  by_cases p : t ∈ f t
  · exact (e.mp p) p
  · exact p (e.mpr p)

def restrictFree {X : Type u} (f : X → Set X) (T : Set X)
    (A : Cylinder f T) : Set {x : X // x ∉ T} :=
  {x | x.val ∈ A.val}

def extendFree {X : Type u} (f : X → Set X) (T : Set X)
    (B : Set {x : X // x ∉ T}) : Cylinder f T :=
  ⟨{x | (x ∈ T ∧ x ∉ f x) ∨ ∃ h : x ∉ T, ⟨x, h⟩ ∈ B}, by
    intro t ht
    change ((t ∈ T ∧ t ∉ f t) ∨ ∃ h : t ∉ T, ⟨t, h⟩ ∈ B) ↔ t ∉ f t
    constructor
    · rintro (⟨_, hn⟩ | ⟨hn, _⟩)
      · exact hn
      · exact (hn ht).elim
    · intro hn
      exact Or.inl ⟨ht, hn⟩⟩

/-- The entire cylinder is a power set of the free coordinates, not just an
    arbitrary subset of the missing image. -/
def freeEquiv {X : Type u} (f : X → Set X) (T : Set X) :
    Cylinder f T ≃ Set {x : X // x ∉ T} where
  toFun := restrictFree f T
  invFun := extendFree f T
  left_inv := by
    intro A
    apply Subtype.ext
    apply Set.ext
    intro x
    change ((x ∈ T ∧ x ∉ f x) ∨
      ∃ h : x ∉ T, (⟨x, h⟩ : {x : X // x ∉ T}) ∈ restrictFree f T A) ↔ x ∈ A.val
    classical
    by_cases hx : x ∈ T
    · constructor
      · rintro (⟨_, hn⟩ | ⟨hn, _⟩)
        · exact (A.property x hx).mpr hn
        · exact (hn hx).elim
      · intro ha
        exact Or.inl ⟨hx, (A.property x hx).mp ha⟩
    · constructor
      · rintro (⟨ht, _⟩ | ⟨_, hb⟩)
        · exact (hx ht).elim
        · exact hb
      · intro ha
        exact Or.inr ⟨hx, ha⟩
  right_inv := by
    intro B
    apply Set.ext
    intro x
    change ((x.val ∈ T ∧ x.val ∉ f x.val) ∨
      ∃ h : x.val ∉ T, (⟨x.val, h⟩ : {x : X // x ∉ T}) ∈ B) ↔ x ∈ B
    constructor
    · rintro (⟨ht, _⟩ | ⟨_, hb⟩)
      · exact (x.property ht).elim
      · exact hb
    · intro hb
      exact Or.inr ⟨x.property, hb⟩

/-- Select a representative of each value; the only choice is explicit. -/
noncomputable def representative {X : Type u} (f : X → Set X)
    (a : Set.range f) : X := Classical.choose a.property

theorem representative_spec {X : Type u} (f : X → Set X) (a : Set.range f) :
    f (representative f a) = a.val := Classical.choose_spec a.property

def representatives {X : Type u} (f : X → Set X) : Set X :=
  Set.range (representative f)

theorem representatives_cover {X : Type u} (f : X → Set X) :
    Covers f (representatives f) := by
  intro x
  let a : Set.range f := ⟨f x, ⟨x, rfl⟩⟩
  exact ⟨representative f a, ⟨a, rfl⟩, representative_spec f a⟩

theorem representatives_unique {X : Type u} (f : X → Set X) :
    UniqueRep f (representatives f) := by
  intro a b ha hb h
  obtain ⟨i, hi⟩ := ha
  obtain ⟨j, hj⟩ := hb
  have e : i = j := by
    apply Subtype.ext
    calc
      i.val = f (representative f i) := (representative_spec f i).symm
      _ = f a := congrArg f hi
      _ = f b := h
      _ = f (representative f j) := (congrArg f hj).symm
      _ = j.val := representative_spec f j
  exact hi.symm.trans ((congrArg (representative f) e).trans hj)

/-- The lifted observation ignores the entire new factor. -/
def lift {X : Type u} (f : X → Set X) (Y : Type v) :
    X × Y → Set (X × Y) :=
  fun z => {w | w.1 ∈ f z.1}

theorem lift_eq_iff {X : Type u} {Y : Type v} (f : X → Set X)
    (a b : X × Y) : lift f Y a = lift f Y b ↔ f a.1 = f b.1 := by
  constructor
  · intro h
    apply Set.ext
    intro x
    exact Iff.of_eq (congrArg (fun S : Set (X × Y) => (x, a.2) ∈ S) h)
  · intro h
    change {w : X × Y | w.1 ∈ f a.1} = {w : X × Y | w.1 ∈ f b.1}
    rw [h]

/-- Every old image value corresponds to exactly one new image value. -/
noncomputable def imageEquiv {X : Type u} {Y : Type v}
    (f : X → Set X) (y : Y) : Set.range f ≃ Set.range (lift f Y) where
  toFun a := ⟨{z | z.1 ∈ a.val}, by
    obtain ⟨x, hx⟩ := a.property
    refine ⟨(x, y), ?_⟩
    change {z : X × Y | z.1 ∈ f x} = {z : X × Y | z.1 ∈ a.val}
    rw [hx]⟩
  invFun b := ⟨{x | (x, y) ∈ b.val}, by
    obtain ⟨z, hz⟩ := b.property
    refine ⟨z.1, ?_⟩
    apply Set.ext
    intro x
    change x ∈ f z.1 ↔ (x, y) ∈ b.val
    rw [← hz] <;> rfl⟩
  left_inv := by
    intro a
    apply Subtype.ext
    rfl
  right_inv := by
    intro b
    obtain ⟨z, hz⟩ := b.property
    apply Subtype.ext
    apply Set.ext
    intro w
    change (w.1, y) ∈ b.val ↔ w ∈ b.val
    rw [← hz] <;> rfl

structure State where
  X : Type u
  f : X → Set X
  T : Set X
  cover : Covers f T
  unique : UniqueRep f T

noncomputable def fromMap {X : Type u} (f : X → Set X) : State.{u} :=
  ⟨X, f, representatives f, representatives_cover f, representatives_unique f⟩

/-- Retain the old representatives at the distinguished diagonal point. -/
def step (s : State.{u}) : State.{u} where
  X := s.X × Cylinder s.f s.T
  f := lift s.f (Cylinder s.f s.T)
  T := {z | z.1 ∈ s.T ∧ z.2 = diagonalPoint s.f s.T}
  cover := by
    intro z
    obtain ⟨t, ht, heq⟩ := s.cover z.1
    exact ⟨(t, diagonalPoint s.f s.T), ⟨ht, rfl⟩, (lift_eq_iff s.f _ _).mpr heq⟩
  unique := by
    intro a b ha hb h
    change a.1 ∈ s.T ∧ a.2 = diagonalPoint s.f s.T at ha
    change b.1 ∈ s.T ∧ b.2 = diagonalPoint s.f s.T at hb
    exact Prod.ext (s.unique a.1 b.1 ha.1 hb.1 ((lift_eq_iff s.f a b).mp h))
      (ha.2.trans hb.2.symm)

def projection (s : State.{u}) : (step s).X → s.X := Prod.fst

def sectionMap (s : State.{u}) : s.X → (step s).X :=
  fun x => (x, diagonalPoint s.f s.T)

theorem projection_section (s : State.{u}) (x : s.X) :
    projection s (sectionMap s x) = x := rfl

theorem projection_surjective (s : State.{u}) : Function.Surjective (projection s) :=
  fun x => ⟨sectionMap s x, rfl⟩

theorem section_injective (s : State.{u}) : Function.Injective (sectionMap s) := by
  intro a b h
  exact congrArg (projection s) h

noncomputable def stepImageEquiv (s : State.{u}) :
    Set.range s.f ≃ Set.range (step s).f :=
  imageEquiv s.f (diagonalPoint s.f s.T)

def iterate (s : State.{u}) : Nat → State.{u}
  | 0 => s
  | n + 1 => step (iterate s n)

noncomputable def iterateImageEquiv (s : State.{u}) :
    (n : Nat) → Set.range s.f ≃ Set.range (iterate s n).f
  | 0 => Equiv.refl _
  | n + 1 => (iterateImageEquiv s n).trans (stepImageEquiv (iterate s n))

/-- Inverse limit as a set of compatible threads; no topology asserted. -/
def InverseLimit (s : State.{u}) :=
  {a : (n : Nat) → (iterate s n).X //
    ∀ n, projection (iterate s n) (a (n + 1)) = a n}

def thread (s : State.{u}) (x : s.X) : (n : Nat) → (iterate s n).X
  | 0 => x
  | n + 1 => sectionMap (iterate s n) (thread s x n)

def coherentThread (s : State.{u}) (x : s.X) : InverseLimit s :=
  ⟨thread s x, fun n => projection_section (iterate s n) (thread s x n)⟩

theorem inverseLimit_projects_surjectively (s : State.{u}) :
    Function.Surjective (fun a : InverseLimit s => a.val 0) :=
  fun x => ⟨coherentThread s x, rfl⟩

/-- Constant-empty seed: choose the one representative explicitly. -/
def emptySeed (X : Type u) (x0 : X) : State.{u} where
  X := X
  f := fun _ => ∅
  T := {x0}
  cover := by
    intro x
    exact ⟨x0, by simp, rfl⟩
  unique := by
    intro a b ha hb _
    have ha' : a = x0 := by simpa using ha
    have hb' : b = x0 := by simpa using hb
    exact ha'.trans hb'.symm

def realSeed : State := emptySeed ℝ 0

theorem real_cylinder_iff (A : Set ℝ) :
    (∀ t ∈ realSeed.T, (t ∈ A ↔ t ∉ realSeed.f t)) ↔ (0 : ℝ) ∈ A := by
  change (∀ t ∈ ({0} : Set ℝ), (t ∈ A ↔ t ∉ (∅ : Set ℝ))) ↔ (0 : ℝ) ∈ A
  simp

end

end CantorMirror
