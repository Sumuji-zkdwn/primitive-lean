import Mathlib

/-!
Standalone candidate formalization accompanying the research archive.
Not yet compiled against the repository's pinned toolchain.
No new axioms, sorry, or native_decide.
-/

namespace SmootherPlaneRecursiveGeometry

abbrev Mat3 (R : Type*) := Matrix (Fin 3) (Fin 3) R

section Algebra

variable {R : Type*} [CommRing R]

def shear (a : R) : Mat3 R :=
  !![1, a, 0; 0, 1, 0; 0, 0, 1]

def shear23 (a : R) : Mat3 R :=
  !![1, 0, 0; 0, 1, a; 0, 0, 1]

def shear13 (a : R) : Mat3 R :=
  !![1, 0, a; 0, 1, 0; 0, 0, 1]

def cycle : Mat3 R :=
  !![0, 0, 1; 1, 0, 0; 0, 1, 0]

def cycleInv : Mat3 R :=
  !![0, 1, 0; 0, 0, 1; 1, 0, 0]

def returnDir : Mat3 R :=
  !![1, 0, 0; 0, 0, 1; 0, -1, 0]

def returnDirInv : Mat3 R :=
  !![1, 0, 0; 0, 0, -1; 0, 1, 0]

theorem shear_add (a b : R) :
    shear a * shear b = shear (a + b) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [shear, Matrix.mul_apply, Fin.sum_univ_three] <;> ring

theorem shear_zero :
    shear (0 : R) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [shear, Matrix.one_apply]

theorem shear_cancel (a : R) :
    shear a * shear (-a) = 1 := by
  rw [shear_add, add_neg_cancel, shear_zero]

theorem cycle_conjugation (a : R) :
    cycle * shear a * cycleInv = shear23 a := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [cycle, cycleInv, shear, shear23, Matrix.mul_apply,
      Fin.sum_univ_three] <;> ring

theorem return_conjugation (a : R) :
    returnDir * shear13 a * returnDirInv = shear a := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [returnDir, returnDirInv, shear13, shear, Matrix.mul_apply,
      Fin.sum_univ_three] <;> ring

theorem adjacent_commutator (a b : R) :
    shear a * shear23 b * shear (-a) * shear23 (-b) =
      shear13 (a * b) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [shear, shear23, shear13, Matrix.mul_apply,
      Fin.sum_univ_three] <;> ring

/-- Reuse the output direction instead of adding more dimensions. -/
def recycledProduct (a b : R) : Mat3 R :=
  returnDir *
    (shear a * (cycle * shear b * cycleInv) * shear (-a) *
      (cycle * shear (-b) * cycleInv)) *
    returnDirInv

theorem recycled_product (a b : R) :
    recycledProduct a b = shear (a * b) := by
  unfold recycledProduct
  rw [cycle_conjugation, cycle_conjugation,
    adjacent_commutator, return_conjugation]

/-- The coefficient recurrence for repeated recycled multiplication. -/
def squareIterate (h : R) : Nat → R
  | 0 => h
  | n + 1 => squareIterate h n * squareIterate h n

theorem square_iterate_pow (h : R) (n : Nat) :
    squareIterate h n = h ^ (2 ^ n) := by
  induction n with
  | zero => simp [squareIterate]
  | succ n ih =>
      rw [squareIterate, ih, pow_succ (2 : Nat), pow_mul, pow_two]

theorem recycled_step (h : R) (n : Nat) :
    recycledProduct (squareIterate h n) (squareIterate h n) =
      shear (h ^ (2 ^ (n + 1))) := by
  rw [recycled_product]
  change shear (squareIterate h (n + 1)) = _
  rw [square_iterate_pow]

end Algebra

section Costs

/-- Expanded word length of the balanced recycled product. -/
def expandedLength : Nat → Nat
  | 0 => 1
  | n + 1 => 4 * expandedLength n + 6

theorem expanded_length_closed (n : Nat) :
    expandedLength n + 2 = 3 * 4 ^ n := by
  induction n with
  | zero => decide
  | succ n ih =>
      rw [expandedLength, pow_succ]
      omega

/-- Exact critical midpoint cancellation in the squared-scale model:
    step size s², price s, target s/2. The corresponding real-valued
    count-price product is 1/2. Integrality and optimality are
    separate results in the accompanying mathematical argument. -/
theorem critical_midpoint_cost (s : ℝ) (hs : s ≠ 0) :
    (s / 2 / s^2) * s = 1 / 2 := by
  field_simp
  <;> ring

end Costs

end SmootherPlaneRecursiveGeometry

#print axioms SmootherPlaneRecursiveGeometry.shear_add
#print axioms SmootherPlaneRecursiveGeometry.recycled_product
#print axioms SmootherPlaneRecursiveGeometry.square_iterate_pow
#print axioms SmootherPlaneRecursiveGeometry.recycled_step
#print axioms SmootherPlaneRecursiveGeometry.expanded_length_closed
#print axioms SmootherPlaneRecursiveGeometry.critical_midpoint_cost
