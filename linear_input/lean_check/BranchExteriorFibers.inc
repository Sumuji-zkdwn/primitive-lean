/-! Real inverse images of the ternary Chebyshev iterate outside the cosine range. -/

noncomputable section

namespace LinearInputBranchExteriorFibers

open Real LinearInputBranchForgetting LinearInputBranchFibers

theorem ternaryIterate_cosh (n : ℕ) (t : ℝ) :
    ternaryIterate n (cosh t) = cosh ((3 : ℝ) ^ n * t) := by
  induction n with
  | zero => simp [ternaryIterate]
  | succ n ih =>
    rw [ternaryIterate, ih, chebyshevThree, ← Real.cosh_three_mul, pow_succ]
    congr 1
    ring

/-- Every preimage of a target above 1 is itself above 1, at every depth. -/
theorem one_lt_ternaryIterate_iff (n : ℕ) (x : ℝ) :
    1 < ternaryIterate n x ↔ 1 < x := by
  refine ⟨?_, ternaryIterate_gt_one n⟩
  induction n with
  | zero => exact id
  | succ n ih =>
    intro h
    apply ih
    contrapose! h
    change 4 * (ternaryIterate n x) ^ 3 - 3 * ternaryIterate n x ≤ 1
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (sq_nonneg (2 * ternaryIterate n x + 1))]

theorem positive_exterior_inverse_iff (n : ℕ) {x y : ℝ} (hy : 1 < y) :
    ternaryIterate n x = y ↔ x = cosh (arcosh y / (3 : ℝ) ^ n) := by
  have hd : 0 < (3 : ℝ) ^ n := by positivity
  constructor
  · intro h
    have hx : 1 < x := (one_lt_ternaryIterate_iff n x).mp (h.symm ▸ hy)
    have he := ternaryIterate_cosh n (arcosh x)
    rw [Real.cosh_arcosh hx.le, h] at he
    have ha := congrArg arcosh he
    rw [Real.arcosh_cosh (mul_nonneg hd.le (Real.arcosh_nonneg hx.le))] at ha
    have ht : arcosh y / (3 : ℝ) ^ n = arcosh x :=
      (div_eq_iff hd.ne').mpr (ha.trans (mul_comm _ _))
    rw [ht, Real.cosh_arcosh hx.le]
  · rintro rfl
    rw [ternaryIterate_cosh, mul_div_cancel₀ _ hd.ne', Real.cosh_arcosh hy.le]

/-- The sign selects the exterior ray and the hyperbolic angle gives its unique root. -/
theorem exterior_inverse_iff (n : ℕ) {x y : ℝ} (hy : 1 < |y|) :
    ternaryIterate n x = y ↔
      x = if 0 < y then cosh (arcosh |y| / (3 : ℝ) ^ n)
          else -cosh (arcosh |y| / (3 : ℝ) ^ n) := by
  by_cases hs : 0 < y
  · rw [abs_of_pos hs] at hy ⊢
    simpa only [ite_eq_left hs] using (positive_exterior_inverse_iff (x := x) n hy)
  · rw [abs_of_nonpos (le_of_not_gt hs)] at hy ⊢
    rw [ite_eq_right hs]
    have h := positive_exterior_inverse_iff (x := -x) n hy
    rw [ternaryIterate_neg] at h
    constructor
    · intro he
      have := h.mp (congrArg Neg.neg he)
      linarith
    · intro he
      have := h.mpr (by linarith)
      linarith

/-- The number of distinct real roots, including depth zero and both critical values. -/
theorem real_inverse_card (n : ℕ) (y : ℝ) :
    {x : ℝ | ternaryIterate n x = y}.ncard =
      if |y| < 1 then 3 ^ n else if |y| = 1 then (3 ^ n + 1) / 2 else 1 := by
  rcases lt_trichotomy |y| 1 with hi | hb | ho
  · rw [ite_eq_left hi]
    exact real_inverse_card_regular n (abs_lt.mp hi).1 (abs_lt.mp hi).2
  · rw [ite_eq_right (not_lt.mpr hb.ge), ite_eq_left hb]
    rcases le_total 0 y with hy | hy
    · rw [abs_of_nonneg hy] at hb
      exact hb ▸ real_inverse_card_one n
    · rw [abs_of_nonpos hy] at hb
      have he : y = -1 := by linarith
      exact he ▸ real_inverse_card_neg_one n
  · rw [ite_eq_right (not_lt.mpr ho.le), ite_eq_right (ne_of_gt ho)]
    have hs : {x : ℝ | ternaryIterate n x = y} =
        {if 0 < y then cosh (arcosh |y| / (3 : ℝ) ^ n)
         else -cosh (arcosh |y| / (3 : ℝ) ^ n)} := by
      ext x
      exact exterior_inverse_iff n ho
    rw [hs, Set.ncard_singleton]

end LinearInputBranchExteriorFibers
