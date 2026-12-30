module

public import SemialgMoments.New.ArithVarDefs

/-!
# Rational powers are semialgebraic

`rpowQ β x = x^β` for `x > 0` and `0` otherwise, `β ∈ ℚ`, is semialgebraic over the real
algebraic numbers.
-/

@[expose] public section
noncomputable section

namespace SemialgMoments.ArithVar

open OAI.NumberTheory.Transcendence

/-- `x ↦ x^β` on `x > 0`, extended by zero. -/
def rpowQ (β : ℚ) (x : ℝ) : ℝ := if 0 < x then x ^ (β : ℝ) else 0

theorem rpowQ_of_pos (β : ℚ) {x : ℝ} (hx : 0 < x) : rpowQ β x = x ^ (β : ℝ) := by simp [rpowQ, hx]

theorem rpowQ_of_nonpos (β : ℚ) {x : ℝ} (hx : x ≤ 0) : rpowQ β x = 0 := by simp [rpowQ, not_lt.2 hx]

theorem rpowQ_nonneg (β : ℚ) (x : ℝ) : 0 ≤ rpowQ β x := by
  unfold rpowQ
  split_ifs with h
  · exact (Real.rpow_pos_of_pos h _).le
  · exact le_rfl

theorem rpowQ_pow_den (β : ℚ) {x : ℝ} (hx : 0 < x) : rpowQ β x ^ β.den = x ^ β.num := by
  rw [rpowQ_of_pos β hx, ← Real.rpow_natCast, ← Real.rpow_mul hx.le, ← Real.rpow_intCast]
  congr 1
  have h : ((β : ℚ) : ℝ) = (β.num : ℝ) / (β.den : ℝ) := by
    exact_mod_cast (Rat.num_div_den β).symm
  rw [h]
  field_simp

theorem sa_rpowQ (β : ℚ) : Geo.SA ∅ (rpowQ β) := by
  refine Geo.SA.of_unique
    (p := fun x y : ℝ => (0 < x ∧ 0 < y ∧ y ^ β.den = x ^ β.num) ∨ (x ≤ 0 ∧ y = 0)) (by sadef) ?_ ?_
  · intro x
    rcases lt_or_ge 0 x with h | h
    · exact .inl ⟨h, by rw [rpowQ_of_pos β h]; exact Real.rpow_pos_of_pos h _, rpowQ_pow_den β h⟩
    · exact .inr ⟨h, rpowQ_of_nonpos β h⟩
  · rintro x y (⟨hx, hy, e⟩ | ⟨hx, rfl⟩)
    · have h1 : rpowQ β x ^ β.den = y ^ β.den := by rw [rpowQ_pow_den β hx, e]
      have hpos : 0 < rpowQ β x := by rw [rpowQ_of_pos β hx]; exact Real.rpow_pos_of_pos hx _
      exact (pow_left_inj₀ hpos.le hy.le β.den_ne_zero).mp h1
    · exact rpowQ_of_nonpos β hx

end SemialgMoments.ArithVar
