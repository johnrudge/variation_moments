module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Algebra.BigOperators.Field

/-!
# Tent isotopies: moving finitely many points of the plane

`tentMove c d ρ x = x + Σ_i tent_i(x) d_i`, where `tent_i` is the tent function of radius `ρ`
centred at `c_i` (`1` at `c_i`, `0` outside the disc of radius `ρ`).  If the centres are
`ρ`-separated and `Σ ‖d_i‖ < ρ`, it is injective (a Lipschitz perturbation of the identity with
constant `< 1`) and moves `c_i` to `c_i + d_i`; it is jointly continuous in `(d, x)` and the
identity for `d = 0`.  This is the elementary local triviality of a finite configuration of
points of `ℂ` moving continuously without collisions.
-/

@[expose] public section
noncomputable section

namespace SemialgMoments.ArithVar.Leray

/-- The tent function of radius `ρ` centred at `c`. -/
def tent (c : ℂ) (ρ : ℝ) (x : ℂ) : ℝ := max 0 (1 - ‖x - c‖ / ρ)

theorem tent_center (c : ℂ) (ρ : ℝ) : tent c ρ c = 1 := by simp [tent]

theorem tent_eq_zero {c x : ℂ} {ρ : ℝ} (hρ : 0 < ρ) (h : ρ ≤ ‖x - c‖) : tent c ρ x = 0 := by
  unfold tent
  have : 1 ≤ ‖x - c‖ / ρ := by rw [le_div_iff₀ hρ]; linarith
  simp only [max_eq_left_iff]
  linarith

theorem abs_tent_sub_le (c : ℂ) {ρ : ℝ} (hρ : 0 < ρ) (x y : ℂ) :
    |tent c ρ x - tent c ρ y| ≤ ‖x - y‖ / ρ := by
  unfold tent
  have h1 : |(1 - ‖x - c‖ / ρ) - (1 - ‖y - c‖ / ρ)| ≤ ‖x - y‖ / ρ := by
    rw [show (1 - ‖x - c‖ / ρ) - (1 - ‖y - c‖ / ρ) = (‖y - c‖ - ‖x - c‖) / ρ by ring, abs_div,
      abs_of_pos hρ]
    gcongr
    have := abs_norm_sub_norm_le (y - c) (x - c)
    rw [show y - c - (x - c) = y - x by ring, norm_sub_rev y x] at this
    exact this
  rw [max_comm 0, max_comm 0]
  exact (abs_max_sub_max_le_abs _ _ _).trans h1

theorem continuous_tent (c : ℂ) (ρ : ℝ) : Continuous (tent c ρ) := by
  unfold tent; fun_prop

/-- The tent isotopy. -/
def tentMove {n : ℕ} (c d : Fin n → ℂ) (ρ : ℝ) (x : ℂ) : ℂ :=
  x + ∑ i, (tent (c i) ρ x : ℂ) * d i

theorem tentMove_zero {n : ℕ} (c : Fin n → ℂ) (ρ : ℝ) (x : ℂ) : tentMove c 0 ρ x = x := by
  simp [tentMove]

theorem continuous_tentMove {n : ℕ} (c : Fin n → ℂ) (ρ : ℝ) :
    Continuous (fun q : (Fin n → ℂ) × ℂ => tentMove c q.1 ρ q.2) := by
  unfold tentMove
  refine continuous_snd.add (continuous_finsetSum _ fun i _ => ?_)
  exact (Complex.continuous_ofReal.comp ((continuous_tent _ _).comp continuous_snd)).mul
    ((continuous_apply i).comp continuous_fst)

theorem tentMove_center {n : ℕ} {c : Fin n → ℂ} (d : Fin n → ℂ) {ρ : ℝ} (hρ : 0 < ρ)
    (hsep : ∀ i j, i ≠ j → ρ ≤ ‖c i - c j‖) (i : Fin n) : tentMove c d ρ (c i) = c i + d i := by
  unfold tentMove
  congr 1
  rw [Finset.sum_eq_single i]
  · rw [tent_center]; simp
  · intro j _ hji
    rw [tent_eq_zero hρ (hsep i j (Ne.symm hji))]; simp
  · simp

theorem norm_tentMove_sub_ge {n : ℕ} (c d : Fin n → ℂ) {ρ : ℝ} (hρ : 0 < ρ) (x y : ℂ) :
    ‖x - y‖ * (1 - (∑ i, ‖d i‖) / ρ) ≤ ‖tentMove c d ρ x - tentMove c d ρ y‖ := by
  have e : tentMove c d ρ x - tentMove c d ρ y =
      (x - y) + ∑ i, ((tent (c i) ρ x - tent (c i) ρ y : ℝ) : ℂ) * d i := by
    simp only [tentMove, Complex.ofReal_sub, sub_mul, Finset.sum_sub_distrib]; ring
  have hb : ‖∑ i, ((tent (c i) ρ x - tent (c i) ρ y : ℝ) : ℂ) * d i‖ ≤
      ‖x - y‖ * ((∑ i, ‖d i‖) / ρ) := by
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc |tent (c i) ρ x - tent (c i) ρ y| * ‖d i‖ ≤ ‖x - y‖ / ρ * ‖d i‖ :=
          mul_le_mul_of_nonneg_right (abs_tent_sub_le _ hρ _ _) (norm_nonneg _)
      _ = ‖x - y‖ * (‖d i‖ / ρ) := by ring
  rw [e]
  have := norm_sub_norm_le (x - y) (-(∑ i, ((tent (c i) ρ x - tent (c i) ρ y : ℝ) : ℂ) * d i))
  rw [norm_neg, sub_neg_eq_add] at this
  nlinarith [this, hb]

theorem tentMove_injective {n : ℕ} (c d : Fin n → ℂ) {ρ : ℝ} (hρ : 0 < ρ)
    (hd : ∑ i, ‖d i‖ < ρ) : Function.Injective (tentMove c d ρ) := by
  intro x y h
  have h1 := norm_tentMove_sub_ge c d hρ x y
  rw [h, sub_self, norm_zero] at h1
  have h2 : 0 < 1 - (∑ i, ‖d i‖) / ρ := by
    rw [sub_pos, div_lt_one hρ]; exact hd
  have : ‖x - y‖ ≤ 0 := by
    by_contra hc
    push Not at hc
    linarith [mul_pos hc h2]
  exact sub_eq_zero.1 (norm_le_zero_iff.1 this)

end SemialgMoments.ArithVar.Leray
