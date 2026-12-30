module

public import SemialgMoments.New.PowerSeriesEval
public import Mathlib.RingTheory.PowerSeries.Substitution
public import Mathlib.RingTheory.PowerSeries.Order
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Composition of convergent power series

For `g` without constant term, absolutely convergent on the radius `r`, and `p` absolutely
convergent on a radius `ρ ≥ Σ |g_n| r^n`, the substitution `p ∘ g` is absolutely convergent on
the radius `r` (`absConv_subst`) and its sum is the composition of the sums (`eval_subst`).
The proof bounds the coefficients of `g^k` by those of the series `ĝ` with coefficients `|g_n|`.
-/

@[expose] public section
noncomputable section

open PowerSeries SemialgMoments.PSEval
open scoped PowerSeries

namespace SemialgMoments.Shifts

variable {g p : ℂ⟦X⟧} {r ρ : ℝ}

theorem coeff_pow_eq_zero (hg : constantCoeff g = 0) {n k : ℕ} (h : n < k) :
    coeff n (g ^ k) = 0 := by
  apply coeff_of_lt_order
  exact lt_of_lt_of_le (by exact_mod_cast h) (le_order_pow_of_constantCoeff_eq_zero k hg)

theorem coeff_subst_eq (hg : constantCoeff g = 0) (p : ℂ⟦X⟧) (n : ℕ) :
    coeff n (p.subst g) = ∑ k ∈ Finset.range (n + 1), coeff k p * coeff n (g ^ k) := by
  rw [coeff_subst' (HasSubst.of_constantCoeff_zero' hg)]
  rw [finsum_eq_sum_of_support_subset _ (s := Finset.range (n + 1)) ?_]
  · simp only [smul_eq_mul]
  · intro k hk
    rw [Function.mem_support] at hk
    rw [Finset.coe_range, Set.mem_Iio]
    by_contra h
    apply hk
    rw [coeff_pow_eq_zero hg (by omega), smul_zero]

/-- The majorant series. -/
def majS (g : ℂ⟦X⟧) : ℂ⟦X⟧ := PowerSeries.mk fun n => ((‖coeff n g‖ : ℝ) : ℂ)

theorem majS_pow (g : ℂ⟦X⟧) (k : ℕ) : ∀ n, (coeff n (majS g ^ k)).im = 0 ∧
    0 ≤ (coeff n (majS g ^ k)).re ∧ ‖coeff n (g ^ k)‖ ≤ (coeff n (majS g ^ k)).re := by
  induction k with
  | zero =>
    intro n
    simp only [pow_zero, coeff_one]
    split_ifs <;> simp
  | succ k ih =>
    intro n
    rw [pow_succ, pow_succ, coeff_mul, coeff_mul]
    refine ⟨?_, ?_, ?_⟩
    · rw [Complex.im_sum]
      refine Finset.sum_eq_zero fun q _ => ?_
      rw [Complex.mul_im, (ih q.1).1]
      simp [majS]
    · rw [Complex.re_sum]
      refine Finset.sum_nonneg fun q _ => ?_
      rw [Complex.mul_re, (ih q.1).1]
      simp only [majS, coeff_mk, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
      exact mul_nonneg (ih q.1).2.1 (norm_nonneg _)
    · rw [Complex.re_sum]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun q _ => ?_)
      rw [norm_mul, Complex.mul_re, (ih q.1).1]
      simp only [majS, coeff_mk, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
      exact mul_le_mul_of_nonneg_right (ih q.1).2.2 (norm_nonneg _)

theorem absConv_majS (hg : AbsConv g r) : AbsConv (majS g) r := by
  unfold AbsConv at hg ⊢
  refine hg.congr fun n => ?_
  simp [majS]

/-- The sums of the majorants. -/
theorem majS_pow_sum (hr : 0 ≤ r) (hg : AbsConv g r) (k : ℕ) :
    Summable (fun n => (coeff n (majS g ^ k)).re * r ^ n) ∧
      ∑' n, (coeff n (majS g ^ k)).re * r ^ n = (∑' n, ‖coeff n g‖ * r ^ n) ^ k := by
  have hG := absConv_majS hg
  have hGk := hG.pow hr k
  have hsum : Summable (fun n => (coeff n (majS g ^ k)).re * r ^ n) := by
    refine hGk.congr fun n => ?_
    have h1 := (majS_pow g k n).1
    have h2 := (majS_pow g k n).2.1
    have : coeff n (majS g ^ k) = ((coeff n (majS g ^ k)).re : ℂ) := Complex.ext rfl (by simp [h1])
    rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h2, Complex.ofReal_re]
  refine ⟨hsum, ?_⟩
  have hr' : ‖(r : ℂ)‖ ≤ r := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr]
  have e1 := eval_pow hr hG hr' k
  have e2 : eval (majS g ^ k) (r : ℂ) = ((∑' n, (coeff n (majS g ^ k)).re * r ^ n : ℝ) : ℂ) := by
    rw [eval, Complex.ofReal_tsum]
    refine tsum_congr fun n => ?_
    have h1 := (majS_pow g k n).1
    have : coeff n (majS g ^ k) = ((coeff n (majS g ^ k)).re : ℂ) := Complex.ext rfl (by simp [h1])
    rw [this]; push_cast; rfl
  have e3 : eval (majS g) (r : ℂ) = ((∑' n, ‖coeff n g‖ * r ^ n : ℝ) : ℂ) := by
    rw [eval, Complex.ofReal_tsum]
    refine tsum_congr fun n => ?_
    simp [majS]
  rw [e2, e3, ← Complex.ofReal_pow] at e1
  exact_mod_cast e1

/-- **Absolute convergence of the composition.** -/
theorem absConv_subst_aux (hr : 0 ≤ r) (hg0 : constantCoeff g = 0) (hg : AbsConv g r)
    (hp : AbsConv p ρ) (hM : ∑' n, ‖coeff n g‖ * r ^ n ≤ ρ) :
    Summable (fun q : ℕ × ℕ => ‖coeff q.1 p‖ * ((coeff q.2 (majS g ^ q.1)).re * r ^ q.2)) := by
  set M := ∑' n, ‖coeff n g‖ * r ^ n
  have hM0 : 0 ≤ M := tsum_nonneg fun n => mul_nonneg (norm_nonneg _) (pow_nonneg hr _)
  set F : ℕ × ℕ → ℝ := fun q => ‖coeff q.1 p‖ * ((coeff q.2 (majS g ^ q.1)).re * r ^ q.2)
    with hFdef
  have hnn : 0 ≤ F :=
    fun q => mul_nonneg (norm_nonneg _) (mul_nonneg (majS_pow g q.1 q.2).2.1 (pow_nonneg hr _))
  have hrow : ∀ k, Summable fun n => F (k, n) :=
    fun k => (majS_pow_sum hr hg k).1.mul_left ‖coeff k p‖
  have hval : ∀ k, ∑' n, F (k, n) = ‖coeff k p‖ * M ^ k := by
    intro k
    show ∑' n, ‖coeff k p‖ * ((coeff n (majS g ^ k)).re * r ^ n) = _
    rw [tsum_mul_left, (majS_pow_sum hr hg k).2]
  refine (summable_prod_of_nonneg hnn).2 ⟨hrow, ?_⟩
  have hs : Summable fun k => ‖coeff k p‖ * M ^ k :=
    Summable.of_nonneg_of_le (fun k => mul_nonneg (norm_nonneg _) (pow_nonneg hM0 _))
      (fun k => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hM0 hM k) (norm_nonneg _)) hp
  exact hs.congr fun k => (hval k).symm

theorem absConv_subst (hr : 0 ≤ r) (hg0 : constantCoeff g = 0) (hg : AbsConv g r)
    (hp : AbsConv p ρ) (hM : ∑' n, ‖coeff n g‖ * r ^ n ≤ ρ) : AbsConv (p.subst g) r := by
  have hF := absConv_subst_aux hr hg0 hg hp hM
  set F : ℕ × ℕ → ℝ := fun q => ‖coeff q.1 p‖ * ((coeff q.2 (majS g ^ q.1)).re * r ^ q.2)
  have hnn : ∀ q, 0 ≤ F q :=
    fun q => mul_nonneg (norm_nonneg _) (mul_nonneg (majS_pow g q.1 q.2).2.1 (pow_nonneg hr _))
  have hFs := hF.prod_symm
  have hrow : Summable fun n => ∑' k, F (k, n) := hFs.prod
  unfold AbsConv
  refine Summable.of_nonneg_of_le (fun n => mul_nonneg (norm_nonneg _) (pow_nonneg hr _))
    (fun n => ?_) hrow
  rw [coeff_subst_eq hg0]
  calc ‖∑ k ∈ Finset.range (n + 1), coeff k p * coeff n (g ^ k)‖ * r ^ n
      ≤ (∑ k ∈ Finset.range (n + 1), ‖coeff k p‖ * ‖coeff n (g ^ k)‖) * r ^ n := by
        refine mul_le_mul_of_nonneg_right ((norm_sum_le _ _).trans ?_) (pow_nonneg hr _)
        exact le_of_eq (Finset.sum_congr rfl fun k _ => norm_mul _ _)
    _ ≤ ∑ k ∈ Finset.range (n + 1), F (k, n) := by
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun k _ => ?_
        simp only [F]
        rw [mul_assoc]
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (majS_pow g k n).2.2
          (pow_nonneg hr _)) (norm_nonneg _)
    _ ≤ ∑' k, F (k, n) :=
        (hFs.prod_factor n).sum_le_tsum _ (fun k _ => hnn _)

/-- **The sum of the composition is the composition of the sums.** -/
theorem eval_subst (hr : 0 ≤ r) (hg0 : constantCoeff g = 0) (hg : AbsConv g r)
    (hp : AbsConv p ρ) (hM : ∑' n, ‖coeff n g‖ * r ^ n ≤ ρ) {t : ℂ} (ht : ‖t‖ ≤ r) :
    eval (p.subst g) t = eval p (eval g t) := by
  have hF := absConv_subst_aux hr hg0 hg hp hM
  set H : ℕ → ℕ → ℂ := fun k n => coeff k p * coeff n (g ^ k) * t ^ n
  have hH : Summable (Function.uncurry H) := by
    refine Summable.of_norm_bounded hF fun q => ?_
    simp only [Function.uncurry, H, norm_mul, norm_pow]
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left (mul_le_mul (majS_pow g q.1 q.2).2.2
      (pow_le_pow_left₀ (norm_nonneg _) ht _) (pow_nonneg (norm_nonneg _) _)
      (majS_pow g q.1 q.2).2.1) (norm_nonneg _)
  have h₁ : ∀ k, Summable (H k) := fun k => hH.prod_factor k
  have h₂ : ∀ n, Summable fun k => H k n := fun n => hH.prod_symm.prod_factor n
  have hcomm := hH.tsum_comm' h₁ h₂
  have hL : eval (p.subst g) t = ∑' n, ∑' k, H k n := by
    rw [eval]
    refine tsum_congr fun n => ?_
    rw [coeff_subst_eq hg0, Finset.sum_mul]
    rw [tsum_eq_sum (s := Finset.range (n + 1))]
    intro k hk
    simp only [Finset.mem_range, not_lt] at hk
    simp only [H, coeff_pow_eq_zero hg0 (show n < k by omega), mul_zero, zero_mul]
  have hR : ∀ k, ∑' n, H k n = coeff k p * eval g t ^ k := by
    intro k
    simp only [H, mul_assoc]
    rw [tsum_mul_left, ← eval_pow hr hg ht k]
    rfl
  rw [hL, hcomm, eval]
  exact tsum_congr hR

end SemialgMoments.Shifts

end
