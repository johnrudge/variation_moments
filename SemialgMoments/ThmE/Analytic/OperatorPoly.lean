module

public import SemialgMoments.ThmE.Analytic.Operator
public import SemialgMoments.ThmE.Analytic.ModelD
public import SemialgMoments.ThmE.Analytic.SeriesBound

/-!
# Operators with polynomial coefficients

* `exists_poly_rel`: clearing denominators in `exists_operator` gives polynomials `P_k`, not all
  zero, with `∑ P_k ∂^k x = 0` in the Nilsson ring.
* `series_rel`: a relation `∑ P_k f^{(k)} = 0` near some point of the disc of convergence holds
  for the power series: `∑ P_k · dt k f = 0` in `ℂ⟦t⟧`.
-/

@[expose] public section
noncomputable section

open Filter Topology Set Metric Complex
open scoped Classical PowerSeries

namespace SemialgMoments.ThmE.Analytic

open SemialgMoments.Monodromy SemialgMoments.PSEval SemialgMoments.ThmE.Concrete

/-! ### Series -/

theorem gbnd_of_absConv {f : ℂ⟦X⟧} {ρ : ℝ} (hρ : 0 < ρ) (hf : AbsConv f ρ) :
    ∃ C, GBnd C ρ⁻¹ f := by
  refine ⟨∑' n, ‖PowerSeries.coeff n f‖ * ρ ^ n, fun N => ?_⟩
  have h := hf.le_tsum N fun m _ => by positivity
  rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  exact h

theorem GBnd.dt' {C R : ℝ} {f : ℂ⟦X⟧} (hR : 0 ≤ R) (hf : GBnd C R f) (k : ℕ) :
    ∃ C', GBnd C' (2 ^ k * R) (Concrete.dt k f) := by
  induction k with
  | zero => exact ⟨C, by simpa [Concrete.dt] using hf⟩
  | succ k ih =>
    obtain ⟨C', h⟩ := ih
    refine ⟨C' * (2 ^ k * R), ?_⟩
    have e : Concrete.dt (k + 1) f = PowerSeries.derivative (R := ℂ) (Concrete.dt k f) := by
      simp only [Concrete.dt, Function.iterate_succ_apply']
    rw [e, show 2 ^ (k + 1) * R = 2 * (2 ^ k * R) by ring]
    exact h.derivative (by positivity)

/-- **A differential relation near a point of the disc holds for the series.** -/
theorem series_rel {f : ℂ⟦X⟧} {ρ : ℝ} (hρ : 0 < ρ) (hf : AbsConv f ρ) {m : ℕ}
    (P : Fin (m + 1) → Polynomial ℂ) {t₀ : ℂ} (ht₀ : ‖t₀‖ < ρ)
    (hrel : (fun t => ∑ k, (P k).eval t * iteratedDeriv k (eval f) t) =ᶠ[𝓝 t₀] 0) :
    ∑ k, (P k : ℂ⟦X⟧) * dt k f = 0 := by
  set G : ℂ → ℂ := fun t => ∑ k, (P k).eval t * iteratedDeriv k (eval f) t
  have han : AnalyticOnNhd ℂ (eval f) (ball 0 ρ) := analyticOnNhd_eval hf
  have hG : AnalyticOnNhd ℂ G (ball 0 ρ) := fun t ht => by
    have hk : ∀ k : Fin (m + 1), AnalyticAt ℂ (fun t => (P k).eval t * iteratedDeriv k (eval f) t) t :=
      fun k => ((P k).differentiable.analyticAt t).mul (by
        rw [iteratedDeriv_eq_iterate]; exact (han.iterated_deriv k) t ht)
    have := Finset.analyticAt_sum (N := Finset.univ) (fun k _ => hk k)
    convert this using 1
    funext t; simp [G]
  have hG0 := hG.eqOn_zero_of_preconnected_of_eventuallyEq_zero (convex_ball 0 ρ).isPreconnected
    (mem_ball_zero_iff.2 ht₀) hrel
  -- near `0` the derivatives are sums of the derived series
  obtain ⟨C, hC⟩ := gbnd_of_absConv hρ hf
  have hR : 0 ≤ ρ⁻¹ := by positivity
  set r := ρ / 2 ^ (m + 1)
  have hr : 0 < r := by positivity
  have hrk : ∀ k : Fin (m + 1), r * (2 ^ (k : ℕ) * ρ⁻¹) < 1 := by
    intro k
    have hk : (2 : ℝ) ^ (k : ℕ) < 2 ^ (m + 1) := pow_lt_pow_right₀ (by norm_num) (by omega)
    calc r * (2 ^ (k : ℕ) * ρ⁻¹) = 2 ^ (k : ℕ) / 2 ^ (m + 1) := by
          simp only [r]; field_simp
      _ < 1 := (div_lt_one (by positivity)).2 hk
  have hrρ : r ≤ ρ := by
    simp only [r]; rw [div_le_iff₀ (by positivity)]
    nlinarith [one_le_pow₀ (show (1 : ℝ) ≤ 2 by norm_num) (n := m + 1)]
  choose Ck hCk using fun k : Fin (m + 1) => GBnd.dt' hR hC k
  have habs : ∀ k : Fin (m + 1), AbsConv (dt k f) r := fun k =>
    (hCk k).absConv hr.le (hrk k) (by positivity)
  have habs' : ∀ k ∈ (Finset.univ : Finset (Fin (m + 1))), AbsConv ((P k : ℂ⟦X⟧) * dt k f) r :=
    fun k _ => (AbsConv.polynomial hr.le _).mul hr.le (habs k)
  refine eq_zero_of_eval_eq_zero hr (AbsConv.sum hr.le _ _ habs') fun t ht => ?_
  rw [eval_sum hr.le ht.le _ _ habs']
  have : ∀ k : Fin (m + 1), eval ((P k : ℂ⟦X⟧) * dt k f) t =
      (P k).eval t * iteratedDeriv k (eval f) t := by
    intro k
    rw [eval_mul hr.le (AbsConv.polynomial hr.le _) (habs k) ht.le, eval_polynomial hr.le _ ht.le,
      hC.iteratedDeriv_eval k hR t ?_]
    calc ‖t‖ * (2 ^ (k : ℕ) * ρ⁻¹) ≤ r * (2 ^ (k : ℕ) * ρ⁻¹) :=
          mul_le_mul_of_nonneg_right ht.le (by positivity)
      _ < 1 := hrk k
  simp only [this]
  exact hG0 (mem_ball_zero_iff.2 (lt_of_lt_of_le ht hrρ))

/-! ### Clearing denominators -/

section Clear

variable {S : Set ℂ} (hS : S.Finite) {τ : ℝ}

local notation "ι" => algebraMap (NR (τ : ℂ) hS) (FN (t₀ := (τ : ℂ)) hS)

theorem rep_dN (k : ℕ) (x : NR (τ : ℂ) hS) {f : ℂ → ℂ} (h : rep (x : O S τ) =ᶠ[𝓝 (τ : ℂ)] f) :
    rep (dN hS k x : O S τ) =ᶠ[𝓝 (τ : ℂ)] iteratedDeriv k f := by
  induction k with
  | zero => simpa [dN] using h
  | succ k ih =>
    have e : dN hS (k + 1) x = derivN hS (dN hS k x) := by
      simp only [dN, Function.iterate_succ_apply']
    rw [e, iteratedDeriv_succ]
    exact rep_deriv_of_eq ih

/-- **Operators with polynomial coefficients.** -/
theorem exists_poly_rel (ht₀ : (τ : ℂ) ∉ S) {m : ℕ} (v : Fin m → NR (τ : ℂ) hS)
    (hV : ∀ (g : Γ S τ) (x : NR (τ : ℂ) hS), x ∈ cSpan hS v → ∃ y ∈ cSpan hS v, g • ι x = ι y)
    (x : NR (τ : ℂ) hS) (hx : x ∈ cSpan hS v) :
    ∃ P : Fin (m + 1) → Polynomial ℂ, (∃ k, P k ≠ 0) ∧
      ∑ k, polyN hS (P k) * dN hS k x = 0 := by
  obtain ⟨a, ha0, haK, hrel⟩ := exists_operator hS ht₀ v hV
  choose p q hq hpq using fun k => KN_frac hS (τ := τ) (a k) (haK k)
  have hq' : ∀ k, q k ≠ 0 := fun k h => hq k (by rw [h, ← polyFHom_apply, map_zero])
  set P : Fin (m + 1) → Polynomial ℂ := fun k => p k * ∏ l ∈ Finset.univ.erase k, q l
  have hD : polyF hS (τ := τ) (∏ l, q l) ≠ 0 :=
    polyF_ne_zero hS (Finset.prod_ne_zero_iff.2 fun l _ => hq' l)
  have hPk : ∀ k, polyF hS (τ := τ) (P k) = a k * polyF hS (∏ l, q l) := by
    intro k
    rw [hpq k, ← Finset.mul_prod_erase _ _ (Finset.mem_univ k)]
    simp only [P, ← polyFHom_apply, map_mul]
    have hqk : polyFHom hS (τ := τ) (q k) ≠ 0 := hq k
    field_simp
  refine ⟨P, ?_, ?_⟩
  · obtain ⟨k, hk⟩ := Function.ne_iff.1 ha0
    refine ⟨k, fun h0 => hk ?_⟩
    have := hPk k
    rw [h0, ← polyFHom_apply, map_zero] at this
    exact (mul_eq_zero.1 this.symm).resolve_right hD
  · apply ι_injective hS
    rw [map_zero, map_sum]
    have : ∑ k, ι (polyN hS (P k) * dN hS k x) =
        polyF hS (∏ l, q l) * ∑ k, a k * ι (dN hS k x) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_mul, show ι (polyN hS (P k)) = polyF hS (P k) from rfl, hPk]; ring
    rw [this, hrel x hx, mul_zero]

end Clear

end SemialgMoments.ThmE.Analytic
