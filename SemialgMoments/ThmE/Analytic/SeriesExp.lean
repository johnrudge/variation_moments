module

public import SemialgMoments.ThmE.Analytic.A0
public import SemialgMoments.ThmE.Analytic.ModelField

/-!
# Expansions of convergent power series

For `f ∈ CR` (convergent on the closed disc of radius `ρ > τ`, with Nilsson sum), the element
`sumN f` of the Nilsson field has expansion `f` at `0` along the ray (`lrel_sumN`). So a series
with algebraic coefficients lands in `A₀` (`sumN_mem_A0N`). Polynomials lie in `CR`
(`poly_mem_CR`).
-/

@[expose] public section
noncomputable section

open Filter Topology Set Metric Complex unitInterval LaurentSeries
open scoped Classical PowerSeries
open SemialgMoments.PSEval

namespace SemialgMoments.ThmE.Analytic

open SemialgMoments.Monodromy

variable {S : Set ℂ} (hS : S.Finite) {τ : ℝ} (hray : ∀ s : ℝ, 0 < s → s ≤ τ → (s : ℂ) ∉ S)
  (hτ : 0 < τ) {ρ : ℝ} (hρ : ‖(τ : ℂ)‖ < ρ)

local notation "FNτ" => FN (t₀ := (τ : ℂ)) hS
local notation "NRτ" => NR (τ : ℂ) hS

theorem represents_coe {f : ℂ⟦X⟧} (hf : AbsConv f ρ) :
    Represents (f : ℂ⸨X⸩) ρ (eval f) := fun z _ hz =>
  (hasSumAt_coe f).2 (hasSum_eval hf hz.le)

theorem tau_lt (hτ : 0 < τ) (hρ : ‖(τ : ℂ)‖ < ρ) : τ < ρ := by
  simpa [abs_of_pos hτ] using hρ

include hτ in
/-- **The expansion of the sum of a convergent series is the series.** -/
theorem lrel_sumN (f : CR (τ : ℂ) hS ρ hρ) :
    LRel hS hray (algebraMap NRτ FNτ (sumN hS hρ f)) ((f : ℂ⟦X⟧) : ℂ⸨X⸩) := by
  have hτρ := tau_lt hτ hρ
  have hrep := represents_coe f.2.1
  refine ⟨sumN hS hρ f, 1, one_ne_zero, by rw [map_one, div_one], ρ, by linarith, hrep.canonical,
    τ, hτ, le_rfl, hτρ, ?_⟩
  have han := analyticOnNhd_eval f.2.1
  have hball : ∀ t, ray τ τ t ∈ ball (0 : ℂ) ρ := fun t => by
    rw [mem_ball_zero_iff]
    have e : ray τ τ t = (τ : ℂ) := by simp [ray, seg_apply]
    rw [e]; exact hρ
  have hG := isContinuation_const (γ := ray τ τ) (f := eval (f : ℂ⟦X⟧)) fun t => han _ (hball t)
  have hc := ctr_spec hray hτ le_rfl hτ le_rfl (sumN hS hρ f : O S (τ : ℂ)) (ray τ τ)
    (ray_mem_strip le_rfl) hG (sumN_spec hS hρ f).symm
  rw [← hc]
  simp only [OneMemClass.coe_one]
  rw [← ctrHom_apply hray hτ le_rfl 1, map_one, one_mul]
  apply Germ.coe_eq.2
  have hmem := mem_punctured hτ hτρ
  filter_upwards [isOpen_punctured.mem_nhds hmem] with z hz
  exact (hrep hz.1 hz.2).sumAt

theorem algL_coe {f : ℂ⟦X⟧} (hf : ∀ n, IsAlgebraic ℚ (PowerSeries.coeff n f)) :
    AlgL (f : ℂ⸨X⸩) := fun n => by
  rw [PowerSeries.coeff_coe]
  split_ifs
  · exact IntermediateField.zero_mem _
  · exact mem_algebraicClosure_iff.2 (hf _)

include hτ in
theorem sumN_mem_A0N (f : CR (τ : ℂ) hS ρ hρ)
    (hf : ∀ n, IsAlgebraic ℚ (PowerSeries.coeff n (f : ℂ⟦X⟧))) :
    algebraMap NRτ FNτ (sumN hS hρ f) ∈ A0N hS hray hτ :=
  ⟨_, lrel_sumN hS hray hτ hρ f, algL_coe hf⟩

/-- Polynomials are in `CR`. -/
theorem poly_mem_CR (P : Polynomial ℂ) : (P : ℂ⟦X⟧) ∈ CR (τ : ℂ) hS ρ hρ := by
  have hρ0 : 0 ≤ ρ := le_trans (norm_nonneg _) hρ.le
  refine ⟨AbsConv.polynomial hρ0 P, polyN hS P, ?_⟩
  filter_upwards [rep_mk (Cont.entire (S := S) (t₀ := (τ : ℂ)) P.differentiable),
    eventually_le_rho hρ] with t h1 h2
  change rep (polyO P) t = _
  rw [show polyO (S := S) (t₀ := (τ : ℂ)) P = mk _ from rfl, h1, eval_polynomial hρ0 P h2]

theorem sumN_poly (P : Polynomial ℂ) :
    sumN hS hρ ⟨(P : ℂ⟦X⟧), poly_mem_CR hS hρ P⟩ = polyN hS P :=
  sumFun_eq hS hρ _ (by
    have hρ0 : 0 ≤ ρ := le_trans (norm_nonneg _) hρ.le
    filter_upwards [rep_mk (Cont.entire (S := S) (t₀ := (τ : ℂ)) P.differentiable),
      eventually_le_rho hρ] with t h1 h2
    change rep (polyO P) t = _
    rw [show polyO (S := S) (t₀ := (τ : ℂ)) P = mk _ from rfl, h1, eval_polynomial hρ0 P h2])

end SemialgMoments.ThmE.Analytic
