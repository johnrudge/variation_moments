module

public import SemialgMoments.ThmE.Analytic.NilsDeriv
public import SemialgMoments.Monodromy.AlgSeries

/-!
# Convergent power series in the Nilsson ring

Fix `ρ > ‖t₀‖`. `CR hS t₀ ρ` is the subring of power series which converge absolutely on the
closed disc of radius `ρ` and whose sum has its germ at `t₀` in the Nilsson ring. `sumN` sends such
a series to that germ. It is an injective ring homomorphism (`sumN_injective`), since a power series
whose sum vanishes near `t₀` vanishes on the disc, hence is zero.
-/

@[expose] public section
noncomputable section

open Filter Topology Set Metric Complex unitInterval
open scoped Classical PowerSeries

namespace SemialgMoments.ThmE.Analytic

open SemialgMoments.Monodromy SemialgMoments.PSEval

variable {S : Set ℂ} {t₀ : ℂ} (hS : S.Finite) {ρ : ℝ}

theorem eval_neg (f : ℂ⟦X⟧) (t : ℂ) : eval (-f) t = -eval f t := by
  simp [eval, tsum_neg]

theorem eventually_le_rho (hρ : ‖t₀‖ < ρ) : ∀ᶠ t in 𝓝 t₀, ‖t‖ ≤ ρ := by
  filter_upwards [(continuous_norm.continuousAt (x := t₀)).eventually (gt_mem_nhds hρ)] with t ht
  exact ht.le

variable (t₀) (ρ) in
/-- Convergent power series whose sum near `t₀` is in the Nilsson ring. -/
def CR (hρ : ‖t₀‖ < ρ) : Subring ℂ⟦X⟧ where
  carrier := {f | AbsConv f ρ ∧ ∃ φ : NR t₀ hS, rep (φ : O S t₀) =ᶠ[𝓝 t₀] eval f}
  zero_mem' := ⟨AbsConv.zero ρ, 0, by
    have : rep (0 : O S t₀) =ᶠ[𝓝 t₀] 0 := Germ.coe_eq.1 (rep_coe 0)
    filter_upwards [this] with t ht
    simp only [ZeroMemClass.coe_zero] at ht ⊢
    rw [ht, eval_zero]; rfl⟩
  one_mem' := ⟨AbsConv.one (le_trans (norm_nonneg _) hρ.le), 1, by
    have : rep (1 : O S t₀) =ᶠ[𝓝 t₀] 1 := Germ.coe_eq.1 (rep_coe 1)
    filter_upwards [this, eventually_le_rho hρ] with t ht ht'
    simp only [OneMemClass.coe_one] at ht ⊢
    rw [ht, eval_one ht']; rfl⟩
  add_mem' := by
    rintro f g ⟨hf, φ, hφ⟩ ⟨hg, ψ, hψ⟩
    have hρ0 : 0 ≤ ρ := le_trans (norm_nonneg _) hρ.le
    refine ⟨hf.add hρ0 hg, φ + ψ, ?_⟩
    filter_upwards [rep_add (φ : O S t₀) ψ, hφ, hψ, eventually_le_rho hρ] with t h1 h2 h3 h4
    simp only [AddMemClass.coe_add] at h1 ⊢
    rw [h1, Pi.add_apply, h2, h3, eval_add hρ0 hf hg h4]
  mul_mem' := by
    rintro f g ⟨hf, φ, hφ⟩ ⟨hg, ψ, hψ⟩
    have hρ0 : 0 ≤ ρ := le_trans (norm_nonneg _) hρ.le
    refine ⟨hf.mul hρ0 hg, φ * ψ, ?_⟩
    filter_upwards [rep_mul (φ : O S t₀) ψ, hφ, hψ, eventually_le_rho hρ] with t h1 h2 h3 h4
    simp only [MulMemClass.coe_mul] at h1 ⊢
    rw [h1, Pi.mul_apply, h2, h3, eval_mul hρ0 hf hg h4]
  neg_mem' := by
    rintro f ⟨hf, φ, hφ⟩
    refine ⟨?_, -φ, ?_⟩
    · have := hf.mul (le_trans (norm_nonneg _) hρ.le)
        (AbsConv.polynomial (le_trans (norm_nonneg _) hρ.le) (Polynomial.C (-1)))
      simpa using this
    · filter_upwards [rep_neg (φ : O S t₀), hφ] with t h1 h2
      simp only [NegMemClass.coe_neg] at h1 ⊢
      rw [h1, Pi.neg_apply, h2, eval_neg]

variable (hρ : ‖t₀‖ < ρ)

/-- The germ of the sum. -/
def sumFun (f : CR t₀ hS ρ hρ) : NR t₀ hS := Classical.choose f.2.2

theorem sumFun_spec (f : CR t₀ hS ρ hρ) :
    rep ((sumFun hS hρ f : NR t₀ hS) : O S t₀) =ᶠ[𝓝 t₀] eval f :=
  Classical.choose_spec f.2.2

/-- Elements of the Nilsson ring are determined by a representative. -/
theorem NR_ext {φ ψ : NR t₀ hS} (h : rep (φ : O S t₀) =ᶠ[𝓝 t₀] rep (ψ : O S t₀)) : φ = ψ := by
  apply Subtype.ext
  rw [eq_mk (φ : O S t₀), eq_mk (ψ : O S t₀)]
  exact mk_eq_mk _ _ h

theorem sumFun_eq (f : CR t₀ hS ρ hρ) {φ : NR t₀ hS}
    (h : rep (φ : O S t₀) =ᶠ[𝓝 t₀] eval f) : sumFun hS hρ f = φ :=
  NR_ext hS ((sumFun_spec hS hρ f).trans h.symm)

/-- The germ of the sum, as a ring homomorphism. -/
def sumN : CR t₀ hS ρ hρ →+* NR t₀ hS where
  toFun := sumFun hS hρ
  map_one' := by
    apply sumFun_eq
    have : rep (1 : O S t₀) =ᶠ[𝓝 t₀] 1 := Germ.coe_eq.1 (rep_coe 1)
    filter_upwards [this, eventually_le_rho hρ] with t ht ht'
    simp only [OneMemClass.coe_one] at ht ⊢
    rw [ht, eval_one ht']; rfl
  map_mul' f g := by
    apply sumFun_eq
    have hρ0 : 0 ≤ ρ := le_trans (norm_nonneg _) hρ.le
    filter_upwards [rep_mul ((sumFun hS hρ f : NR t₀ hS) : O S t₀) (sumFun hS hρ g),
      sumFun_spec hS hρ f, sumFun_spec hS hρ g, eventually_le_rho hρ] with t h1 h2 h3 h4
    simp only [MulMemClass.coe_mul] at h1 ⊢
    rw [h1, Pi.mul_apply, h2, h3, eval_mul hρ0 f.2.1 g.2.1 h4]
  map_zero' := by
    apply sumFun_eq
    have : rep (0 : O S t₀) =ᶠ[𝓝 t₀] 0 := Germ.coe_eq.1 (rep_coe 0)
    filter_upwards [this] with t ht
    simp only [ZeroMemClass.coe_zero] at ht ⊢
    rw [ht, eval_zero]; rfl
  map_add' f g := by
    apply sumFun_eq
    have hρ0 : 0 ≤ ρ := le_trans (norm_nonneg _) hρ.le
    filter_upwards [rep_add ((sumFun hS hρ f : NR t₀ hS) : O S t₀) (sumFun hS hρ g),
      sumFun_spec hS hρ f, sumFun_spec hS hρ g, eventually_le_rho hρ] with t h1 h2 h3 h4
    simp only [AddMemClass.coe_add] at h1 ⊢
    rw [h1, Pi.add_apply, h2, h3, eval_add hρ0 f.2.1 g.2.1 h4]

theorem sumN_spec (f : CR t₀ hS ρ hρ) : rep ((sumN hS hρ f : NR t₀ hS) : O S t₀) =ᶠ[𝓝 t₀] eval f :=
  sumFun_spec hS hρ f

/-- **`sumN` is injective**: the identity theorem on the disc. -/
theorem sumN_injective : Function.Injective (sumN hS hρ) := by
  rw [injective_iff_map_eq_zero]
  intro f hf
  have hρ0 : 0 < ρ := lt_of_le_of_lt (norm_nonneg _) hρ
  have h0 : eval (f : ℂ⟦X⟧) =ᶠ[𝓝 t₀] 0 := by
    have := sumN_spec hS hρ f
    rw [hf] at this
    have h2 : rep ((0 : NR t₀ hS) : O S t₀) =ᶠ[𝓝 t₀] 0 := Germ.coe_eq.1 (rep_coe 0)
    exact this.symm.trans h2
  have han : AnalyticOnNhd ℂ (eval (f : ℂ⟦X⟧)) (ball 0 ρ) := analyticOnNhd_eval f.2.1
  have hz := han.eqOn_zero_of_preconnected_of_eventuallyEq_zero (convex_ball 0 ρ).isPreconnected
    (mem_ball_zero_iff.2 hρ) h0
  apply Subtype.ext
  exact eq_zero_of_eval_eq_zero hρ0 f.2.1 fun t ht => hz (mem_ball_zero_iff.2 ht)

end SemialgMoments.ThmE.Analytic
