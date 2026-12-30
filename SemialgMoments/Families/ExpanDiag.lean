module

public import SemialgMoments.Families.ExpanTwo
public import SemialgMoments.Families.DiagPres
public import SemialgMoments.Families.MG1Input
public import SemialgMoments.ThmE.Analytic.ModelC

/-!
# Lemma twocoeff(3) for diagonals, and the diagonal inputs of Theorem E

* `iter_eval`, `sumN_dt`: the sum of `∂^e f` is `∂^e` of the sum of `f`.
* `smul_polyN`: monodromy fixes constants; `expNR_polyC`: the expansion of a constant.
* `two3_diag`: **Lemma twocoeff(3)**: if `D = (2πi)^{-n} G` with `G` the generating function of a
  presentation of dimension `n`, every continuation of `∂^e D` has an expansion with coefficients
  in `𝔅 = ⋃ π^{-k} 𝒮_k`.
* `dsym_split`: a diagonal symbol with algebraic data has this form (Lemma diagpres).
-/

@[expose] public section
noncomputable section

open Filter Topology Set Metric Complex
open scoped Classical PowerSeries

namespace SemialgMoments.ThmE.Analytic

open SemialgMoments.Monodromy SemialgMoments.ArithVar SemialgMoments.PSEval
  SemialgMoments.ThmE.Concrete

/-! ### Derivatives of sums of power series -/

theorem iter_eval {f : ℂ⟦X⟧} {ρ : ℝ} (hf : AbsConv f ρ) (e : ℕ) :
    ∀ ρ' : ℝ, 0 ≤ ρ' → ρ' < ρ → AbsConv (dt e f) ρ' ∧
      ∀ y : ℂ, ‖y‖ < ρ' → iteratedDeriv e (eval f) y = eval (dt e f) y := by
  induction e with
  | zero => intro ρ' h0 h1; exact ⟨AbsConv.mono_radius hf h0 h1.le, fun y _ => rfl⟩
  | succ e ih =>
    intro ρ' h0 h1
    set ρ'' := (ρ' + ρ) / 2 with hρ''
    obtain ⟨hA, hE⟩ := ih ρ'' (by rw [hρ'']; linarith) (by rw [hρ'']; linarith)
    have hdt : dt (e + 1) f = PowerSeries.derivative (R := ℂ) (dt e f) := by
      simp only [dt, Function.iterate_succ_apply']
    have hρ''0 : 0 < ρ'' := by rw [hρ'']; linarith
    refine ⟨by rw [hdt]; exact absConv_derivative h0 (by rw [hρ'']; linarith) hA, fun y hy => ?_⟩
    obtain ⟨C, hC⟩ := gbnd_of_absConv hρ''0 hA
    have hball : iteratedDeriv e (eval f) =ᶠ[𝓝 y] eval (dt e f) := by
      filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds
        (show ‖y‖ < ρ'' by rw [hρ'']; linarith)] with z hz
      exact hE z hz
    rw [iteratedDeriv_succ, hball.deriv_eq, hdt]
    refine (hC.hasDerivAt (inv_nonneg.2 hρ''0.le) (lt_of_le_of_lt (norm_nonneg _) hy) ?_ hy).deriv
    rw [← div_eq_mul_inv, div_lt_one hρ''0, hρ'']; linarith

variable {S : Set ℂ} (hS : S.Finite) {τ : ℝ}

local notation "FNτ" => FN (t₀ := (τ : ℂ)) hS
local notation "NRτ" => NR (τ : ℂ) hS
local notation "ιN" => algebraMap (NR (τ : ℂ) hS) (FN (t₀ := (τ : ℂ)) hS)

theorem sumN_dt {f : ℂ⟦X⟧} {ρ ρ' : ℝ} {hρ : ‖(τ : ℂ)‖ < ρ} {hρ' : ‖(τ : ℂ)‖ < ρ'}
    (hf : f ∈ CR (τ : ℂ) hS ρ hρ) (e : ℕ) (h : dt e f ∈ CR (τ : ℂ) hS ρ' hρ') :
    sumN hS hρ' ⟨dt e f, h⟩ = (derivN hS)^[e] (sumN hS hρ ⟨f, hf⟩) := by
  refine sumFun_eq hS hρ' _ ?_
  rw [derivN_iter_coe hS]
  refine (rep_iter_of_eq (sumN_spec hS hρ ⟨f, hf⟩) e).trans ?_
  set ρ₁ := (‖(τ : ℂ)‖ + ρ) / 2 with hρ₁
  obtain ⟨-, hE⟩ := iter_eval hf.1 e ρ₁ (by rw [hρ₁]; have := norm_nonneg (τ : ℂ); linarith) (by rw [hρ₁]; linarith)
  filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds
    (show ‖(τ : ℂ)‖ < ρ₁ by rw [hρ₁]; linarith)] with z hz
  exact hE z hz

/-- Monodromy fixes polynomials. -/
theorem smul_polyN (g : Γ S (τ : ℂ)) (p : Polynomial ℂ) :
    g • ιN (polyN hS p) = ιN (polyN hS p) := by
  have hof : ∀ γ : Loop S (τ : ℂ), FreeGroup.of γ • ιN (polyN hS p) = ιN (polyN hS p) := by
    intro γ
    rw [gen_smul hS]
    congr 1
    exact Subtype.ext (contMap_polyO γ p)
  induction g using FreeGroup.induction_on with
  | one => exact one_smul _ _
  | of γ => exact hof γ
  | inv_of γ _ => rw [inv_smul_eq_iff]; exact (hof γ).symm
  | mul g h hg hh => rw [mul_smul, hh, hg]

theorem rep_polyC (κ : ℂ) :
    rep (polyO (S := S) (t₀ := (τ : ℂ)) (Polynomial.C κ)) =ᶠ[𝓝 (τ : ℂ)] fun _ => κ := by
  filter_upwards [rep_mk (Cont.entire (S := S) (t₀ := (τ : ℂ)) (Polynomial.C κ).differentiable)]
    with z hz
  rw [show polyO (S := S) (t₀ := (τ : ℂ)) (Polynomial.C κ) = mk _ from rfl, hz]; simp

theorem convExp_const (κ : ℂ) : ArithVar.ConvExp (fun _ => κ) 1 0 0 (fun _ _ => κ) :=
  ⟨one_pos, fun _ => analyticAt_const, Eventually.of_forall fun r => by simp⟩

theorem hahnG_const (κ : ℂ) : ArithVar.hahnG (fun _ => κ) = HahnSeries.C κ := by
  rw [ArithVar.hahnG_eq (convExp_const κ), ArithVar.hahnOf]
  simp only [zero_add, Finset.range_one, Finset.sum_singleton, Int.cast_zero, Nat.cast_one,
    div_one, CharP.cast_eq_zero, neg_zero]
  have ht : ArithVar.taylor (fun _ => κ) = PowerSeries.C κ := by
    ext n
    rcases n with _ | n
    · simp [ArithVar.taylor, ArithVar.opsT]
    · simp [ArithVar.taylor, ArithVar.opsT, iteratedDeriv_const]
  have hp : ArithVar.puis one_pos (PowerSeries.C κ) = HahnSeries.C κ := by
    simp only [ArithVar.puis, RingHom.coe_comp, Function.comp_apply, HahnSeries.ofPowerSeries_C,
      HahnSeries.embDomainRingHom_C]
  rw [ht, hp]
  exact one_mul _

variable (hray : RayFree S τ) (hτ : 0 < τ) (h0S : (0 : ℂ) ∈ S)

include hray in
theorem rayData_polyC (κ : ℂ) :
    RayData ((polyN hS (Polynomial.C κ) : NRτ) : O S (τ : ℂ)) 1 (fun _ => κ) :=
  ⟨one_pos, fun _ _ => analyticAt_const, fun t ht0 htτ _ =>
    rayRep_of_analytic hray ht0 htτ (fun _ _ _ => analyticAt_const) (rep_polyC κ),
    ⟨_, _, _, _, convExp_const κ⟩⟩

theorem expNR_polyC (κ : ℂ) :
    expNR hS hray hτ h0S (polyN hS (Polynomial.C κ)) = HahnSeries.C κ := by
  rw [expNR_eq hS hray hτ h0S (rayData_polyC hS hray κ)]
  exact hahnG_const κ

/-! ### Lemma twocoeff(3) -/

theorem pi_inv_mul_mem_BV {n : ℕ} {a : ℂ} (ha : a ∈ saSpan n) :
    ((2 * (Real.pi : ℂ) * I) ^ n)⁻¹ * a ∈ BV := by
  refine ⟨n, ?_⟩
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hI : (2 * I : ℂ) ≠ 0 := mul_ne_zero two_ne_zero I_ne_zero
  have e : ((2 * (Real.pi : ℂ) * I) ^ n)⁻¹ * a * (Real.pi : ℂ) ^ n = ((2 * I) ^ n)⁻¹ * a := by
    rw [show (2 * (Real.pi : ℂ) * I) = (2 * I) * Real.pi by ring, mul_pow]
    field_simp
  rw [e]
  refine qbar_mul_mem_saSpan ?_ ha
  refine mem_algebraicClosure_iff.2 ((IsAlgebraic.pow ?_ n).inv)
  have h2 : IsAlgebraic ℚ (2 : ℂ) := by
    have := isAlgebraic_algebraMap (R := ℚ) (A := ℂ) (2 : ℚ)
    simpa using this
  exact h2.mul DiagPres.isAlg_I

/-- **Lemma twocoeff(3)**, for `D = (2πi)^{-n} G` with `G` the generating function of a
presentation of dimension `n`. -/
theorem two3_diag {n : ℕ} {M : ℕ → ℂ} (hM : HasPres n M) {ρ : ℝ} {hρ : ‖(τ : ℂ)‖ < ρ}
    (hMk : PowerSeries.mk M ∈ CR (τ : ℂ) hS ρ hρ) (e : ℕ) {ρ' : ℝ} {hρ' : ‖(τ : ℂ)‖ < ρ'}
    (hF : dt e (((Polynomial.C ((2 * (Real.pi : ℂ) * I) ^ n)⁻¹ : Polynomial ℂ) : ℂ⟦X⟧) *
      PowerSeries.mk M) ∈ CR (τ : ℂ) hS ρ' hρ')
    (g : Γ S (τ : ℂ)) :
    g • ιN (sumN hS hρ' ⟨_, hF⟩) ∈ (periodRingsE hS hray hτ h0S).VB := by
  set κ : ℂ := ((2 * (Real.pi : ℂ) * I) ^ n)⁻¹ with hκ
  have hC := poly_mem_CR' hS hρ (Polynomial.C κ)
  have hD := mul_mem hC hMk
  set x₀ := sumN hS hρ ⟨_, hMk⟩ with hx₀
  have h1 := sumN_dt hS hD e hF
  have h2 : sumN hS hρ ⟨_, hD⟩ = polyN hS (Polynomial.C κ) * x₀ := by
    rw [show (⟨_, hD⟩ : CR (τ : ℂ) hS ρ hρ) = ⟨_, hC⟩ * ⟨_, hMk⟩ from rfl, map_mul,
      sumN_poly']
  have h3 : (derivN hS)^[e] (polyN hS (Polynomial.C κ) * x₀) =
      polyN hS (Polynomial.C κ) * (derivN hS)^[e] x₀ := dN_const_mul hS e κ x₀
  rw [h1, h2, h3, map_mul, smul_mul', smul_polyN hS]
  show expFN hS hray hτ h0S _ ∈ coefAdd BV
  intro i
  rw [map_mul, expFN_algebraMap, expNR_polyC, HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul,
    smul_eq_mul]
  refine pi_inv_mul_mem_BV ?_
  have hτρ : τ < ρ := by rwa [norm_real, Real.norm_of_nonneg hτ.le] at hρ
  exact two3_core hS hray hτ h0S hM (Gf := eval (PowerSeries.mk M))
    (fun t ht => by simpa only [PowerSeries.coeff_mk] using hasSum_eval hMk.1 ht.le) hτρ x₀
    (sumN_spec hS hρ ⟨_, hMk⟩) e g i

end SemialgMoments.ThmE.Analytic
