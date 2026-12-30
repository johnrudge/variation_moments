module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Analytic.CPolynomial
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Algebra.Module.Multilinear.Basic

/-!
# Complexification of real-analytic germs on `ℝ^p` (step 3 of Lemma lift)

* `cplx`: the complexification of a real continuous multilinear map `(ℝ^p)^k → ℂ`, by basis
  expansion; `cplx_real`: it restricts to the original map; `norm_cplx_le`: `‖cplx q‖ ≤ p^k ‖q‖`.
* **`complexify`**: a real-analytic `f : ℝ^p → ℂ` at `a` is, near `a`, the restriction of a
  complex-analytic function at `a`.
-/

@[expose] public section
noncomputable section

open Set Filter Topology

namespace SemialgMoments.Families.Complexify

variable {p : ℕ}

/-- `ℝ^p → ℂ^p`. -/
def reC : (Fin p → ℝ) →L[ℝ] (Fin p → ℂ) :=
  ContinuousLinearMap.pi fun j => Complex.ofRealCLM.comp (ContinuousLinearMap.proj j)

@[simp] theorem reC_apply (x : Fin p → ℝ) (j : Fin p) : reC x j = (x j : ℂ) := rfl

/-- Complexification of a real multilinear map. -/
def cplx {k : ℕ} (q : ContinuousMultilinearMap ℝ (fun _ : Fin k => Fin p → ℝ) ℂ) :
    ContinuousMultilinearMap ℂ (fun _ : Fin k => Fin p → ℂ) ℂ :=
  ∑ r : Fin k → Fin p, ((ContinuousMultilinearMap.mkPiAlgebra ℂ (Fin k) ℂ).compContinuousLinearMap
    (fun i => ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin p => ℂ) (r i))).smulRight
      (q fun i => Pi.single (r i) 1)

theorem cplx_apply {k : ℕ} (q : ContinuousMultilinearMap ℝ (fun _ : Fin k => Fin p → ℝ) ℂ)
    (z : Fin k → Fin p → ℂ) :
    cplx q z = ∑ r : Fin k → Fin p, (∏ i, z i (r i)) * q (fun i => Pi.single (r i) 1) := by
  simp [cplx, sum_apply, smul_eq_mul]

theorem cplx_real {k : ℕ} (q : ContinuousMultilinearMap ℝ (fun _ : Fin k => Fin p → ℝ) ℂ)
    (h : Fin k → Fin p → ℝ) : cplx q (fun i => reC (h i)) = q h := by
  classical
  rw [cplx_apply]
  have hh : h = fun i => ∑ j, Pi.single j (h i j) := by
    funext i; exact (Finset.univ_sum_single (h i)).symm
  conv_rhs => rw [hh, ContinuousMultilinearMap.map_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  have hs : (fun i => (Pi.single (r i) (h i (r i)) : Fin p → ℝ)) =
      fun i => h i (r i) • (Pi.single (r i) 1 : Fin p → ℝ) := by
    funext i; rw [← Pi.single_smul']; simp
  rw [hs, ContinuousMultilinearMap.map_smul_univ, Complex.real_smul]
  simp

theorem norm_cplx_le {k : ℕ} (q : ContinuousMultilinearMap ℝ (fun _ : Fin k => Fin p → ℝ) ℂ) :
    ‖cplx q‖ ≤ (p : ℝ) ^ k * ‖q‖ := by
  refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun z => ?_
  rw [cplx_apply]
  have he : ∀ r : Fin k → Fin p, ‖q (fun i => (Pi.single (r i) 1 : Fin p → ℝ))‖ ≤ ‖q‖ := by
    intro r
    refine (q.le_opNorm _).trans (le_of_eq ?_)
    rw [Finset.prod_eq_one fun i _ => ?_, mul_one]
    rw [Pi.norm_single]; simp
  calc ‖∑ r : Fin k → Fin p, (∏ i, z i (r i)) * q (fun i => Pi.single (r i) 1)‖
      ≤ ∑ r : Fin k → Fin p, (∏ i, ‖z i‖) * ‖q‖ := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ => ?_)
        rw [norm_mul, norm_prod]
        exact mul_le_mul (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
          (fun i _ => norm_le_pi_norm (z i) (r i))) (he r) (norm_nonneg _)
          (Finset.prod_nonneg fun _ _ => norm_nonneg _)
    _ = (p : ℝ) ^ k * ‖q‖ * ∏ i, ‖z i‖ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          Fintype.card_fin, nsmul_eq_mul]; push_cast; ring

/-- The complexified series. -/
def cplxSeries (P : FormalMultilinearSeries ℝ (Fin p → ℝ) ℂ) :
    FormalMultilinearSeries ℂ (Fin p → ℂ) ℂ := fun k => cplx (P k)

theorem cplxSeries_radius_pos (P : FormalMultilinearSeries ℝ (Fin p → ℝ) ℂ) {r : NNReal}
    (hr : 0 < r) (hrP : (r : ENNReal) < P.radius) : 0 < (cplxSeries P).radius := by
  obtain ⟨C, -, hC⟩ := P.norm_mul_pow_le_of_lt_radius hrP
  set s : NNReal := r / ((p : NNReal) + 1)
  have hs : 0 < s := div_pos hr (by positivity)
  refine lt_of_lt_of_le (by exact_mod_cast hs) ((cplxSeries P).le_radius_of_bound C fun n => ?_)
  have hp1 : (0 : ℝ) < (p : ℝ) + 1 := by positivity
  calc ‖cplxSeries P n‖ * (s : ℝ) ^ n ≤ ((p : ℝ) + 1) ^ n * ‖P n‖ * (s : ℝ) ^ n := by
        refine mul_le_mul_of_nonneg_right ((norm_cplx_le (P n)).trans ?_) (by positivity)
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by linarith) n)
          (norm_nonneg _)
    _ = ‖P n‖ * (r : ℝ) ^ n := by
        simp only [s, NNReal.coe_div, NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_one,
          div_pow]
        field_simp
    _ ≤ C := hC n

/-- **Complexification of real-analytic germs.** -/
theorem complexify {f : (Fin p → ℝ) → ℂ} {a : Fin p → ℝ} (hf : AnalyticAt ℝ f a) :
    ∃ F : (Fin p → ℂ) → ℂ, AnalyticAt ℂ F (reC a) ∧ ∀ᶠ x in 𝓝 a, F (reC x) = f x := by
  obtain ⟨P, R, hP⟩ := hf
  obtain ⟨r, hr0, hrR⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hP.r_pos
  have hrad := cplxSeries_radius_pos P (by exact_mod_cast hr0) (lt_of_lt_of_le hrR hP.r_le)
  set Pc := cplxSeries P
  refine ⟨fun z => Pc.sum (z - reC a), ?_, ?_⟩
  · have := (Pc.hasFPowerSeriesOnBall hrad).comp_sub (reC a)
    rw [zero_add] at this
    exact this.analyticAt
  · have hball : Metric.eball (0 : Fin p → ℝ) R ∈ 𝓝 (0 : Fin p → ℝ) :=
      Metric.eball_mem_nhds 0 hP.r_pos
    have hc : Tendsto (fun x => x - a) (𝓝 a) (𝓝 0) := by
      have hcont : Continuous fun x : Fin p → ℝ => x - a := continuous_id.sub continuous_const
      simpa using hcont.tendsto a
    filter_upwards [hc hball] with x hx
    have hs := (hP.hasSum hx).tsum_eq
    rw [add_sub_cancel] at hs
    simp only [FormalMultilinearSeries.sum, ← map_sub]
    rw [← hs]
    refine tsum_congr fun k => ?_
    exact cplx_real (P k) fun _ => x - a

end SemialgMoments.Families.Complexify
