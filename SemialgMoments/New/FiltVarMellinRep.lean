module

public import SemialgMoments.New.FiltVarCases
public import SemialgMoments.New.FilteredPrincipalParts
public import SemialgMoments.New.FixedDimSharp

/-!
# Filtered variation, the sharp test: the lower bound from the filtered principal parts lemma

Once the geometric representation is available, `FiltRep.mem_of_tendsto` suffices, including its
vanishing clause when `d > n`.

This file carries that step out.  The Mellin transform of the variation,

`I(w) = ∫₀^ε t^w (γG - G)(t)/(2πi) dt`,  `G = π^k Li_d(t)/t`,

is analytic for `w > 0` (`analyticOnNhd_mellinPoly`) and `w^d I(w) → (-1)^d π^k`
(`mellin_polyVar`).  Hence:

* `dim_lower_bound_of_filtRep`: if `I` has a filtered representation of level `n`
  (`FiltRep n w₀ I`), then `k + d ≤ n`.
* `dim_lower_bound_of_saRep`: in particular, if `I(w) = ∫_{ℝ^n} τ(u)^w g(u) du` for `w ≥ w₀`
  with `τ, g` semialgebraic over `ℝ_alg` (the geometric representation of the variation as an
  `n`-variable integral: `n - 1` simplex variables and the ray parameter), then `k + d ≤ n`, by
  the library's filtered principal parts lemma (`zFilt`).

The hypothesis of `dim_lower_bound_of_saRep` is the *only* missing input for the unconditional
lower bound, and it is specific to one explicit function.  It is **not proved** here for a
general pair: that is the transport of the relative cycles.
-/

@[expose] public section
noncomputable section

namespace SemialgMoments.FiltVar

open MeasureTheory Filter Topology Set Problem26
open OAI.NumberTheory.Transcendence

/-- The Mellin transform of the variation over `(0, ε)`. -/
def mellinPoly (k j : ℕ) (ε : ℝ) (w : ℝ) : ℂ :=
  ∫ t in (0 : ℝ)..ε, (t : ℂ) ^ (w : ℂ) * (polyVar k j t / (2 * Real.pi * Complex.I))

theorem mellinPoly_eq (k j : ℕ) {ε : ℝ} (hε : 0 < ε) (w : ℝ) :
    mellinPoly k j ε w = ((-(Real.pi ^ k) / (j.factorial : ℝ) * mellinJ ε w j : ℝ) : ℂ) := by
  rw [mellinPoly, mellinJ, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_ofReal,
    intervalIntegral.integral_of_le hε.le, intervalIntegral.integral_of_le hε.le]
  refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
  have ht0 : (0 : ℝ) < t := ht.1
  have htc : (t : ℂ) ≠ 0 := by exact_mod_cast ht0.ne'
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  have hfc : (j.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  show (t : ℂ) ^ (w : ℂ) * (polyVar k j t / (2 * Real.pi * Complex.I))
    = ((-(Real.pi ^ k) / (j.factorial : ℝ) * (t ^ (w - 1) * Real.log t ^ j) : ℝ) : ℂ)
  rw [Real.rpow_sub_one ht0.ne', polyVar]
  push_cast
  rw [Complex.ofReal_cpow ht0.le, Complex.ofReal_log ht0.le]
  field_simp

theorem analyticAt_mellinJ {ε : ℝ} (hε : 0 < ε) : ∀ (j : ℕ) {w : ℝ}, 0 < w →
    AnalyticAt ℝ (fun w : ℝ => mellinJ ε w j) w
  | 0, w, hw => by
    have h1 : AnalyticAt ℝ (fun w : ℝ => Real.exp (Real.log ε * w) / w) w :=
      (analyticAt_rexp.comp (analyticAt_const.mul analyticAt_id)).div analyticAt_id hw.ne'
    refine h1.congr ?_
    filter_upwards [Ioi_mem_nhds hw] with v hv
    rw [mellinJ_zero hv, Real.rpow_def_of_pos hε]
  | j + 1, w, hw => by
    have ih := analyticAt_mellinJ hε j hw
    have h1 : AnalyticAt ℝ (fun w : ℝ => Real.exp (Real.log ε * w) * Real.log ε ^ (j + 1) / w
        - ((j : ℝ) + 1) / w * mellinJ ε w j) w :=
      (((analyticAt_rexp.comp (analyticAt_const.mul analyticAt_id)).mul analyticAt_const).div
        analyticAt_id hw.ne').sub ((analyticAt_const.div analyticAt_id hw.ne').mul ih)
    refine h1.congr ?_
    filter_upwards [Ioi_mem_nhds hw] with v hv
    rw [mellinJ_succ hε hv, Real.rpow_def_of_pos hε]

/-- The explicit analytic function agreeing with the Mellin transform for `w > 0`. -/
def mellinPolyA (k j : ℕ) (ε : ℝ) (w : ℝ) : ℂ :=
  ((-(Real.pi ^ k) / (j.factorial : ℝ) * mellinJ ε w j : ℝ) : ℂ)

theorem analyticOnNhd_mellinPolyA (k j : ℕ) {ε : ℝ} (hε : 0 < ε) :
    AnalyticOnNhd ℝ (mellinPolyA k j ε) (Ioi 0) := fun _ hw =>
  (Complex.ofRealCLM.analyticAt _).comp (analyticAt_const.mul (analyticAt_mellinJ hε j hw))

/-- **The lower bound from a filtered representation of the Mellin transform of the variation.**
If `w ↦ ∫₀^ε t^w (γG - G)/(2πi) dt` (`G = π^k Li_{j+1}(t)/t`) has a filtered representation of
level `n`, then `k + (j + 1) ≤ n`. -/
theorem dim_lower_bound_of_filtRep {n k j : ℕ} {ε w₀ : ℝ} (hε : 0 < ε) (hw₀ : 0 < w₀)
    (hrep : FiltRep n w₀ (mellinPoly k j ε)) : k + (j + 1) ≤ n := by
  have hL : Tendsto (fun w : ℝ => (w : ℂ) ^ (j + 1) * mellinPolyA k j ε w) (𝓝[>] 0)
      (𝓝 ((-1) ^ (j + 1) * (Real.pi : ℂ) ^ k)) := by
    refine (mellin_polyVar k j hε).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with w hw
    rw [mellinPolyA, ← mellinPoly_eq k j hε w]
    rfl
  obtain ⟨hmem, hvan⟩ := hrep.mem_of_tendsto hw₀ (analyticOnNhd_mellinPolyA k j hε)
    (fun _ _ => by rw [mellinPolyA, ← mellinPoly_eq k j hε]) (j + 1) hL
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  have hLne : (-1 : ℂ) ^ (j + 1) * (Real.pi : ℂ) ^ k ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ hpi)
  have hdn : j + 1 ≤ n := by
    by_contra hc
    exact hLne (hvan (by omega))
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · omega
  · have h2 : (Real.pi : ℂ) ^ k = (-1) ^ (j + 1) * ((-1) ^ (j + 1) * (Real.pi : ℂ) ^ k) := by
      rw [← mul_assoc, ← mul_pow]
      norm_num
    have hq : ((-1 : ℂ) ^ (j + 1)) ∈ KZ.Qbar := pow_mem (neg_mem (one_mem _)) _
    have hmem' : (Real.pi : ℂ) ^ k ∈ saSpan (n - (j + 1)) := by
      rw [h2]
      exact qbar_mul_mem_saSpan hq hmem
    have := (pi_pow_mem_saSpan_iff hk).1 hmem'
    omega

/-- **The lower bound from the geometric representation**, by the filtered principal parts lemma.
If the Mellin transform of the variation of `G = π^k Li_{j+1}(t)/t` is, for `w ≥ w₀`, an integral
`∫_{ℝ^n} τ(u)^w g(u) du` of semialgebraic data over `ℝ_alg` in `n` variables, then
`k + (j + 1) ≤ n`. -/
theorem dim_lower_bound_of_saRep {n k j : ℕ} {ε w₀ : ℝ} (hε : 0 < ε) (hw₀ : 0 < w₀)
    (τ : (Fin n → ℝ) → ℝ) (g : (Fin n → ℝ) → ℂ) (C : ℝ) (hτ : Geo.SA ∅ τ) (hg : Geo.SA ∅ g)
    (hτC : ∀ u, 0 ≤ τ u ∧ τ u ≤ C) (hint : Integrable (fun u => τ u ^ w₀ * ‖g u‖))
    (hrep : ∀ w : ℝ, w₀ ≤ w → mellinPoly k j ε w = ∫ u, ((τ u ^ w : ℝ) : ℂ) * g u) :
    k + (j + 1) ≤ n :=
  dim_lower_bound_of_filtRep hε hw₀
    ((zFilt n τ g C w₀ hτ hg hτC hw₀ hint).congr fun w hw => (hrep w hw).symm)

/-! ## Non-vacuity of the geometric hypothesis, `d = 1`

For `d = 1` (`j = 0`) the variation is `-2πi π^k/t`, and the representation asked for by
`dim_lower_bound_of_saRep` exists in exactly `n = k + 1` variables: the ray parameter `t` and `k`
Cauchy variables.  So that hypothesis is satisfiable in the minimal dimension, and
`dim_lower_bound_of_saRep` shows it is not satisfiable below it. -/

/-- The gauge `t` on `(0, 1/2)`. -/
def rayT (a : ℝ) : ℝ := if 0 < a ∧ a < 1 / 2 then a else 0

/-- The density `-1/t` on `(0, 1/2)`. -/
def rayH (a : ℝ) : ℂ := if 0 < a ∧ a < 1 / 2 then -((a⁻¹ : ℝ) : ℂ) else 0

theorem integral_ray {w : ℝ} (hw : 0 < w) :
    ∫ a : ℝ, ((rayT a ^ w : ℝ) : ℂ) * rayH a = ((-((1 / 2 : ℝ) ^ w / w) : ℝ) : ℂ) := by
  have h : (fun a : ℝ => ((rayT a ^ w : ℝ) : ℂ) * rayH a)
      = fun a : ℝ => (((Ioo (0 : ℝ) (1 / 2)).indicator (fun a : ℝ => -(a ^ (w - 1))) a : ℝ) : ℂ) := by
    funext a
    by_cases ha : 0 < a ∧ a < 1 / 2
    · have ha' : a ∈ Ioo (0 : ℝ) (1 / 2) := ha
      rw [Set.indicator_of_mem ha', rayT, rayH, ite_eq_left_of_eq_true _ _ (eq_true ha),
        ite_eq_left_of_eq_true _ _ (eq_true ha), Real.rpow_sub_one ha.1.ne']
      push_cast
      ring
    · have ha' : a ∉ Ioo (0 : ℝ) (1 / 2) := ha
      rw [Set.indicator_of_notMem ha', rayH, ite_eq_right_of_eq_false _ _ (eq_false ha)]
      simp
  rw [h]
  refine (integral_ofReal (𝕜 := ℂ)
    (f := fun a : ℝ => (Ioo (0 : ℝ) (1 / 2)).indicator (fun a : ℝ => -(a ^ (w - 1))) a)).trans ?_
  congr 1
  rw [integral_indicator measurableSet_Ioo, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2), intervalIntegral.integral_neg,
    integral_rpow (Or.inl (by linarith)), sub_add_cancel, Real.zero_rpow hw.ne', sub_zero]
  rfl

theorem integrable_ray_norm : Integrable (fun a : ℝ => rayT a ^ (1 : ℝ) * ‖rayH a‖) := by
  have h : (fun a : ℝ => rayT a ^ (1 : ℝ) * ‖rayH a‖)
      = (Ioo (0 : ℝ) (1 / 2)).indicator (fun _ => (1 : ℝ)) := by
    funext a
    by_cases ha : 0 < a ∧ a < 1 / 2
    · have ha' : a ∈ Ioo (0 : ℝ) (1 / 2) := ha
      rw [Set.indicator_of_mem ha', rayT, rayH, ite_eq_left_of_eq_true _ _ (eq_true ha),
        ite_eq_left_of_eq_true _ _ (eq_true ha), Real.rpow_one, norm_neg, Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.2 ha.1.le), mul_inv_cancel₀ ha.1.ne']
    · have ha' : a ∉ Ioo (0 : ℝ) (1 / 2) := ha
      rw [Set.indicator_of_notMem ha', rayH, ite_eq_right_of_eq_false _ _ (eq_false ha)]
      simp
  rw [h]
  exact (integrable_indicator_iff measurableSet_Ioo).2 (integrableOn_const (by simp))

/-- **The geometric hypothesis is satisfiable in the minimal dimension** (`d = 1`, `n = k + 1`):
the Mellin transform of the variation of `π^k Li_1(t)/t` is an integral of semialgebraic data in
`k + 1` variables. -/
theorem saRep_nonvacuous (k : ℕ) :
    ∃ (τ : (Fin (k + 1) → ℝ) → ℝ) (g : (Fin (k + 1) → ℝ) → ℂ) (C : ℝ),
      Geo.SA ∅ τ ∧ Geo.SA ∅ g ∧ (∀ u, 0 ≤ τ u ∧ τ u ≤ C) ∧
      Integrable (fun u => τ u ^ (1 : ℝ) * ‖g u‖) ∧
      ∀ w : ℝ, 1 ≤ w → mellinPoly k 0 (1 / 2) w = ∫ u, ((τ u ^ w : ℝ) : ℂ) * g u := by
  refine ⟨fun y => rayT (y 0), fun y => rayH (y 0) * ∏ i : Fin k, lor (y i.succ), 1 / 2,
    ?_, ?_, fun y => ?_, ?_, fun w hw => ?_⟩
  · unfold rayT
    sadef
  · unfold rayH lor
    sadef
  · show 0 ≤ rayT (y 0) ∧ rayT (y 0) ≤ 1 / 2
    unfold rayT
    split_ifs with h
    · exact ⟨h.1.le, h.2.le⟩
    · norm_num
  · have h : (fun y : Fin (k + 1) → ℝ => rayT (y 0) ^ (1 : ℝ)
          * ‖rayH (y 0) * ∏ i : Fin k, lor (y i.succ)‖)
        = fun y => ∏ i : Fin (k + 1), (Fin.cases (motive := fun _ => ℝ → ℝ)
            (fun a => rayT a ^ (1 : ℝ) * ‖rayH a‖) (fun _ a => ‖lor a‖) i) (y i) := by
      funext y
      rw [Fin.prod_univ_succ, norm_mul, norm_prod]
      simp only [Fin.cases_zero, Fin.cases_succ]
      ring
    rw [h]
    refine Integrable.fintype_prod (f := fun i : Fin (k + 1) => (Fin.cases (motive := fun _ => ℝ → ℝ)
      (fun a => rayT a ^ (1 : ℝ) * ‖rayH a‖) (fun _ a => ‖lor a‖) i)) fun i => ?_
    refine Fin.cases ?_ (fun i => ?_) i
    · simpa using integrable_ray_norm
    · simpa using integrable_lor.norm
  · have hw0 : 0 < w := by linarith
    have h : (fun y : Fin (k + 1) → ℝ => ((rayT (y 0) ^ w : ℝ) : ℂ)
          * (rayH (y 0) * ∏ i : Fin k, lor (y i.succ)))
        = fun y => ∏ i : Fin (k + 1), (Fin.cases (motive := fun _ => ℝ → ℂ)
            (fun a => ((rayT a ^ w : ℝ) : ℂ) * rayH a) (fun _ a => lor a) i) (y i) := by
      funext y
      rw [Fin.prod_univ_succ]
      simp only [Fin.cases_zero, Fin.cases_succ]
      ring
    rw [h, integral_fintype_prod_volume_eq_prod (𝕜 := ℂ) (E := fun _ : Fin (k + 1) => ℝ)
      (fun i : Fin (k + 1) => (Fin.cases (motive := fun _ => ℝ → ℂ)
        (fun a => ((rayT a ^ w : ℝ) : ℂ) * rayH a) (fun _ a => lor a) i)),
      Fin.prod_univ_succ]
    simp only [Fin.cases_zero, Fin.cases_succ, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, integral_lor, integral_ray hw0]
    rw [mellinPoly_eq k 0 (by norm_num : (0 : ℝ) < 1 / 2) w, mellinJ_zero hw0]
    push_cast
    simp only [Nat.factorial_zero, Nat.cast_one, div_one]
    ring

end SemialgMoments.FiltVar
