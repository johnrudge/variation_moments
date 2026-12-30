module

public import SemialgMoments.New.ArithVarDefs
public import SemialgMoments.New.ArithVarRpow
public import SemialgMoments.New.FilteredPrincipalParts

/-!
# Arithmetic variation: the semialgebraic half of Proposition 3.2

If `P ∈ ℐ_q` (through a presentation with the mass bound) and the truncated Mellin transform of
`P` at exponent `β` has polar part `Σ_{j ≤ J} A_j (-1)^j j! / w^{j+1}` at `0+` (`MellinSide`,
a hypothesis here), then `A_j ∈ 𝒮_{q-j}`, and `A_j = 0` for `j > q`.

The truncated Mellin transform is rewritten by Fubini as `∫_{ℝ^{q+1}} t^w g` with `t`, `g`
semialgebraic, and `filtered_principal_parts` is applied.
-/

@[expose] public section
noncomputable section

namespace SemialgMoments.ArithVar

open Complex Filter Topology Set MeasureTheory Problem26 Polynomial Asymptotics
open OAI.NumberTheory.Transcendence

/-! ## Splitting off the parameter -/

theorem msa_symm_apply {q : ℕ} (z : ℝ × (Fin q → ℝ)) :
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (q + 1) => ℝ) 0).symm z = Fin.cons z.1 z.2 :=
  (MeasurableEquiv.symm_apply_eq _).mpr rfl

theorem msa_measurable_cons {q : ℕ} :
    Measurable (fun z : ℝ × (Fin q → ℝ) => (Fin.cons z.1 z.2 : Fin (q + 1) → ℝ)) := by
  have : (fun z : ℝ × (Fin q → ℝ) => (Fin.cons z.1 z.2 : Fin (q + 1) → ℝ)) =
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (q + 1) => ℝ) 0).symm :=
    funext fun z => (msa_symm_apply z).symm
  rw [this]
  exact MeasurableEquiv.measurable _

theorem msa_integrable_cons {q : ℕ} {E : Type*} [NormedAddCommGroup E]
    {f : (Fin (q + 1) → ℝ) → E} (hf : Integrable f) :
    Integrable (fun z : ℝ × (Fin q → ℝ) => f (Fin.cons z.1 z.2))
      ((volume : Measure ℝ).prod volume) := by
  have hmp := (volume_preserving_piFinSuccAbove (fun _ : Fin (q + 1) => ℝ) 0).symm
  have := (hmp.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).2 hf
  simp only [Function.comp_def, msa_symm_apply] at this
  exact this

theorem msa_integral_cons {q : ℕ} {f : (Fin (q + 1) → ℝ) → ℂ} (hf : Integrable f) :
    ∫ u, f u = ∫ r : ℝ, ∫ x : Fin q → ℝ, f (Fin.cons r x) := by
  have hmp := (volume_preserving_piFinSuccAbove (fun _ : Fin (q + 1) => ℝ) 0).symm
  have h1 := hmp.integral_comp' f
  simp only [msa_symm_apply] at h1
  rw [← h1]
  exact integral_prod _ (msa_integrable_cons hf)

/-! ## The semialgebraic data -/

/-- The strip `0 < u₀ < ε`. -/
def msaS (q : ℕ) (ε : ℝ) : Set (Fin (q + 1) → ℝ) := {u | 0 < u 0 ∧ u 0 < ε}

theorem msa_measurableSet (q : ℕ) (ε : ℝ) : MeasurableSet (msaS q ε) :=
  (measurableSet_lt measurable_const (measurable_pi_apply 0)).inter
    (measurableSet_lt (measurable_pi_apply 0) measurable_const)

/-- The parameter, cut off to the strip. -/
def msaT {q : ℕ} (ε : ℝ) (u : Fin (q + 1) → ℝ) : ℝ := if 0 < u 0 ∧ u 0 < ε then u 0 else 0

/-- The density `r^{-β-1} K(r, x)`, cut off to the strip. -/
def msaG {q : ℕ} (β : ℚ) (ε : ℝ) (K : (Fin (q + 1) → ℝ) → ℂ) (u : Fin (q + 1) → ℝ) : ℂ :=
  if 0 < u 0 ∧ u 0 < ε then ((rpowQ (-β - 1) (u 0) : ℝ) : ℂ) * K u else 0

/-- The integrand of the mass bound. -/
def msaM {q : ℕ} (L : ℕ) (ε : ℝ) (K : (Fin (q + 1) → ℝ) → ℂ) (u : Fin (q + 1) → ℝ) : ℝ :=
  if 0 < u 0 ∧ u 0 < ε then u 0 ^ L * ‖K u‖ else 0

theorem msa_sa_T {q : ℕ} (n : ℕ) :
    Geo.SA ∅ (msaT (q := q) (1 / ((n : ℝ) + 1))) := by
  unfold msaT
  sadef

theorem msa_sa_G {q : ℕ} (β : ℚ) (n : ℕ) {K : (Fin (q + 1) → ℝ) → ℂ} (hK : Geo.SA ∅ K) :
    Geo.SA ∅ (msaG β (1 / ((n : ℝ) + 1)) K) := by
  have h := sa_rpowQ (-β - 1)
  unfold msaG
  sadef

theorem msa_T_bounds {q : ℕ} {ε : ℝ} (hε : 0 < ε) (u : Fin (q + 1) → ℝ) :
    0 ≤ msaT ε u ∧ msaT ε u ≤ ε := by
  unfold msaT
  split_ifs with h
  · exact ⟨h.1.le, h.2.le⟩
  · exact ⟨le_rfl, hε.le⟩

theorem msa_measurable_T {q : ℕ} (ε : ℝ) : Measurable (msaT (q := q) ε) :=
  Measurable.ite (msa_measurableSet q ε) (measurable_pi_apply 0) measurable_const

theorem msa_measurable_rpowQ (β : ℚ) : Measurable (rpowQ β) :=
  Measurable.ite measurableSet_Ioi (measurable_id.pow_const _) measurable_const

theorem msa_measurable_G {q : ℕ} (β : ℚ) (ε : ℝ) {K : (Fin (q + 1) → ℝ) → ℂ}
    (hK : Measurable K) : Measurable (msaG β ε K) :=
  Measurable.ite (msa_measurableSet q ε)
    ((Complex.measurable_ofReal.comp
      ((msa_measurable_rpowQ _).comp (measurable_pi_apply 0))).mul hK) measurable_const

/-- On the strip, `t^w ‖g‖ = r^{w-β-1} ‖K‖`. -/
theorem msa_strip_eq {q : ℕ} (β : ℚ) {ε : ℝ} (K : (Fin (q + 1) → ℝ) → ℂ) (w : ℝ)
    {u : Fin (q + 1) → ℝ} (hu : 0 < u 0 ∧ u 0 < ε) :
    ((msaT ε u ^ w : ℝ) : ℂ) * msaG β ε K u =
      ((u 0 ^ (w - (β : ℝ) - 1) : ℝ) : ℂ) * K u := by
  simp only [msaT, msaG, hu, and_self, ite_true]
  rw [rpowQ_of_pos _ hu.1, ← mul_assoc, ← Complex.ofReal_mul, ← Real.rpow_add hu.1]
  congr 3
  push_cast
  ring

theorem msa_off_strip {q : ℕ} (β : ℚ) {ε : ℝ} (K : (Fin (q + 1) → ℝ) → ℂ)
    {u : Fin (q + 1) → ℝ} (hu : ¬ (0 < u 0 ∧ u 0 < ε)) : msaG β ε K u = 0 := by
  simp only [msaG, hu, ite_false]

theorem msa_norm_le {q : ℕ} (β : ℚ) {ε : ℝ} (hε1 : ε ≤ 1) (K : (Fin (q + 1) → ℝ) → ℂ)
    (L : ℕ) {w : ℝ} (hw : (L : ℝ) ≤ w - (β : ℝ) - 1) (u : Fin (q + 1) → ℝ) :
    ‖((msaT ε u ^ w : ℝ) : ℂ) * msaG β ε K u‖ ≤ msaM L ε K u := by
  by_cases hu : 0 < u 0 ∧ u 0 < ε
  · rw [msa_strip_eq β K w hu]
    simp only [msaM, hu, and_self, ite_true]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg hu.1.le _)]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge hu.1 (hu.2.le.trans hε1) hw
  · rw [msa_off_strip β K hu]
    simp [msaM, hu]

theorem msa_integrable_fw {q : ℕ} (β : ℚ) {ε : ℝ} (hε1 : ε ≤ 1) {K : (Fin (q + 1) → ℝ) → ℂ}
    (hK : Measurable K) {L : ℕ} (hM : Integrable (msaM L ε K)) {w : ℝ}
    (hw : (L : ℝ) ≤ w - (β : ℝ) - 1) :
    Integrable (fun u => ((msaT ε u ^ w : ℝ) : ℂ) * msaG β ε K u) := by
  refine hM.mono' ?_ (Eventually.of_forall (msa_norm_le β hε1 K L hw))
  exact ((Complex.measurable_ofReal.comp ((msa_measurable_T ε).pow_const w)).mul
    (msa_measurable_G β ε hK)).aestronglyMeasurable

theorem msa_integrable_tw {q : ℕ} (β : ℚ) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    {K : (Fin (q + 1) → ℝ) → ℂ}
    (hK : Measurable K) {L : ℕ} (hM : Integrable (msaM L ε K)) {w : ℝ}
    (hw : (L : ℝ) ≤ w - (β : ℝ) - 1) :
    Integrable (fun u => msaT ε u ^ w * ‖msaG β ε K u‖) := by
  refine (msa_integrable_fw β hε1 hK hM hw).norm.congr (Eventually.of_forall fun u => ?_)
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  rw [abs_of_nonneg (Real.rpow_nonneg (msa_T_bounds hε u).1 _)]

/-! ## Fubini: the Mellin transform of `P` is `∫ t^w g` -/

theorem msa_mellin_eq {q : ℕ} (β : ℚ) {ε : ℝ} (hε1 : ε ≤ 1) {K : (Fin (q + 1) → ℝ) → ℂ}
    (hK : Measurable K) {P : ℝ → ℂ}
    (hP : ∀ r, 0 < r → r < ε → P r = ∫ x, fib K r x)
    {L : ℕ} (hM : Integrable (msaM L ε K)) {w : ℝ} (hw : (L : ℝ) ≤ w - (β : ℝ) - 1) :
    ∫ u, ((msaT ε u ^ w : ℝ) : ℂ) * msaG β ε K u = mellinTr P β ε w := by
  rw [msa_integral_cons (msa_integrable_fw β hε1 hK hM hw), mellinTr,
    ← integral_indicator measurableSet_Ioo]
  refine integral_congr_ae (Eventually.of_forall fun r => ?_)
  by_cases hr : r ∈ Ioo (0 : ℝ) ε
  · rw [indicator_of_mem hr]
    have hr' : ∀ x : Fin q → ℝ, 0 < (Fin.cons r x : Fin (q + 1) → ℝ) 0 ∧
        (Fin.cons r x : Fin (q + 1) → ℝ) 0 < ε := fun x => by simpa using hr
    simp only [fun x => msa_strip_eq β K w (hr' x), Fin.cons_zero]
    rw [hP r hr.1 hr.2]
    exact MeasureTheory.integral_const_mul _ _
  · rw [indicator_of_notMem hr]
    have hr' : ∀ x : Fin q → ℝ, ¬ (0 < (Fin.cons r x : Fin (q + 1) → ℝ) 0 ∧
        (Fin.cons r x : Fin (q + 1) → ℝ) 0 < ε) := fun x => by simpa using hr
    simp only [fun x => msa_off_strip β K (hr' x), mul_zero]
    exact integral_zero _ _

theorem msa_P_meas {q : ℕ} {ε : ℝ} {K : (Fin (q + 1) → ℝ) → ℂ}
    (hK : Measurable K) {P : ℝ → ℂ}
    (hP : ∀ r, 0 < r → r < ε → P r = ∫ x, fib K r x) :
    AEStronglyMeasurable P (volume.restrict (Ioo (0 : ℝ) ε)) := by
  have hKm : StronglyMeasurable (fun z : ℝ × (Fin q → ℝ) => K (Fin.cons z.1 z.2)) :=
    (hK.comp msa_measurable_cons).stronglyMeasurable
  have hG : StronglyMeasurable (fun r : ℝ => ∫ x : Fin q → ℝ, K (Fin.cons r x)) :=
    hKm.integral_prod_right'
  refine hG.aestronglyMeasurable.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
  exact (hP r hr.1 hr.2).symm

theorem msa_P_int {q : ℕ} {ε : ℝ} {K : (Fin (q + 1) → ℝ) → ℂ}
    (hK : Measurable K) {P : ℝ → ℂ}
    (hP : ∀ r, 0 < r → r < ε → Integrable (fib K r) ∧ P r = ∫ x, fib K r x)
    {L : ℕ} (hM : Integrable (msaM L ε K)) :
    IntegrableOn (fun r : ℝ => r ^ L * ‖P r‖) (Ioo (0 : ℝ) ε) := by
  have h2 : Integrable (fun r : ℝ => ∫ x : Fin q → ℝ, msaM L ε K (Fin.cons r x)) :=
    (msa_integrable_cons hM).integral_prod_left
  have hPm := msa_P_meas hK (fun r h1 h2 => (hP r h1 h2).2)
  refine Integrable.mono' h2.integrableOn
    ((measurable_id.pow_const L).aestronglyMeasurable.mul hPm.norm) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
  have hr' : ∀ x : Fin q → ℝ, 0 < (Fin.cons r x : Fin (q + 1) → ℝ) 0 ∧
      (Fin.cons r x : Fin (q + 1) → ℝ) 0 < ε := fun x => by simpa using hr
  have e : (fun x : Fin q → ℝ => msaM L ε K (Fin.cons r x)) = fun x => r ^ L * ‖fib K r x‖ := by
    funext x
    have hr0 : 0 < r ∧ r < ε := hr
    simp only [msaM, Fin.cons_zero, fib, hr0, and_self, ite_true]
  rw [e, MeasureTheory.integral_const_mul, norm_mul, norm_norm, Real.norm_eq_abs,
    abs_of_nonneg (pow_nonneg hr.1.le L), (hP r hr.1 hr.2).2]
  exact mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (pow_nonneg hr.1.le L)

/-- Normalised data: a strip width `1/(n+1)` on which `P` is the fibre integral, and the mass
bound on that strip. -/
theorem msa_data {q : ℕ} {K : (Fin (q + 1) → ℝ) → ℂ} {P : ℝ → ℂ}
    (hK : ParamRep q K P) (hM : MassBound K) :
    ∃ (n L : ℕ), (∀ r, 0 < r → r < 1 / ((n : ℝ) + 1) →
        Integrable (fib K r) ∧ P r = ∫ x, fib K r x) ∧
      Integrable (msaM L (1 / ((n : ℝ) + 1)) K) := by
  obtain ⟨L, ε₀, hε₀, hint⟩ := hM
  obtain ⟨δ, hδ, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hK.ev
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (lt_min hε₀ hδ)
  refine ⟨n, L, fun r h1 h2 => hsub ⟨h1, h2.trans (hn.trans_le (min_le_right _ _))⟩, ?_⟩
  have := hint.indicator (msa_measurableSet q (1 / ((n : ℝ) + 1)))
  refine this.congr (Eventually.of_forall fun u => ?_)
  by_cases hu : 0 < u 0 ∧ u 0 < 1 / ((n : ℝ) + 1)
  · have hu' : 0 < u 0 ∧ u 0 < ε₀ := ⟨hu.1, hu.2.trans (hn.trans_le (min_le_left _ _))⟩
    have hmem : u ∈ msaS q (1 / ((n : ℝ) + 1)) := hu
    rw [indicator_of_mem hmem]
    simp only [msaM, hu, hu', and_self, ite_true]
  · have hmem : u ∉ msaS q (1 / ((n : ℝ) + 1)) := hu
    rw [indicator_of_notMem hmem]
    simp only [msaM, hu, ite_false]

/-! ## The comparison of the two expansions -/

theorem msa_poly_ne {D : ℚ[X]} (hD : D.coeff 0 ≠ 0) :
    ∀ᶠ w : ℝ in 𝓝[>] (0:ℝ), (D.map (algebraMap ℚ ℂ)).eval (w : ℂ) ≠ 0 := by
  have hlim : Tendsto (fun w : ℝ => (D.map (algebraMap ℚ ℂ)).eval (w : ℂ)) (𝓝[>] 0)
      (𝓝 ((D.map (algebraMap ℚ ℂ)).eval ((0:ℝ) : ℂ))) :=
    (((D.map (algebraMap ℚ ℂ)).continuous.comp Complex.continuous_ofReal).tendsto 0).mono_left
      nhdsWithin_le_nhds
  refine hlim.eventually_ne ?_
  have : (D.map (algebraMap ℚ ℂ)).eval ((0:ℝ) : ℂ) = ((D.coeff 0 : ℚ) : ℂ) := by
    rw [Complex.ofReal_zero, ← coeff_zero_eq_eval_zero, coeff_map]; rfl
  rw [this]
  exact_mod_cast hD

/-- **Proposition 3.2, semialgebraic half.**  If `P ∈ ℐ_q` through a presentation with the mass
bound, and the truncated Mellin transform of `P` at exponent `β` has polar part
`Σ_{j ≤ J} A_j (-1)^j j! / w^{j+1}` at `0+`, then `A_j ∈ 𝒮_{q-j}`, and `A_j = 0` for `j > q`. -/
theorem coeff_mem_of_mellinSide {q : ℕ} {K : (Fin (q + 1) → ℝ) → ℂ} {P : ℝ → ℂ}
    (hK : ParamRep q K P) (hM : MassBound K) (β : ℚ) (A : ℕ → ℂ) (J : ℕ)
    (hside : MellinSide P β A J) :
    ∀ j : ℕ, j ≤ J → A j ∈ saSpan (q - j) ∧ (q < j → A j = 0) := by
  obtain ⟨n, L, hP, hMi⟩ := msa_data hK hM
  have hε : (0:ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  have hε1 : 1 / ((n : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith [n.cast_nonneg (α := ℝ)]
  have hKm := measurable_of_sa hK.sa
  have hP2 : ∀ r, 0 < r → r < 1 / ((n : ℝ) + 1) → P r = ∫ x, fib K r x :=
    fun r a b => (hP r a b).2
  have hw₀ : (0:ℝ) < |(β : ℝ)| + L + 2 := by positivity
  have hw₀L : ∀ w : ℝ, |(β : ℝ)| + L + 2 ≤ w → (L : ℝ) ≤ w - (β : ℝ) - 1 := by
    intro w hw
    have := le_abs_self (β : ℝ)
    linarith
  obtain ⟨D, F, c, hD, hFa, hDF, hc, hcO⟩ := SemialgMoments.filtered_principal_parts
    (msaT (1 / ((n : ℝ) + 1))) (msaG β (1 / ((n : ℝ) + 1)) K) (1 / ((n : ℝ) + 1))
    (|(β : ℝ)| + L + 2) (msa_sa_T n) (msa_sa_G β n hK.sa) (msa_T_bounds hε) hw₀
    (msa_integrable_tw β hε hε1 hKm hMi (hw₀L _ le_rfl))
  obtain ⟨w₁, D₂, H, hD₂, hHa, hDH, hHO⟩ := hside (1 / ((n : ℝ) + 1)) L hε
    (msa_P_meas hKm hP2) (msa_P_int hKm hP hMi)
  set w₀ : ℝ := |(β : ℝ)| + L + 2 with hw₀_def
  set Dc := D.map (algebraMap ℚ ℂ) with hDc
  set D2c := D₂.map (algebraMap ℚ ℂ) with hD2c
  have hEq : EqOn (fun w : ℝ => D2c.eval (w : ℂ) * F w) (fun w : ℝ => Dc.eval (w : ℂ) * H w)
      (Ioi 0) := by
    refine ((ThmZ.analyticOnNhd_poly D2c _).mul hFa).eqOn_of_preconnected_of_eventuallyEq
      ((ThmZ.analyticOnNhd_poly Dc _).mul hHa) (convex_Ioi 0).isPreconnected
      (show max w₀ w₁ + 1 ∈ Ioi (0:ℝ) from ?_) ?_
    · have := le_max_left w₀ w₁
      simp only [mem_Ioi]
      linarith
    · filter_upwards [Ioi_mem_nhds (show max w₀ w₁ < max w₀ w₁ + 1 by linarith)] with w hw
      have h0 : w₀ ≤ w := (le_max_left _ _).trans (le_of_lt hw)
      have h1 : w₁ ≤ w := (le_max_right _ _).trans (le_of_lt hw)
      change D2c.eval (w : ℂ) * F w = Dc.eval (w : ℂ) * H w
      rw [← hDF w h0, ← hDH w h1, msa_mellin_eq β hε1 hKm hP2 hMi (hw₀L w h0)]
      ring
  set N := q + 1 with hN
  set M := J + 1 with hMdef
  set a : ℕ → ℂ := fun j => A j * ((-1) ^ j * (j.factorial : ℂ)) with ha
  set Q : ℂ[X] := ∑ i ∈ Finset.range N, Polynomial.C (c i) * X ^ (i + M)
    - ∑ j ∈ Finset.range (J + 1), Polynomial.C (a j) * X ^ (M + N - 1 - j) with hQ
  have hQO : (fun w : ℝ => Q.eval (w : ℂ)) =O[𝓝[>] 0] (fun w : ℝ => w ^ (M + N)) := by
    have hpow : ∀ k : ℕ, (fun w : ℝ => (w : ℂ) ^ k) =O[𝓝[>] 0] (fun w : ℝ => w ^ k) :=
      fun k => isBigO_of_le _ fun w => by simp
    have h1 : (fun w : ℝ => (w : ℂ) ^ M * ((w : ℂ) ^ N * (F w / Dc.eval (w : ℂ))
        - ∑ i ∈ Finset.range N, c i * (w : ℂ) ^ i)) =O[𝓝[>] 0] (fun w : ℝ => w ^ (M + N) * 1) :=
      ((hpow M).mul (hcO N)).congr_right fun w => by rw [mul_one]; exact (pow_add w M N).symm
    have h2 := (hpow (M + N)).mul hHO
    refine (h2.sub h1).congr' ?_ (Eventually.of_forall fun w => mul_one _)
    filter_upwards [self_mem_nhdsWithin, msa_poly_ne hD, msa_poly_ne hD₂] with w hw hd hd2
    have hw0 : (w : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hw)
    have hA : F w / Dc.eval (w : ℂ) = H w / D2c.eval (w : ℂ) := by
      rw [div_eq_div_iff hd hd2]
      have := hEq hw
      simp only at this
      linear_combination this
    have hpol : (w : ℂ) ^ (M + N) * polarPart A J w =
        ∑ j ∈ Finset.range (J + 1), a j * (w : ℂ) ^ (M + N - 1 - j) := by
      rw [polarPart, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj' : j < J + 1 := Finset.mem_range.mp hj
      have e : (w : ℂ) ^ (M + N) = (w : ℂ) ^ (M + N - 1 - j) * (w : ℂ) ^ (j + 1) := by
        rw [← pow_add]; congr 1; omega
      rw [e]
      simp only [ha]
      field_simp
    have hs : ∑ i ∈ Finset.range N, c i * (w : ℂ) ^ (i + M) =
        (w : ℂ) ^ M * ∑ i ∈ Finset.range N, c i * (w : ℂ) ^ i := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [pow_add]; ring
    simp only [hQ, eval_sub, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
    rw [← hpol, hs, hA]
    ring
  have hcoef := coeff_eq_zero_of_isBigO hQO
  intro j hj
  have h0 := hcoef (M + N - 1 - j) (by omega)
  have hsecond : (∑ j' ∈ Finset.range (J + 1),
      Polynomial.C (a j') * X ^ (M + N - 1 - j')).coeff (M + N - 1 - j) = a j := by
    rw [finsetSum_coeff, Finset.sum_eq_single j]
    · rw [coeff_C_mul_X_pow]; split_ifs with h
      · rfl
      · exact absurd rfl h
    · intro i hi hne
      have := Finset.mem_range.mp hi
      rw [coeff_C_mul_X_pow]; split_ifs with h
      · omega
      · rfl
    · intro h
      exact absurd (Finset.mem_range.mpr (by omega)) h
  have hfac : (j.factorial : ℂ) ≠ 0 := by exact_mod_cast j.factorial_ne_zero
  have hsgn : ((-1 : ℂ) ^ j) ≠ 0 := pow_ne_zero _ (by norm_num)
  by_cases hjq : j ≤ q
  · have hfirst : (∑ i ∈ Finset.range N, Polynomial.C (c i) * X ^ (i + M)).coeff
        (M + N - 1 - j) = c (q - j) := by
      rw [finsetSum_coeff, Finset.sum_eq_single (q - j)]
      · rw [coeff_C_mul_X_pow]; split_ifs with h
        · rfl
        · omega
      · intro i hi hne
        rw [coeff_C_mul_X_pow]; split_ifs with h
        · omega
        · rfl
      · intro h
        exact absurd (Finset.mem_range.mpr (by omega)) h
    rw [hQ, coeff_sub, hfirst, hsecond, sub_eq_zero] at h0
    have hAj : A j = (algebraMap ℚ ℂ) (((-1) ^ j * (j.factorial : ℚ))⁻¹) * c (q - j) := by
      rw [h0]
      simp only [ha, map_inv₀, map_mul, map_pow, map_neg, map_one, map_natCast]
      field_simp
    refine ⟨?_, fun h => absurd h (not_lt.mpr hjq)⟩
    rw [hAj]
    exact qbar_mul_mem_saSpan (KZ.Qbar.algebraMap_mem _) (hc _)
  · have hfirst : (∑ i ∈ Finset.range N, Polynomial.C (c i) * X ^ (i + M)).coeff
        (M + N - 1 - j) = 0 := by
      rw [finsetSum_coeff]
      refine Finset.sum_eq_zero fun i hi => ?_
      have := Finset.mem_range.mp hi
      rw [coeff_C_mul_X_pow]; split_ifs with h
      · omega
      · rfl
    rw [hQ, coeff_sub, hfirst, hsecond, zero_sub, neg_eq_zero] at h0
    have hAj : A j = 0 := by
      simp only [ha] at h0
      exact (mul_eq_zero.mp h0).resolve_right (mul_ne_zero hsgn hfac)
    exact ⟨hAj ▸ zero_mem _, fun _ => hAj⟩

end SemialgMoments.ArithVar
