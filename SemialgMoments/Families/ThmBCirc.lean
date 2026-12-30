module

public import SemialgMoments.Families.LemmaCauchy
public import SemialgMoments.New.ArithVarParam
public import SemialgMoments.New.ArithVarVar
public import SemialgMoments.New.MassHypCor
public import SemialgMoments.Families.LiftProof

/-!
# Theorem B, the circuit about `1`

"Every finite sum `Δ = ∑ c_{β,j} t^β (log t)^j` with `c_{β,j} ∈ π 𝒮_{n-1-j}`, `n ≥ 1`, … is the
change along one positive circuit about `1` for a single term on `Q_n` with observable `x₁`."

Following the manuscript: on `[1,2] × Q_{n-1}`, write `c_{β,j}/(2πi)` as an integral over
`n-1-j` coordinates and each `log u` by formula (log) with one more coordinate (`RepJ`: parameter
integrals valid for all `u ∈ [1,2]`, jointly integrable on the strip). Then Lemma cauchy with
`a = 1`, `b = 2` (`lemma_cauchy`) gives one term on `Q_n` with observable `x₁` whose generating
function changes by `Δ` along a positive circuit about `1` (**`thmB_circuit`**).
-/

@[expose] public section
noncomputable section

open Set Filter Topology MeasureTheory Complex Problem26
open OAI.NumberTheory.Transcendence

namespace SemialgMoments.ArithVar

/-- A parameter integral valid on `[1,2]`, jointly integrable and supported on the strip. -/
structure RepJ (q : ℕ) (K : (Fin (q + 1) → ℝ) → ℂ) (P : ℝ → ℂ) : Prop where
  sa : Geo.SA ∅ K
  supp : ∀ y, K y ≠ 0 → 1 ≤ y 0 ∧ y 0 ≤ 2
  int : Integrable K
  ev : ∀ u ∈ Icc (1 : ℝ) 2, Integrable (fib K u) ∧ P u = ∫ x, fib K u x

def InJ (q : ℕ) (P : ℝ → ℂ) : Prop := ∃ K, RepJ q K P

theorem InJ.congr {q : ℕ} {P P' : ℝ → ℂ} (h : InJ q P) (he : ∀ u ∈ Icc (1 : ℝ) 2, P u = P' u) :
    InJ q P' := by
  obtain ⟨K, hK⟩ := h
  exact ⟨K, hK.sa, hK.supp, hK.int, fun u hu => ⟨(hK.ev u hu).1, (he u hu).symm.trans (hK.ev u hu).2⟩⟩

theorem inJ_zero (q : ℕ) : InJ q (fun _ => (0 : ℂ)) :=
  ⟨fun _ => 0, by sadef, fun y h => absurd rfl h, integrable_zero _ _ _,
    fun u _ => ⟨integrable_zero _ _ _, by simp [fib]⟩⟩

theorem InJ.add {q : ℕ} {P₁ P₂ : ℝ → ℂ} (h₁ : InJ q P₁) (h₂ : InJ q P₂) :
    InJ q (fun r => P₁ r + P₂ r) := by
  obtain ⟨K₁, hK₁⟩ := h₁
  obtain ⟨K₂, hK₂⟩ := h₂
  have s1 := hK₁.sa
  have s2 := hK₂.sa
  refine ⟨fun y => K₁ y + K₂ y, by sadef, fun y hy => ?_, hK₁.int.add hK₂.int, fun u hu => ?_⟩
  · by_cases h : K₁ y = 0
    · rw [h, zero_add] at hy; exact hK₂.supp y hy
    · exact hK₁.supp y h
  · obtain ⟨i1, e1⟩ := hK₁.ev u hu
    obtain ⟨i2, e2⟩ := hK₂.ev u hu
    refine ⟨i1.add i2, ?_⟩
    rw [e1, e2, ← integral_add i1 i2]
    rfl

theorem InJ.qbar_smul {q : ℕ} {P : ℝ → ℂ} {c : ℂ} (hc : c ∈ KZ.Qbar) (h : InJ q P) :
    InJ q (fun r => c * P r) := by
  obtain ⟨K, hK⟩ := h
  have s1 := hK.sa
  have s2 : Geo.SA ∅ (fun _ : Fin (q + 1) → ℝ => c) := sa_qbar hc
  refine ⟨fun y => c * K y, by sadef, fun y hy => hK.supp y fun h => hy (by rw [h, mul_zero]),
    hK.int.const_mul c, fun u hu => ⟨(hK.ev u hu).1.const_mul c, ?_⟩⟩
  rw [(hK.ev u hu).2, ← integral_const_mul]
  rfl

theorem rpowQ_le_strip (β : ℚ) {r : ℝ} (hr : r ∈ Icc (1 : ℝ) 2) :
    rpowQ β r ≤ 2 ^ |(β : ℝ)| := by
  rw [rpowQ_of_pos β (by linarith [hr.1])]
  calc r ^ (β : ℝ) ≤ r ^ |(β : ℝ)| := Real.rpow_le_rpow_of_exponent_le hr.1 (le_abs_self _)
    _ ≤ 2 ^ |(β : ℝ)| := Real.rpow_le_rpow (by linarith [hr.1]) hr.2 (abs_nonneg _)

theorem InJ.mul_rpowQ {q : ℕ} {P : ℝ → ℂ} (β : ℚ) (h : InJ q P) :
    InJ q (fun r => ((rpowQ β r : ℝ) : ℂ) * P r) := by
  obtain ⟨K, hK⟩ := h
  have s1 := hK.sa
  have s2 := sa_rpowQ β
  have hsa : Geo.SA ∅ (fun y : Fin (q + 1) → ℝ => ((rpowQ β (y 0) : ℝ) : ℂ) * K y) := by sadef
  refine ⟨_, hsa, fun y hy => hK.supp y fun h => hy (by rw [h, mul_zero]), ?_, fun u hu => ?_⟩
  · refine (hK.int.norm.const_mul (2 ^ |(β : ℝ)|)).mono' (measurable_of_sa hsa).aestronglyMeasurable
      (Eventually.of_forall fun y => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (rpowQ_nonneg _ _)]
    by_cases h : K y = 0
    · simp [h]
    · exact mul_le_mul_of_nonneg_right (rpowQ_le_strip β (hK.supp y h)) (norm_nonneg _)
  · have e : fib (fun y : Fin (q + 1) → ℝ => ((rpowQ β (y 0) : ℝ) : ℂ) * K y) u
        = fun x => ((rpowQ β u : ℝ) : ℂ) * fib K u x := by
      funext x
      simp [fib]
    rw [e]
    refine ⟨(hK.ev u hu).1.const_mul _, ?_⟩
    rw [(hK.ev u hu).2, ← integral_const_mul]

/-- **Adjoining a variable** on the strip. -/
theorem repJ_ext {q : ℕ} {K : (Fin (q + 1) → ℝ) → ℂ} {P : ℝ → ℂ} {g : ℝ → ℝ → ℂ} {G : ℝ → ℂ}
    (hK : RepJ q K P) (hsa : Geo.SA ∅ (parExt K g)) (C : ℝ)
    (hg : ∀ u ∈ Icc (1 : ℝ) 2,
      Integrable (g u) ∧ ∫ v, g u v = G u ∧ ∫ v, ‖g u v‖ ≤ C) :
    RepJ (q + 1) (parExt K g) (fun r => G r * P r) := by
  refine ⟨hsa, fun y hy => ?_, ?_, fun u hu => ?_⟩
  · have h1 : K (fun i => y i.castSucc) ≠ 0 := fun h => hy (by simp [parExt, h])
    have := hK.supp _ h1
    simpa using this
  · set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (q + 2) => ℝ) (Fin.last (q + 1)) with he
    have hmp : MeasurePreserving e := volume_preserving_piFinSuccAbove _ _
    set Ψ : ℝ × (Fin (q + 1) → ℝ) → ℂ := fun z => K z.2 * g (z.2 0) z.1 with hΨ
    have hcomp : parExt K g = Ψ ∘ e := by
      funext y
      simp only [parExt, hΨ, Function.comp_apply, he, par_piLast_apply, Fin.castSucc_zero]
    have hΨm : Measurable Ψ := by
      have : Ψ = parExt K g ∘ e.symm := by rw [hcomp]; funext z; simp
      rw [this]
      exact (measurable_of_sa hsa).comp e.symm.measurable
    rw [hcomp]
    refine (hmp.integrable_comp_emb e.measurableEmbedding).2 ?_
    change Integrable Ψ ((volume : Measure ℝ).prod volume)
    rw [integrable_prod_iff' hΨm.aestronglyMeasurable]
    constructor
    · refine Eventually.of_forall fun z => ?_
      by_cases hz : K z = 0
      · simp only [hΨ, hz, zero_mul]; exact integrable_zero _ _ _
      · exact ((hg (z 0) (hK.supp z hz)).1.const_mul (K z))
    · have hm2 : AEStronglyMeasurable (fun z : Fin (q + 1) → ℝ => ∫ v : ℝ, ‖Ψ (v, z)‖)
          (volume : Measure (Fin (q + 1) → ℝ)) := by
        have h1 : AEStronglyMeasurable (fun w : (Fin (q + 1) → ℝ) × ℝ => ‖Ψ w.swap‖)
            ((volume : Measure (Fin (q + 1) → ℝ)).prod (volume : Measure ℝ)) :=
          (hΨm.norm.comp measurable_swap).aestronglyMeasurable
        exact h1.integral_prod_right'
      refine (hK.int.norm.const_mul C).mono' hm2 (Eventually.of_forall fun z => ?_)
      rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
      simp only [hΨ, norm_mul]
      rw [integral_const_mul]
      by_cases hz : K z = 0
      · simp [hz]
      · rw [mul_comm C]
        exact mul_le_mul_of_nonneg_left (hg (z 0) (hK.supp z hz)).2.2 (norm_nonneg _)
  · obtain ⟨hgi, hgG, -⟩ := hg u hu
    obtain ⟨hKi, hKe⟩ := hK.ev u hu
    have hmp := volume_preserving_piFinSuccAbove (fun _ : Fin (q + 1) => ℝ) (Fin.last q)
    rw [parExt_fib]
    constructor
    · exact (hmp.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).2
        (hgi.mul_prod hKi)
    · simp only [Function.comp_def]
      rw [hmp.integral_comp' (f := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (q + 1) => ℝ)
          (Fin.last q)) (fun z : ℝ × (Fin q → ℝ) => g u z.1 * fib K u z.2),
        show (volume : Measure (ℝ × (Fin q → ℝ))) = (volume : Measure ℝ).prod volume from rfl,
        integral_prod_mul (g u) (fib K u), hgG, hKe]

theorem InJ.succ {q : ℕ} {P : ℝ → ℂ} (h : InJ q P) : InJ (q + 1) P := by
  obtain ⟨K, hK⟩ := h
  have s1 := hK.sa
  have hsa : Geo.SA ∅ (parExt K fun _ v => FiltVar.unitInd v) := by
    unfold parExt FiltVar.unitInd
    sadef
  have hn : ∫ v : ℝ, ‖FiltVar.unitInd v‖ = 1 := by
    have h1 : (fun v : ℝ => ‖FiltVar.unitInd v‖) = (Ioo (0 : ℝ) 1).indicator fun _ => (1 : ℝ) := by
      funext v
      by_cases hv : v ∈ Ioo (0 : ℝ) 1 <;> simp [FiltVar.unitInd_eq, hv]
    rw [h1, integral_indicator measurableSet_Ioo]
    simp
  have := repJ_ext (g := fun _ v => FiltVar.unitInd v) (G := fun _ => 1) hK hsa 1
    (fun u _ => ⟨par_integrable_unitInd, par_integral_unitInd, hn.le⟩)
  exact InJ.congr ⟨_, this⟩ fun u _ => by simp

theorem InJ.mono {q q' : ℕ} {P : ℝ → ℂ} (h : InJ q P) (hq : q ≤ q') : InJ q' P := by
  induction hq with
  | refl => exact h
  | step _ ih => exact ih.succ

theorem par_log_strip {r : ℝ} (h1 : 1 ≤ r) (h2 : r ≤ 2) :
    Integrable (fun v : ℝ => ((parLogK r v : ℝ) : ℂ)) ∧
      ∫ v : ℝ, ((parLogK r v : ℝ) : ℂ) = ((Real.log r : ℝ) : ℂ) ∧
      ∫ v : ℝ, ‖((parLogK r v : ℝ) : ℂ)‖ ≤ 1 := by
  have hpos : ∀ v ∈ Icc (0 : ℝ) 1, 0 < 1 + v * (r - 1) := by
    intro v hv
    nlinarith [hv.1, hv.2]
  have hcont : ContinuousOn (fun v : ℝ => (r - 1) / (1 + v * (r - 1))) (Icc 0 1) := by
    refine ContinuousOn.div continuousOn_const (by fun_prop) fun v hv => (hpos v hv).ne'
  have hint : IntegrableOn (fun v : ℝ => (r - 1) / (1 + v * (r - 1))) (Icc 0 1) :=
    hcont.integrableOn_Icc
  have hval : ∫ v in Ioo (0 : ℝ) 1, (r - 1) / (1 + v * (r - 1)) = Real.log r := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
    have hd : ∀ v ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun v : ℝ => Real.log (1 + v * (r - 1)))
        ((r - 1) / (1 + v * (r - 1))) v := by
      intro v hv
      rw [uIcc_of_le zero_le_one] at hv
      have h2 : HasDerivAt (fun v : ℝ => 1 + v * (r - 1)) (r - 1) v := by
        simpa using ((hasDerivAt_id v).mul_const (r - 1)).const_add 1
      exact h2.log (hpos v hv).ne'
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd]
    · simp
    · rw [intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one]
      exact hint
  have he : parLogK r = (Ioo (0 : ℝ) 1).indicator (fun v => (r - 1) / (1 + v * (r - 1))) := by
    funext v
    by_cases hv : v ∈ Ioo (0 : ℝ) 1
    · rw [indicator_of_mem hv]
      exact ite_eq_left hv
    · rw [indicator_of_notMem hv]
      exact ite_eq_right hv
  have hI : Integrable (parLogK r) := by
    rw [he, integrable_indicator_iff measurableSet_Ioo]
    exact hint.mono_set Ioo_subset_Icc_self
  have hint' : ∫ v : ℝ, parLogK r v = Real.log r := by
    rw [he, integral_indicator measurableSet_Ioo, hval]
  refine ⟨hI.ofReal, ?_, ?_⟩
  · rw [← hint']
    exact integral_ofReal
  · have hn : ∀ v : ℝ, ‖((parLogK r v : ℝ) : ℂ)‖ = parLogK r v := by
      intro v
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg]
      unfold parLogK
      split_ifs with h
      · exact div_nonneg (by linarith) (by nlinarith [h.1, h.2])
      · exact le_rfl
    simp only [hn]
    rw [hint']
    have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < r)
    linarith

theorem InJ.mul_log {q : ℕ} {P : ℝ → ℂ} (h : InJ q P) :
    InJ (q + 1) (fun r => ((Real.log r : ℝ) : ℂ) * P r) := by
  obtain ⟨K, hK⟩ := h
  have s1 := hK.sa
  have hsa : Geo.SA ∅ (parExt K fun r v => ((parLogK r v : ℝ) : ℂ)) := by
    unfold parExt parLogK
    sadef
  exact ⟨_, repJ_ext (g := fun r v => ((parLogK r v : ℝ) : ℂ))
    (G := fun r => ((Real.log r : ℝ) : ℂ)) hK hsa 1 fun u hu => par_log_strip hu.1 hu.2⟩

theorem InJ.mul_log_pow {q : ℕ} {P : ℝ → ℂ} (j : ℕ) (h : InJ q P) :
    InJ (q + j) (fun r => ((Real.log r : ℝ) : ℂ) ^ j * P r) := by
  induction j with
  | zero => simpa using h
  | succ j ih =>
    have := ih.mul_log
    refine InJ.congr this fun r _ => ?_
    ring

theorem inJ_const_of_isSARealIn {n : ℕ} {x : ℝ} (h : IsSARealIn n x) :
    InJ n (fun _ => (x : ℂ)) := by
  obtain ⟨φ, hφ, hi, rfl⟩ := h
  have hsa : Geo.SA ∅ (fun y : Fin (n + 1) → ℝ =>
      if 1 ≤ y 0 ∧ y 0 ≤ 2 then ((φ (fun i => y i.succ) : ℝ) : ℂ) else 0) := by sadef
  refine ⟨_, hsa, fun y hy => ?_, ?_, fun u hu => ?_⟩
  · by_contra h
    exact hy (ite_eq_right h)
  · have e : (fun y : Fin (n + 1) → ℝ =>
          if 1 ≤ y 0 ∧ y 0 ≤ 2 then ((φ (fun i => y i.succ) : ℝ) : ℂ) else 0)
        = (fun z : ℝ × (Fin n → ℝ) =>
            (Icc (1 : ℝ) 2).indicator (fun _ => (1 : ℂ)) z.1 * ((φ z.2 : ℝ) : ℂ)) ∘
          (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0) := by
      funext y
      have ht : Fin.tail y = fun i => y i.succ := rfl
      simp only [Function.comp_apply, MeasurableEquiv.piFinSuccAbove_apply,
        Fin.insertNthEquiv_zero, Fin.consEquiv_symm_apply, ht, Set.indicator, Set.mem_Icc]
      split_ifs <;> simp
    rw [e]
    have hmp := volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
    refine (hmp.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).2 ?_
    refine Integrable.mul_prod ?_ hi.ofReal
    rw [integrable_indicator_iff measurableSet_Icc]
    exact integrableOn_const (by simp)
  · have e : fib (fun y : Fin (n + 1) → ℝ =>
          if 1 ≤ y 0 ∧ y 0 ≤ 2 then ((φ (fun i => y i.succ) : ℝ) : ℂ) else 0) u
        = fun x => ((φ x : ℝ) : ℂ) := by
      funext x
      simp [fib, hu.1, hu.2]
    rw [e]
    exact ⟨hi.ofReal, integral_ofReal.symm⟩

theorem inJ_const_of_mem_saSpan {q : ℕ} {A : ℂ} (hA : A ∈ saSpan q) : InJ q (fun _ => A) := by
  induction hA using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨r, ⟨n, hn, hr⟩, rfl⟩ := hx
    exact (inJ_const_of_isSARealIn hr).mono hn
  | zero => exact inJ_zero q
  | add x y _ _ hx hy => exact hx.add hy
  | smul c x _ hx => exact hx.qbar_smul c.2

theorem inJ_nilsson {q : ℕ} (T : Finset (ℚ × ℕ)) (c : ℚ × ℕ → ℂ)
    (hc : ∀ p ∈ T, p.2 ≤ q ∧ c p ∈ saSpan (q - p.2)) :
    InJ q (fun r : ℝ => ∑ p ∈ T,
      c p * ((r ^ ((p.1 : ℚ) : ℝ) : ℝ) : ℂ) * ((Real.log r : ℝ) : ℂ) ^ p.2) := by
  classical
  induction T using Finset.induction_on with
  | empty => simpa using inJ_zero q
  | insert p T hp ih =>
    have h1 := ih fun p' hp' => hc p' (Finset.mem_insert_of_mem hp')
    obtain ⟨hpq, hcp⟩ := hc p (Finset.mem_insert_self p T)
    have h2 := ((inJ_const_of_mem_saSpan hcp).mul_rpowQ p.1).mul_log_pow p.2
    rw [Nat.sub_add_cancel hpq] at h2
    refine InJ.congr (h2.add h1) fun r hr => ?_
    rw [Finset.sum_insert hp, rpowQ_of_pos p.1 (by linarith [hr.1])]
    ring

/-- **Theorem B, the circuit about `1`.**  A finite sum `Δ = ∑ c_{β,j} t^β (log t)^j` with
`c_{β,j} ∈ π 𝒮_{n-1-j}` (`n = q + 1 ≥ 1`) is the change along one positive circuit about `1`
for a single term on `Q_n` (the density is supported in the slab `0 ≤ x₁ ≤ 1`) with observable
`x₁`. -/
theorem thmB_circuit {q : ℕ} (T : Finset (ℚ × ℕ)) (c : ℚ × ℕ → ℂ)
    (hc : ∀ p ∈ T, FiltVar.piSA (q + 1) p.2 (c p)) :
    ∃ (g : (Fin (q + 1) → ℝ) → ℂ) (hn : Nice (cubeObs (q := q) ((1 : ℚ) : ℝ)⁻¹) g ((1 : ℚ) : ℝ)⁻¹),
      hn.pair.r = 1 ∧ (∀ y, 0 ≤ y 0 ∧ y 0 ≤ 1 → cubeObs (q := q) ((1 : ℚ) : ℝ)⁻¹ y = y 0) ∧
      (∀ y, g y ≠ 0 → 0 ≤ y 0 ∧ y 0 ≤ 1) ∧ HasPres (q + 1) hn.pair.moment ∧
      CircVar hn.pair.moment (nilR T c) 1 := by
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  have h2pi : (2 * Real.pi * I : ℂ) ≠ 0 := by simp [hpi]
  -- `P = Δ/(2πi)`
  set c' : ℚ × ℕ → ℂ := fun p => c p / (2 * Real.pi * I) with hc'
  have hmem : ∀ p ∈ T.filter (fun p => c p ≠ 0), p.2 ≤ q ∧ c' p ∈ saSpan (q - p.2) := by
    intro p hp
    obtain ⟨hpT, hne⟩ := Finset.mem_filter.1 hp
    rcases hc p hpT with h | ⟨hlt, a, ha, hca⟩
    · exact absurd h hne
    · refine ⟨by omega, ?_⟩
      have : c' p = (1 / (2 * I)) * a := by
        show c p / (2 * Real.pi * I) = _
        rw [hca]
        field_simp
      rw [this, show q - p.2 = q + 1 - 1 - p.2 by omega]
      refine qbar_mul_mem_saSpan (div_mem (one_mem _) (mul_mem ?_ FiltVar.I_mem_Qbar)) ha
      exact_mod_cast natCast_mem KZ.Qbar 2
  obtain ⟨K, hK⟩ := inJ_nilsson _ c' hmem
  set Pc : ℂ → ℂ := FiltVar.nilsson (T.filter fun p => c p ≠ 0) c' with hPcdef
  have hPc : ∀ z : ℂ, z ∈ slitPlane → AnalyticAt ℂ Pc z := fun z hz => analyticAt_nilsson _ _ hz
  have hKi : Integrable (fun y : Fin (q + 1) → ℝ =>
      if ((1 : ℚ) : ℝ) ≤ y 0 ∧ y 0 ≤ ((2 : ℚ) : ℝ) then K y else 0) := by
    refine hK.int.congr (Eventually.of_forall fun y => ?_)
    simp only [Rat.cast_one, Rat.cast_ofNat]
    split_ifs with h
    · rfl
    · by_contra hy
      exact h (hK.supp y hy)
  have hP : ∀ᵐ u : ℝ ∂(volume.restrict (Icc ((1 : ℚ) : ℝ) ((2 : ℚ) : ℝ))),
      Pc (u : ℂ) = ∫ x, K (Fin.cons u x) := by
    refine (ae_restrict_iff' measurableSet_Icc).2 (Eventually.of_forall fun u hu => ?_)
    simp only [Rat.cast_one, Rat.cast_ofNat] at hu
    rw [hPcdef, nilsson_ofReal _ _ (by linarith [hu.1])]
    exact (hK.ev u hu).2
  obtain ⟨hn, hr, hsupp, hsum, -⟩ := lemma_cauchy (a := 1) (b := 2) one_pos (by norm_num) hK.sa
    hKi (fun u hu => hPc _ (Or.inl (by simp only [ofReal_re]; simp at hu; linarith [hu.1]))) hP
  refine ⟨_, hn, hr, fun y hy => ?_, hsupp, ⟨hn.pair, fun _ => le_rfl, fun _ => rfl⟩, ?_⟩
  · simp [cubeObs, hy.1, hy.2]
  have key := circVar_cauchy (M := hn.pair.moment) (Pc := Pc) (Tail := fun _ => 0) (a := 1)
    (b := 2) (r := 1 / 2) 1 (by norm_num) (by norm_num) (by norm_num)
    (fun t ht => by
      have := hsum t (by exact_mod_cast ht)
      simpa using this)
    (fun z hz _ => hPc z hz) (fun _ _ => analyticAt_const)
  obtain ⟨r, hr0, hra, G, ρ', F, F', Φ, Φ', h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11,
    h12, h13, h14, h15, h16, h17⟩ := key
  refine ⟨r, hr0, hra, G, ρ', F, F', Φ, Φ', h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11,
    h12, h13, h14, h15, h16, ?_⟩
  filter_upwards [h17, self_mem_nhdsWithin] with t ht htp
  rw [← ht, one_mul, hPcdef, nilsson_ofReal _ _ htp]
  unfold nilR
  rw [Finset.mul_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun p _ => ?_
  by_cases h : c p = 0
  · simp [h]
  · rw [ite_eq_left h, hc']
    field_simp

/-- `c ∈ π 𝒮_{n-1-j}` (with `j < n`) in terms of the level, for `c ≠ 0`. -/
theorem piSA_iff_ell {n j : ℕ} {c : ℂ} (hc : c ≠ 0) :
    FiltVar.piSA n j c ↔ (j : ℕ∞) + 1 + ell (c / Real.pi) ≤ n := by
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  unfold FiltVar.piSA
  constructor
  · rintro (h | ⟨hj, a, ha, rfl⟩)
    · exact absurd h hc
    · rw [mul_div_cancel_left₀ _ hπ]
      have := (ell_le_iff a _).2 ha
      calc (j : ℕ∞) + 1 + ell a ≤ j + 1 + ((n - 1 - j : ℕ) : ℕ∞) := by gcongr
        _ = n := by norm_cast; omega
  · intro h
    right
    have hne : ell (c / Real.pi) ≠ ⊤ := fun h' => by
      rw [h', add_top] at h; exact ENat.natCast_ne_top n (top_le_iff.1 h)
    obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.1 hne
    rw [← hk] at h
    have h' : j + 1 + k ≤ n := by exact_mod_cast h
    refine ⟨by omega, c / Real.pi, ?_, by field_simp⟩
    rw [← ell_le_iff, ← hk]
    exact_mod_cast (by omega : k ≤ n - 1 - j)

/-- **Theorem B, (minjump)**, hypothesis-free: a finite sum with nonzero coefficients belongs to
`𝒱_n` exactly when `n ≥ 1 + j + ℓ(c_{β,j}/π)` for every term. -/
theorem thmB_minjump {n : ℕ} (T : Finset (ℚ × ℕ)) (c : ℚ × ℕ → ℂ) (hc : ∀ p ∈ T, c p ≠ 0) :
    InV n (nilR T c) ↔ ∀ p ∈ T, (p.2 : ℕ∞) + 1 + ell (c p / Real.pi) ≤ n := by
  rw [thmB_finite_iff_of_var (LiftProof.varInclusion_all n) T c]
  exact forall₂_congr fun p hp => piSA_iff_ell (hc p hp)

end SemialgMoments.ArithVar

end
