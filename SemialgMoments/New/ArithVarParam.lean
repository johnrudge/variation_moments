module

public import SemialgMoments.New.ArithVarDefs
public import SemialgMoments.New.ArithVarRpow
public import SemialgMoments.New.FiltVarUpper
public import SemialgMoments.New.SASpan

/-!
# Arithmetic variation: closure properties of the parameter-integral classes `ℐ_q`

`paper/arithmetic_variation.tex`, §1.1, §2.2 and the remark after Prop. 3.2.  All statements are
for `InIM` (parameter integrals whose presentation satisfies the weighted mass bound); `InIM.inI`
forgets the mass bound.

* `InIM.congr`, `InIM.add`, `InIM.succ`, `InIM.mono`, `InIM.qbar_smul`: `ℐ_q` is an increasing
  `ℚ̄`-vector space of germs.
* `InIM.mul_rpowQ`: stability under multiplication by `r^β`, `β ∈ ℚ`.
* `InIM.mul_log`, `InIM.mul_log_pow`: formula (log), one new integration variable per logarithm.
* `inIM_const_of_mem_saSpan`: constants of `𝒮_q` lie in `ℐ_q`.
* `inIM_nilsson`: `Σ c_{β,j} r^β (log r)^j ∈ ℐ_q` when `c_{β,j} ∈ 𝒮_{q-j}`.
* `inI_zero_iff`: `ℐ_0` consists of the semialgebraic germs; `massBound_zero_of`.
-/

@[expose] public section
noncomputable section

namespace SemialgMoments.ArithVar

open Complex Filter Topology Set MeasureTheory Problem26
open OAI.NumberTheory.Transcendence

theorem InIM.inI {q : ℕ} {P : ℝ → ℂ} (h : InIM q P) : InI q P :=
  let ⟨K, hK, _⟩ := h; ⟨K, hK⟩

/-- The weight function of the mass bound. -/
def parMass {q : ℕ} (L : ℕ) (ε : ℝ) (K : (Fin (q + 1) → ℝ) → ℂ) (y : Fin (q + 1) → ℝ) : ℝ :=
  if 0 < y 0 ∧ y 0 < ε then y 0 ^ L * ‖K y‖ else 0

theorem par_massBound_iff {q : ℕ} (K : (Fin (q + 1) → ℝ) → ℂ) :
    MassBound K ↔ ∃ (L : ℕ) (ε : ℝ), 0 < ε ∧ Integrable (parMass L ε K) := Iff.rfl

theorem parMass_nonneg {q : ℕ} (L : ℕ) (ε : ℝ) (K : (Fin (q + 1) → ℝ) → ℂ) (y : Fin (q + 1) → ℝ) :
    0 ≤ parMass L ε K y := by
  unfold parMass
  split_ifs with h
  · exact mul_nonneg (pow_nonneg h.1.le _) (norm_nonneg _)
  · exact le_rfl

theorem par_measurable_mass {q : ℕ} (L : ℕ) (ε : ℝ) {K : (Fin (q + 1) → ℝ) → ℂ}
    (hK : Measurable K) : Measurable (parMass L ε K) := by
  have h0 : Measurable (fun y : Fin (q + 1) → ℝ => y 0) := measurable_pi_apply 0
  refine Measurable.ite ?_ ((h0.pow_const L).mul hK.norm) measurable_const
  exact (measurableSet_lt measurable_const h0).inter (measurableSet_lt h0 measurable_const)

/-- Shrinking `ε` and raising `L` in the mass bound. -/
theorem parMass_le {q : ℕ} {L L' : ℕ} {ε ε' : ℝ} (hL : L ≤ L') (hε : ε' ≤ ε) (hε1 : ε' ≤ 1)
    (K : (Fin (q + 1) → ℝ) → ℂ) (y : Fin (q + 1) → ℝ) : parMass L' ε' K y ≤ parMass L ε K y := by
  unfold parMass
  by_cases h : 0 < y 0 ∧ y 0 < ε'
  · rw [ite_eq_left h, ite_eq_left ⟨h.1, h.2.trans_le hε⟩]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_of_le_one h.1.le (h.2.le.trans hε1) hL) (norm_nonneg _)
  · rw [ite_eq_right h]
    exact parMass_nonneg L ε K y

theorem par_integrable_mass_mono {q : ℕ} {L L' : ℕ} {ε ε' : ℝ} (hL : L ≤ L') (hε : ε' ≤ ε)
    (hε1 : ε' ≤ 1) {K : (Fin (q + 1) → ℝ) → ℂ} (hK : Measurable K)
    (h : Integrable (parMass L ε K)) : Integrable (parMass L' ε' K) :=
  h.mono' (par_measurable_mass L' ε' hK).aestronglyMeasurable
    (Eventually.of_forall fun y => by
      rw [Real.norm_of_nonneg (parMass_nonneg _ _ _ _)]
      exact parMass_le hL hε hε1 K y)

/-- A general domination principle for mass bounds. -/
theorem par_massBound_of_le {q : ℕ} {K K' : (Fin (q + 1) → ℝ) → ℂ}
    (hK' : Measurable K') (h : MassBound K) (a : ℕ) (C ε₀ : ℝ) (hε₀ : 0 < ε₀)
    (hle : ∀ y : Fin (q + 1) → ℝ, 0 < y 0 → y 0 < ε₀ → y 0 ^ a * ‖K' y‖ ≤ C * ‖K y‖) :
    MassBound K' := by
  obtain ⟨L, ε, hε, hi⟩ := h
  refine ⟨L + a, min ε ε₀, lt_min hε hε₀, ?_⟩
  refine (hi.const_mul |C|).mono' (par_measurable_mass _ _ hK').aestronglyMeasurable
    (Eventually.of_forall fun y => ?_)
  change ‖parMass (L + a) (min ε ε₀) K' y‖ ≤ |C| * parMass L ε K y
  rw [Real.norm_of_nonneg (parMass_nonneg _ _ _ _)]
  unfold parMass
  by_cases h : 0 < y 0 ∧ y 0 < min ε ε₀
  · rw [ite_eq_left h, ite_eq_left ⟨h.1, h.2.trans_le (min_le_left _ _)⟩, pow_add, mul_assoc]
    have h1 := hle y h.1 (h.2.trans_le (min_le_right _ _))
    have h2 : C * ‖K y‖ ≤ |C| * ‖K y‖ := mul_le_mul_of_nonneg_right (le_abs_self C) (norm_nonneg _)
    calc y 0 ^ L * (y 0 ^ a * ‖K' y‖) ≤ y 0 ^ L * (|C| * ‖K y‖) :=
          mul_le_mul_of_nonneg_left (h1.trans h2) (pow_nonneg h.1.le _)
      _ = _ := by ring
  · rw [ite_eq_right h]
    exact mul_nonneg (abs_nonneg _) (parMass_nonneg L ε K y)

/-! ## Vector space structure -/

theorem InIM.congr {q : ℕ} {P P' : ℝ → ℂ} (h : InIM q P)
    (he : ∀ᶠ r in 𝓝[>] (0 : ℝ), P' r = P r) : InIM q P' := by
  obtain ⟨K, hK, hM⟩ := h
  refine ⟨K, ⟨hK.sa, ?_⟩, hM⟩
  filter_upwards [hK.ev, he] with r hr h
  exact ⟨hr.1, h.trans hr.2⟩

theorem inIM_zero (q : ℕ) : InIM q (fun _ => (0 : ℂ)) := by
  refine ⟨fun _ => 0, ⟨by sadef, Eventually.of_forall fun r => ?_⟩, 0, 1, one_pos, ?_⟩
  · have : fib (fun _ : Fin (q + 1) → ℝ => (0 : ℂ)) r = fun _ => 0 := rfl
    rw [this]
    exact ⟨integrable_zero _ _ _, by simp⟩
  · simp

theorem InIM.add {q : ℕ} {P₁ P₂ : ℝ → ℂ} (h₁ : InIM q P₁) (h₂ : InIM q P₂) :
    InIM q (fun r => P₁ r + P₂ r) := by
  obtain ⟨K₁, hK₁, L₁, ε₁, hε₁, hM₁⟩ := h₁
  obtain ⟨K₂, hK₂, L₂, ε₂, hε₂, hM₂⟩ := h₂
  have s1 := hK₁.sa
  have s2 := hK₂.sa
  have hsa : Geo.SA ∅ (fun y => K₁ y + K₂ y) := by sadef
  refine ⟨fun y => K₁ y + K₂ y, ⟨hsa, ?_⟩, max L₁ L₂, min (min ε₁ ε₂) 1,
    lt_min (lt_min hε₁ hε₂) one_pos, ?_⟩
  · filter_upwards [hK₁.ev, hK₂.ev] with r h1 h2
    refine ⟨h1.1.add h2.1, ?_⟩
    rw [h1.2, h2.2, ← integral_add h1.1 h2.1]
    rfl
  · have i1 := par_integrable_mass_mono (le_max_left L₁ L₂)
      ((min_le_left _ _).trans (min_le_left ε₁ ε₂)) (min_le_right _ _) (measurable_of_sa s1) hM₁
    have i2 := par_integrable_mass_mono (le_max_right L₁ L₂)
      ((min_le_left _ _).trans (min_le_right ε₁ ε₂)) (min_le_right _ _) (measurable_of_sa s2) hM₂
    refine (i1.add i2).mono' (par_measurable_mass _ _ (measurable_of_sa hsa)).aestronglyMeasurable
      (Eventually.of_forall fun y => ?_)
    change ‖parMass (max L₁ L₂) (min (min ε₁ ε₂) 1) (fun y => K₁ y + K₂ y) y‖ ≤ _
    rw [Real.norm_of_nonneg (parMass_nonneg _ _ _ _)]
    simp only [parMass, Pi.add_apply]
    split_ifs with h
    · rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (pow_nonneg h.1.le _)
    · simp

theorem InIM.qbar_smul {q : ℕ} {P : ℝ → ℂ} {c : ℂ} (hc : c ∈ Problem26.KZ.Qbar) (h : InIM q P) :
    InIM q (fun r => c * P r) := by
  obtain ⟨K, hK, hM⟩ := h
  have s1 := hK.sa
  have s2 : Geo.SA ∅ (fun _ : Fin (q + 1) → ℝ => c) := sa_qbar hc
  have hsa : Geo.SA ∅ (fun y => c * K y) := by sadef
  refine ⟨fun y => c * K y, ⟨hsa, ?_⟩, ?_⟩
  · filter_upwards [hK.ev] with r h1
    refine ⟨h1.1.const_mul c, ?_⟩
    rw [h1.2, ← integral_const_mul]
    rfl
  · refine par_massBound_of_le (measurable_of_sa hsa) hM 0 ‖c‖ 1 one_pos
      fun y _ _ => ?_
    simp

theorem InIM.mul_rpowQ {q : ℕ} {P : ℝ → ℂ} (β : ℚ) (h : InIM q P) :
    InIM q (fun r => ((rpowQ β r : ℝ) : ℂ) * P r) := by
  obtain ⟨K, hK, hM⟩ := h
  have s1 := hK.sa
  have s2 := sa_rpowQ β
  have hsa : Geo.SA ∅ (fun y : Fin (q + 1) → ℝ => ((rpowQ β (y 0) : ℝ) : ℂ) * K y) := by sadef
  refine ⟨_, ⟨hsa, ?_⟩, ?_⟩
  · filter_upwards [hK.ev] with r h1
    have e : fib (fun y : Fin (q + 1) → ℝ => ((rpowQ β (y 0) : ℝ) : ℂ) * K y) r
        = fun x => ((rpowQ β r : ℝ) : ℂ) * fib K r x := by
      funext x
      simp [fib]
    rw [e]
    refine ⟨h1.1.const_mul _, ?_⟩
    rw [h1.2, ← integral_const_mul]
  · obtain ⟨a, ha⟩ := exists_nat_ge (-(β : ℝ))
    refine par_massBound_of_le (measurable_of_sa hsa) hM a 1 1 one_pos
      fun y h0 h1 => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (rpowQ_nonneg _ _), rpowQ_of_pos β h0,
      ← mul_assoc, ← Real.rpow_natCast, ← Real.rpow_add h0]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_one h0.le h1.le (by linarith)) (norm_nonneg _)

/-! ## Adjoining a last integration variable -/

/-- Extension of `K` by a new last variable `v`, with a factor `g r v` (`r` the parameter). -/
def parExt {q : ℕ} (K : (Fin (q + 1) → ℝ) → ℂ) (g : ℝ → ℝ → ℂ) (y : Fin (q + 2) → ℝ) : ℂ :=
  K (fun i => y i.castSucc) * g (y 0) (y (Fin.last (q + 1)))

theorem par_cons_castSucc {q : ℕ} (r : ℝ) (x : Fin (q + 1) → ℝ) :
    (fun i : Fin (q + 1) => (Fin.cons r x : Fin (q + 2) → ℝ) i.castSucc)
      = Fin.cons r (fun i => x i.castSucc) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp
  · rw [Fin.cons_succ, ← Fin.succ_castSucc, Fin.cons_succ]

theorem par_piLast_apply {n : ℕ} (y : Fin (n + 1) → ℝ) :
    MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) (Fin.last n) y
      = (y (Fin.last n), fun i => y i.castSucc) := by
  ext i <;> simp [MeasurableEquiv.piFinSuccAbove_apply, Fin.insertNthEquiv, Fin.init]

theorem parExt_fib {q : ℕ} (K : (Fin (q + 1) → ℝ) → ℂ) (g : ℝ → ℝ → ℂ) (r : ℝ) :
    fib (parExt K g) r = (fun z : ℝ × (Fin q → ℝ) => g r z.1 * fib K r z.2) ∘
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (q + 1) => ℝ) (Fin.last q)) := by
  funext x
  have h1 : (Fin.cons r x : Fin (q + 2) → ℝ) (Fin.last (q + 1)) = x (Fin.last q) := by
    rw [← Fin.succ_last, Fin.cons_succ]
  simp only [fib, parExt, Function.comp_apply, par_cons_castSucc, Fin.cons_zero, h1,
    par_piLast_apply]
  ring

theorem parExt_mass {q : ℕ} (K : (Fin (q + 1) → ℝ) → ℂ) (g : ℝ → ℝ → ℂ) (L : ℕ) (ε : ℝ) :
    parMass L ε (parExt K g) = (fun z : ℝ × (Fin (q + 1) → ℝ) =>
      if 0 < z.2 0 ∧ z.2 0 < ε then z.2 0 ^ L * ‖K z.2‖ * ‖g (z.2 0) z.1‖ else 0) ∘
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (q + 2) => ℝ) (Fin.last (q + 1))) := by
  funext y
  simp only [parMass, parExt, Function.comp_apply, par_piLast_apply, Fin.castSucc_zero, norm_mul,
    mul_assoc]

/-- **Adjoining a variable.**  If `g r` is integrable with integral `G r` and
`r^m ∫ |g r v| dv ≤ C` for small `r > 0`, then `K(r,x) g(r,v)` presents `G · P` and satisfies the
mass bound. -/
theorem par_ext {q : ℕ} {K : (Fin (q + 1) → ℝ) → ℂ} {P : ℝ → ℂ} {g : ℝ → ℝ → ℂ} {G : ℝ → ℂ}
    (hK : ParamRep q K P) (hM : MassBound K) (hsa : Geo.SA ∅ (parExt K g)) (m : ℕ) (C ε₀ : ℝ)
    (hε₀ : 0 < ε₀)
    (hg : ∀ r : ℝ, 0 < r → r < ε₀ →
      Integrable (g r) ∧ ∫ v, g r v = G r ∧ r ^ m * ∫ v, ‖g r v‖ ≤ C) :
    ParamRep (q + 1) (parExt K g) (fun r => G r * P r) ∧ MassBound (parExt K g) := by
  refine ⟨⟨hsa, ?_⟩, ?_⟩
  · filter_upwards [hK.ev, Ioo_mem_nhdsGT hε₀] with r hr hr0
    obtain ⟨hgi, hgG, -⟩ := hg r hr0.1 hr0.2
    have hmp := volume_preserving_piFinSuccAbove (fun _ : Fin (q + 1) => ℝ) (Fin.last q)
    rw [parExt_fib]
    constructor
    · exact (hmp.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).2
        (hgi.mul_prod hr.1)
    · simp only [Function.comp_def]
      rw [hmp.integral_comp' (f := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (q + 1) => ℝ)
          (Fin.last q)) (fun z : ℝ × (Fin q → ℝ) => g r z.1 * fib K r z.2),
        show (volume : Measure (ℝ × (Fin q → ℝ))) = (volume : Measure ℝ).prod volume from rfl,
        integral_prod_mul (g r) (fib K r), hgG, hr.2]
  · obtain ⟨L, ε, hε, hi⟩ := hM
    have hC : 0 ≤ C := by
      obtain ⟨-, -, h⟩ := hg (ε₀ / 2) (by linarith) (by linarith)
      exact le_trans (mul_nonneg (by positivity) (integral_nonneg fun _ => norm_nonneg _)) h
    refine ⟨L + m, min ε ε₀, lt_min hε hε₀, ?_⟩
    have hmeas := par_measurable_mass (L + m) (min ε ε₀) (measurable_of_sa hsa)
    set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (q + 2) => ℝ) (Fin.last (q + 1)) with he
    have hmp : MeasurePreserving e := volume_preserving_piFinSuccAbove _ _
    set Ψ : ℝ × (Fin (q + 1) → ℝ) → ℝ := fun z =>
      if 0 < z.2 0 ∧ z.2 0 < min ε ε₀ then z.2 0 ^ (L + m) * ‖K z.2‖ * ‖g (z.2 0) z.1‖ else 0
      with hΨ
    have hcomp : parMass (L + m) (min ε ε₀) (parExt K g) = Ψ ∘ e := parExt_mass K g _ _
    have hΨm : Measurable Ψ := by
      have : Ψ = parMass (L + m) (min ε ε₀) (parExt K g) ∘ e.symm := by
        rw [hcomp]; funext z; simp
      rw [this]
      exact hmeas.comp e.symm.measurable
    change Integrable (parMass (L + m) (min ε ε₀) (parExt K g))
    rw [hcomp]
    refine (hmp.integrable_comp_emb e.measurableEmbedding).2 ?_
    change Integrable Ψ ((volume : Measure ℝ).prod volume)
    rw [integrable_prod_iff' hΨm.aestronglyMeasurable]
    constructor
    · refine Eventually.of_forall fun z => ?_
      by_cases hz : 0 < z 0 ∧ z 0 < min ε ε₀
      · simp only [hΨ, hz, and_self, ite_true]
        exact (hg (z 0) hz.1 (hz.2.trans_le (min_le_right _ _))).1.norm.const_mul _
      · simp only [hΨ, hz, ite_false]
        exact integrable_zero _ _ _
    · have hm2 : AEStronglyMeasurable (fun z : Fin (q + 1) → ℝ => ∫ v : ℝ, ‖Ψ (v, z)‖)
          (volume : Measure (Fin (q + 1) → ℝ)) := by
        have h1 : AEStronglyMeasurable (fun w : (Fin (q + 1) → ℝ) × ℝ => ‖Ψ w.swap‖)
            ((volume : Measure (Fin (q + 1) → ℝ)).prod (volume : Measure ℝ)) :=
          (hΨm.norm.comp measurable_swap).aestronglyMeasurable
        exact h1.integral_prod_right'
      refine (hi.const_mul C).mono' hm2 (Eventually.of_forall fun z => ?_)
      rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
      by_cases hz : 0 < z 0 ∧ z 0 < min ε ε₀
      · have hz' : 0 < z 0 ∧ z 0 < ε := ⟨hz.1, hz.2.trans_le (min_le_left _ _)⟩
        have h3 := (hg (z 0) hz.1 (hz.2.trans_le (min_le_right _ _))).2.2
        have e1 : ∀ v : ℝ, ‖Ψ (v, z)‖ = z 0 ^ (L + m) * ‖K z‖ * ‖g (z 0) v‖ := by
          intro v
          simp only [hΨ, hz, and_self, ite_true]
          rw [Real.norm_of_nonneg (by have := hz.1; positivity)]
        simp only [e1, hz', and_self, ite_true]
        rw [integral_const_mul]
        calc z 0 ^ (L + m) * ‖K z‖ * ∫ v, ‖g (z 0) v‖
            = (z 0 ^ L * ‖K z‖) * (z 0 ^ m * ∫ v, ‖g (z 0) v‖) := by ring
          _ ≤ (z 0 ^ L * ‖K z‖) * C :=
            mul_le_mul_of_nonneg_left h3 (mul_nonneg (pow_nonneg hz.1.le _) (norm_nonneg _))
          _ = _ := by ring
      · have e1 : ∀ v : ℝ, ‖Ψ (v, z)‖ = 0 := by
          intro v
          simp only [hΨ, hz, ite_false, norm_zero]
        simp only [e1, integral_zero]
        exact mul_nonneg hC (parMass_nonneg L ε K z)

/-! ## Padding -/

theorem par_integral_unitInd : ∫ v : ℝ, FiltVar.unitInd v = 1 := by
  have h := FiltVar.integral_pow_mul_unitInd 0
  simpa using h

theorem par_integrable_unitInd : Integrable FiltVar.unitInd := by
  have h := FiltVar.integrable_pow_mul_unitInd 0
  simpa using h

theorem par_norm_unitInd (v : ℝ) : ‖FiltVar.unitInd v‖ = if 0 < v ∧ v < 1 then 1 else 0 := by
  unfold FiltVar.unitInd
  split_ifs <;> simp

theorem InIM.succ {q : ℕ} {P : ℝ → ℂ} (h : InIM q P) : InIM (q + 1) P := by
  obtain ⟨K, hK, hM⟩ := h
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
  obtain ⟨h1, h2⟩ := par_ext (g := fun _ v => FiltVar.unitInd v) (G := fun _ => 1) hK hM hsa 0 1 1
    one_pos (fun r _ _ => ⟨par_integrable_unitInd, par_integral_unitInd, by rw [hn]; simp⟩)
  exact InIM.congr ⟨_, h1, h2⟩ (Eventually.of_forall fun r => by simp)

theorem InIM.mono {q q' : ℕ} {P : ℝ → ℂ} (h : InIM q P) (hq : q ≤ q') : InIM q' P := by
  induction hq with
  | refl => exact h
  | step _ ih => exact ih.succ

/-! ## Formula (log) -/

/-- The integrand of formula (log), cut off to `0 < v < 1`. -/
def parLogK (r v : ℝ) : ℝ := if 0 < v ∧ v < 1 then (r - 1) / (1 + v * (r - 1)) else 0

theorem par_log_integral {r : ℝ} (h0 : 0 < r) (h1 : r < 1) :
    IntegrableOn (fun v : ℝ => (r - 1) / (1 + v * (r - 1))) (Ioo 0 1) ∧
      ∫ v in Ioo (0 : ℝ) 1, (r - 1) / (1 + v * (r - 1)) = Real.log r := by
  have hpos : ∀ v ∈ Icc (0 : ℝ) 1, 0 < 1 + v * (r - 1) := by
    intro v hv
    nlinarith [hv.1, hv.2]
  have hcont : ContinuousOn (fun v : ℝ => (r - 1) / (1 + v * (r - 1))) (Icc 0 1) := by
    refine ContinuousOn.div continuousOn_const (by fun_prop) fun v hv => (hpos v hv).ne'
  have hint : IntegrableOn (fun v : ℝ => (r - 1) / (1 + v * (r - 1))) (Icc 0 1) :=
    hcont.integrableOn_Icc
  refine ⟨hint.mono_set Ioo_subset_Icc_self, ?_⟩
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

theorem par_log_g {r : ℝ} (h0 : 0 < r) (h1 : r < 1) :
    Integrable (fun v : ℝ => ((parLogK r v : ℝ) : ℂ)) ∧
      ∫ v : ℝ, ((parLogK r v : ℝ) : ℂ) = ((Real.log r : ℝ) : ℂ) ∧
      r ^ 1 * ∫ v : ℝ, ‖((parLogK r v : ℝ) : ℂ)‖ ≤ 1 := by
  obtain ⟨hi, hv⟩ := par_log_integral h0 h1
  have he : parLogK r = (Ioo (0 : ℝ) 1).indicator (fun v => (r - 1) / (1 + v * (r - 1))) := by
    funext v
    by_cases hv : v ∈ Ioo (0 : ℝ) 1
    · rw [indicator_of_mem hv]
      exact ite_eq_left hv
    · rw [indicator_of_notMem hv]
      exact ite_eq_right hv
  have hI : Integrable (parLogK r) := by
    rw [he, integrable_indicator_iff measurableSet_Ioo]
    exact hi
  have hint : ∫ v : ℝ, parLogK r v = Real.log r := by
    rw [he, integral_indicator measurableSet_Ioo, hv]
  refine ⟨hI.ofReal, ?_, ?_⟩
  · rw [← hint]
    exact integral_ofReal
  · have hn : ∀ v : ℝ, ‖((parLogK r v : ℝ) : ℂ)‖ = -parLogK r v := by
      intro v
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos]
      unfold parLogK
      split_ifs with h
      · exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by nlinarith [h.1, h.2])
      · exact le_rfl
    simp only [hn]
    rw [integral_neg, hint, pow_one]
    have h3 : Real.log r⁻¹ ≤ r⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.2 h0)
    rw [Real.log_inv] at h3
    calc r * -Real.log r ≤ r * (r⁻¹ - 1) := mul_le_mul_of_nonneg_left h3 h0.le
      _ = 1 - r := by field_simp
      _ ≤ 1 := by linarith

theorem InIM.mul_log {q : ℕ} {P : ℝ → ℂ} (h : InIM q P) :
    InIM (q + 1) (fun r => ((Real.log r : ℝ) : ℂ) * P r) := by
  obtain ⟨K, hK, hM⟩ := h
  have s1 := hK.sa
  have hsa : Geo.SA ∅ (parExt K fun r v => ((parLogK r v : ℝ) : ℂ)) := by
    unfold parExt parLogK
    sadef
  obtain ⟨h1, h2⟩ := par_ext (g := fun r v => ((parLogK r v : ℝ) : ℂ))
    (G := fun r => ((Real.log r : ℝ) : ℂ)) hK hM hsa 1 1 1 one_pos
    (fun r h0 h1 => par_log_g h0 h1)
  exact ⟨_, h1, h2⟩

theorem InIM.mul_log_pow {q : ℕ} {P : ℝ → ℂ} (j : ℕ) (h : InIM q P) :
    InIM (q + j) (fun r => ((Real.log r : ℝ) : ℂ) ^ j * P r) := by
  induction j with
  | zero => simpa using h
  | succ j ih =>
    have := ih.mul_log
    refine InIM.congr this (Eventually.of_forall fun r => ?_)
    ring

/-! ## Constants -/

theorem inIM_const_of_isSARealIn {n : ℕ} {x : ℝ} (h : IsSARealIn n x) :
    InIM n (fun _ => (x : ℂ)) := by
  obtain ⟨φ, hφ, hi, rfl⟩ := h
  have hsa : Geo.SA ∅ (fun y : Fin (n + 1) → ℝ => ((φ (fun i => y i.succ) : ℝ) : ℂ)) := by sadef
  refine ⟨_, ⟨hsa, Eventually.of_forall fun r => ?_⟩, 0, 1, one_pos, ?_⟩
  · have e : fib (fun y : Fin (n + 1) → ℝ => ((φ (fun i => y i.succ) : ℝ) : ℂ)) r
        = fun x => ((φ x : ℝ) : ℂ) := by
      funext x
      simp [fib]
    rw [e]
    exact ⟨hi.ofReal, integral_ofReal.symm⟩
  · have e : (fun y : Fin (n + 1) → ℝ => if 0 < y 0 ∧ y 0 < 1 then
          y 0 ^ 0 * ‖((φ (fun i => y i.succ) : ℝ) : ℂ)‖ else 0)
        = (fun z : ℝ × (Fin n → ℝ) => (Ioo (0 : ℝ) 1).indicator (fun _ => (1 : ℝ)) z.1 * ‖φ z.2‖) ∘
          (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0) := by
      funext y
      have ht : Fin.tail y = fun i => y i.succ := rfl
      simp only [Function.comp_apply, MeasurableEquiv.piFinSuccAbove_apply,
        Fin.insertNthEquiv_zero, Fin.consEquiv_symm_apply, ht, Set.indicator, Set.mem_Ioo,
        Complex.norm_real, pow_zero, one_mul]
      split_ifs <;> simp
    rw [e]
    have hmp := volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
    refine (hmp.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).2 ?_
    refine Integrable.mul_prod ?_ hi.norm
    rw [integrable_indicator_iff measurableSet_Ioo]
    exact integrableOn_const (by simp)

theorem inIM_const_of_mem_saSpan {q : ℕ} {A : ℂ} (hA : A ∈ saSpan q) : InIM q (fun _ => A) := by
  induction hA using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨r, ⟨n, hn, hr⟩, rfl⟩ := hx
    exact (inIM_const_of_isSARealIn hr).mono hn
  | zero => exact inIM_zero q
  | add x y _ _ hx hy => exact hx.add hy
  | smul c x _ hx => exact hx.qbar_smul c.2

/-! ## Nilsson-type germs -/

theorem inIM_nilsson {q : ℕ} (T : Finset (ℚ × ℕ)) (c : ℚ × ℕ → ℂ)
    (hc : ∀ p ∈ T, p.2 ≤ q ∧ c p ∈ saSpan (q - p.2)) :
    InIM q (fun r : ℝ => ∑ p ∈ T,
      c p * ((r ^ ((p.1 : ℚ) : ℝ) : ℝ) : ℂ) * ((Real.log r : ℝ) : ℂ) ^ p.2) := by
  classical
  induction T using Finset.induction_on with
  | empty => simpa using inIM_zero q
  | insert p T hp ih =>
    have h1 := ih fun p' hp' => hc p' (Finset.mem_insert_of_mem hp')
    obtain ⟨hpq, hcp⟩ := hc p (Finset.mem_insert_self p T)
    have h2 := ((inIM_const_of_mem_saSpan hcp).mul_rpowQ p.1).mul_log_pow p.2
    rw [Nat.sub_add_cancel hpq] at h2
    refine InIM.congr (h2.add h1) ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    rw [Finset.sum_insert hp, rpowQ_of_pos p.1 hr]
    ring

/-! ## `ℐ_0` -/

theorem par_integral_fin_zero (f : (Fin 0 → ℝ) → ℂ) : ∫ x, f x = f default := by
  have h : (volume : Measure (Fin 0 → ℝ)) Set.univ = 1 := by
    rw [← Set.pi_univ (Set.univ : Set (Fin 0)), volume_pi, Measure.pi_pi]
    simp
  rw [integral_unique]
  simp only [Measure.real, h, ENNReal.toReal_one, one_smul]
  exact congrArg f (Subsingleton.elim _ _)

theorem par_integrable_fin_zero (f : (Fin 0 → ℝ) → ℂ) : Integrable f := by
  have h : (volume : Measure (Fin 0 → ℝ)) Set.univ = 1 := by
    rw [← Set.pi_univ (Set.univ : Set (Fin 0)), volume_pi, Measure.pi_pi]
    simp
  have : IsFiniteMeasure (volume : Measure (Fin 0 → ℝ)) := ⟨by rw [h]; simp⟩
  exact Integrable.of_finite

/-- `ℐ_0` consists of the semialgebraic germs. -/
theorem inI_zero_iff (P : ℝ → ℂ) :
    InI 0 P ↔ ∃ k : ℝ → ℂ, Geo.SA ∅ k ∧ ∀ᶠ r in 𝓝[>] (0 : ℝ), P r = k r := by
  constructor
  · rintro ⟨K, hK⟩
    have s1 := hK.sa
    refine ⟨fun r => K (Fin.cons r default), by sadef, ?_⟩
    filter_upwards [hK.ev] with r hr
    rw [hr.2, par_integral_fin_zero]
    rfl
  · rintro ⟨k, hk, he⟩
    refine ⟨fun y => k (y 0), ⟨by sadef, ?_⟩⟩
    filter_upwards [he] with r hr
    refine ⟨par_integrable_fin_zero _, ?_⟩
    rw [par_integral_fin_zero, hr]
    simp [fib]

/-- A measurable function of the parameter alone with at most polynomial growth at `0+`
satisfies the mass bound. -/
theorem massBound_zero_of {K : (Fin 1 → ℝ) → ℂ} (hK : Measurable K) (C : ℝ) (m : ℕ) (ε : ℝ)
    (hε : 0 < ε) (hb : ∀ y : Fin 1 → ℝ, 0 < y 0 → y 0 < ε → ‖K y‖ ≤ C * (y 0) ^ (-(m : ℤ))) :
    MassBound K := by
  refine ⟨m, ε, hε, ?_⟩
  change Integrable (parMass m ε K)
  have hs : MeasurableSet {y : Fin 1 → ℝ | 0 < y 0 ∧ y 0 < ε} :=
    (measurableSet_lt measurable_const (measurable_pi_apply 0)).inter
      (measurableSet_lt (measurable_pi_apply 0) measurable_const)
  have hfin : (volume : Measure (Fin 1 → ℝ)) {y : Fin 1 → ℝ | 0 < y 0 ∧ y 0 < ε} < ⊤ := by
    refine lt_of_le_of_lt (measure_mono ?_) (measure_closedBall_lt_top (x := (0 : Fin 1 → ℝ)) (r := ε))
    intro y hy
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg hε.le]
    intro i
    rw [Fin.fin_one_eq_zero i, Real.norm_of_nonneg hy.1.le]
    exact hy.2.le
  have e : parMass m ε K = {y : Fin 1 → ℝ | 0 < y 0 ∧ y 0 < ε}.indicator (parMass m ε K) := by
    funext y
    by_cases hy : y ∈ {y : Fin 1 → ℝ | 0 < y 0 ∧ y 0 < ε}
    · rw [indicator_of_mem hy]
    · rw [indicator_of_notMem hy]
      exact ite_eq_right hy
  rw [e, integrable_indicator_iff hs]
  refine Measure.integrableOn_of_bounded hfin.ne (par_measurable_mass m ε hK).aestronglyMeasurable
    (M := |C|) ?_
  refine (ae_restrict_iff' hs).2 (Eventually.of_forall fun y hy => ?_)
  rw [Real.norm_of_nonneg (parMass_nonneg _ _ _ _)]
  have h1 : parMass m ε K y = y 0 ^ m * ‖K y‖ := ite_eq_left hy
  rw [h1]
  calc y 0 ^ m * ‖K y‖ ≤ y 0 ^ m * (C * (y 0) ^ (-(m : ℤ))) :=
        mul_le_mul_of_nonneg_left (hb y hy.1 hy.2) (pow_nonneg hy.1.le _)
    _ = C := by
        rw [zpow_neg, zpow_natCast]
        field_simp [hy.1.ne']
    _ ≤ |C| := le_abs_self C

end SemialgMoments.ArithVar
