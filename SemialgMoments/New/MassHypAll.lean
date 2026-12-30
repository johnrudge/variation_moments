module

public import SemialgMoments.New.MassLoc
public import SemialgMoments.New.ArithVarDefs
public import SemialgMoments.New.VolTameIntegral

/-!
# Lemma growth (3): the mass bound in every dimension

`massHyp_all : ∀ q, MassHyp q`. For a presentation `P(r) = ∫ K(r, x) dx` with `K` semialgebraic
over `∅`, there are `L ∈ ℕ` and `ε > 0` with `∫_{0<r<ε} r^L |K(r, x)| < ∞`.

The proof has three steps.

1. *Slabs near generic parameters* (`slab_generic`). Let `t₀` be generic with an integrable fibre.
   By `VolTame.fibre_integral` the fibre mass is analytic near `t₀`, so a slab `α < r < β` around
   `t₀` has finite mass. Generic points are dense, so every interval `(0, m)` contains such a slab.
2. *Local integrability* (`locInt`). Transport to the cube, rectilinearise the cut-off parameter
   and the density, and apply `MassLoc.chart_loc` on each chart. This gives `κ > 0` such that
   every slab `δ ≤ r < κ` has finite mass.
3. *Mass bound* (`massBound_of_paramRep`). Apply the tame mass lemma `R.tameMass` to `r` on the
   slab `0 < r < κ`, then round the exponent up to an integer.

The manuscript's own proof cites the theorem of Cluckers and Miller on integrals of constructible
functions. Here that is replaced by rectilinearisation together with analyticity of fibre
integrals at generic parameters, which are both already formalised.
-/

open MeasureTheory Set Filter Topology
open OAI.NumberTheory.Transcendence Geo
open OAI.NumberTheory.Transcendence.Rect (BoxSpace box tile mem_box box_tile open_box jac MapBox)
open Problem26.ThmZ (sig sig_image sig_injOn sig_hasFDerivWithinAt integrable_sig_iff)

@[expose] public section
noncomputable section

namespace SemialgMoments.MassHypAll

open SemialgMoments.ArithVar

variable {q : ℕ}

/-! ## Preliminaries -/

/-- Change of variables `ℝ^N ← (0,1)^N` for lower integrals. -/
lemma lintegral_sig {N : ℕ} (g : (Fin N → ℝ) → ENNReal) :
    ∫⁻ x, g x = ∫⁻ y in box, ENNReal.ofReal |jac sig y| * g (sig y) := by
  rw [← setLIntegral_univ, ← sig_image]
  exact lintegral_image_eq_lintegral_abs_det_fderiv_mul volume open_box.measurableSet
    sig_hasFDerivWithinAt sig_injOn g

/-- Every interval `(0, m)` contains a generic parameter. -/
lemma exists_generic {m : ℝ} (hm : 0 < m) :
    ∃ t₀ : Fin 1 → ℝ, SemialgMoments.VolTame.Generic t₀ ∧ t₀ 0 ∈ Ioo 0 m := by
  by_contra hcon
  push Not at hcon
  have h1 : volume {t : Fin 1 → ℝ | t 0 ∈ Ioo 0 m} = 0 := by
    have h := SemialgMoments.VolTame.ae_generic (r := 1)
    rw [ae_iff] at h
    exact measure_mono_null (fun t ht hg => hcon t hg ht) h
  have h2 : volume {t : Fin 1 → ℝ | t 0 ∈ Ioo 0 m} = ENNReal.ofReal m := by
    have := (volume_preserving_funUnique (Fin 1) ℝ).measure_preimage
      (measurableSet_Ioo (a := (0:ℝ)) (b := m)).nullMeasurableSet
    rw [Real.volume_Ioo, sub_zero] at this
    exact this
  rw [h2, ENNReal.ofReal_eq_zero] at h1
  linarith

lemma exists_pos_le_finite {ι : Type} [Finite ι] (f : ι → ℝ) (hf : ∀ k, 0 < f k) :
    ∃ c > 0, ∀ k, c ≤ f k := by
  rcases isEmpty_or_nonempty ι with h | h
  · exact ⟨1, one_pos, fun k => (IsEmpty.false k).elim⟩
  · have := Fintype.ofFinite ι
    exact ⟨Finset.univ.inf' Finset.univ_nonempty f,
      (Finset.lt_inf'_iff _).2 fun k _ => hf k, fun k => Finset.inf'_le _ (Finset.mem_univ k)⟩

lemma symm_piFinSuccAbove_zero (r : ℝ) (x : Fin q → ℝ) :
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (q + 1) => ℝ) 0).symm (r, x) = Fin.cons r x := by
  rw [← Fin.insertNth_zero']
  rfl


/-! ## Generic points over a countable set of parameters -/

theorem countable_adjoin {k : Set ℝ} (hk : k.Countable) :
    Countable (IntermediateField.adjoin ℚ k) := by
  rw [← Cardinal.mk_le_aleph0_iff]
  refine (IntermediateField.cardinalMk_adjoin_le ℚ k).trans ?_
  have h1 : Cardinal.mk ℚ ≤ Cardinal.aleph0 := Cardinal.mk_le_aleph0
  have h2 : Cardinal.mk k ≤ Cardinal.aleph0 := by
    have := hk.to_subtype
    exact Cardinal.mk_le_aleph0
  exact sup_le (sup_le h1 h2) le_rfl

/-- A real number which is not algebraic over `ℚ(k)` is generic over `k`. -/
theorem genericK_of_not_algebraic {k : Set ℝ} {x : ℝ}
    (hx : ¬ IsAlgebraic (IntermediateField.adjoin ℚ k) x) :
    SemialgMoments.VolTame.GenericK k (fun _ : Fin 1 => x) := by
  haveI : SA.QE := SA.QE.assembled
  intro p hp hpx
  have hq : SA k (fun y : ℝ => p (fun _ => y)) :=
    hp.comp (f := fun y : ℝ => fun _ : Fin 1 => y) (SA.pi fun _ => SA.self)
  obtain ⟨s, hs⟩ := hq.local_iff_or_root (algebraMap (IntermediateField.adjoin ℚ k) ℝ)
    (fun y hy => ⟨⟨y, IntermediateField.subset_adjoin ℚ _ hy⟩, rfl⟩)
  rcases hs x with h | ⟨f, _, hf, hfx⟩
  · have hT : Tendsto (fun t : Fin 1 → ℝ => t 0) (𝓝 (fun _ => x)) (𝓝 x) :=
      (continuous_apply 0).tendsto _
    filter_upwards [hT.eventually h] with t ht
    have e : t = fun _ => t 0 := funext fun i => by rw [Fin.fin_one_eq_zero i]
    rw [e]; exact ht.1 hpx
  · exact absurd ⟨f, fun e => hf (by rw [e, Polynomial.map_zero]), hfx⟩ hx

/-- Every interval `(a, b)` contains a point generic over a countable `k`. -/
lemma exists_genericK {k : Set ℝ} (hk : k.Countable) {a b : ℝ} (hab : a < b) :
    ∃ t₀ : Fin 1 → ℝ, SemialgMoments.VolTame.GenericK k t₀ ∧ t₀ 0 ∈ Ioo a b := by
  have := countable_adjoin hk
  have hS := (Algebraic.countable (IntermediateField.adjoin ℚ k) ℝ).measure_zero volume
  by_contra hcon
  push Not at hcon
  have hsub : Ioo a b ⊆ {x : ℝ | IsAlgebraic (IntermediateField.adjoin ℚ k) x} := fun x hx => by
    by_contra hna
    exact hcon _ (genericK_of_not_algebraic hna) hx
  have h1 := measure_mono_null hsub hS
  rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at h1
  linarith

/-! ## Step 1: slabs near generic parameters -/

/-- **Every interval `(0, m)` contains a slab of finite mass.** -/
theorem slab_generic {k : Set ℝ} (hk : k.Countable) {K : (Fin (q + 1) → ℝ) → ℂ} (hK : SA k K) {ε₀ : ℝ}
    (hfib : ∀ r ∈ Ioo 0 ε₀, Integrable (fib K r)) {m : ℝ} (hm : 0 < m) (hmε : m ≤ ε₀) :
    ∃ α β : ℝ, 0 < α ∧ α < β ∧ β < m ∧
      Integrable (fun u : Fin (q + 1) → ℝ => if α < u 0 ∧ u 0 < β then ‖K u‖ else 0) := by
  classical
  obtain ⟨J, hJ, hJe⟩ := Problem26.ThmZ.jac_sig_sa (N := q)
  obtain ⟨t₀, hgen, ht₀⟩ := exists_genericK hk hm
  set c := t₀ 0 with hc
  let g : (Fin 1 → ℝ) → BoxSpace q → ℝ := fun t y => |J y| * ‖K (Fin.cons (t 0) (sig y))‖
  have hJ : SA k J := hJ.of_empty
  have hg : SA k (fun p : (Fin 1 → ℝ) × BoxSpace q => g p.1 p.2) := by
    have := (Problem26.ThmZ.sa_sig (N := q)).of_empty (k := k)
    simp only [g]
    sadef
  have hpos : ∀ t, ∀ y ∈ box, 0 ≤ g t y := fun t y _ =>
    mul_nonneg (abs_nonneg _) (norm_nonneg _)
  have hfibre : ∀ r : ℝ, ∫⁻ x, ENNReal.ofReal ‖K (Fin.cons r x)‖ =
      ∫⁻ y in box, ENNReal.ofReal (g (fun _ => r) y) := by
    intro r
    rw [lintegral_sig]
    refine setLIntegral_congr_fun open_box.measurableSet fun y hy => ?_
    simp only [g, ← hJe hy]
    rw [ENNReal.ofReal_mul (abs_nonneg _)]
  have ht₀' : t₀ = fun _ => c := funext fun i => by rw [Fin.fin_one_eq_zero i]
  have hcε : c ∈ Ioo 0 ε₀ := ⟨ht₀.1, ht₀.2.trans_le hmε⟩
  have hfin : ∫⁻ y in box, ENNReal.ofReal (g t₀ y) ≠ ⊤ := by
    rw [ht₀', ← hfibre]
    exact ((hfib c hcε).norm.lintegral_lt_top).ne
  obtain ⟨F, hF, hev⟩ := SemialgMoments.VolTame.fibre_integralK hgen hg hpos hfin
  have hev2 : ∀ᶠ t in 𝓝 t₀, (0 ≤ F t ∧ ∫⁻ y in box, ENNReal.ofReal (g t y) =
      ENNReal.ofReal (F t)) ∧ F t < F t₀ + 1 :=
    hev.and (hF.continuousAt.eventually (gt_mem_nhds (lt_add_one (F t₀))))
  obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff.1 hev2
  set η' := min (η / 2) (min (c / 2) ((m - c) / 2)) with hη'_def
  have hc0 : 0 < c := ht₀.1
  have hcm : c < m := ht₀.2
  have hη' : 0 < η' := lt_min (by linarith) (lt_min (by linarith) (by linarith))
  have h1 : η' ≤ η / 2 := min_le_left _ _
  have h2 : η' ≤ c / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have h3 : η' ≤ (m - c) / 2 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨c - η', c + η', by linarith, by linarith, by linarith, ?_⟩
  have hr : ∀ r ∈ Ioo (c - η') (c + η'),
      ∫⁻ x, ENNReal.ofReal ‖K (Fin.cons r x)‖ ≤ ENNReal.ofReal (F t₀ + 1) := by
    intro r hr
    have hd : dist (fun _ : Fin 1 => r) t₀ < η := by
      rw [dist_pi_lt_iff hη]
      intro i
      rw [Fin.fin_one_eq_zero i, Real.dist_eq, ← hc, abs_lt]
      constructor <;> linarith [hr.1, hr.2]
    obtain ⟨⟨_, he⟩, hlt⟩ := hball hd
    rw [hfibre, he]
    exact ENNReal.ofReal_le_ofReal hlt.le
  have hKm : Measurable K := SemialgMoments.R.ThmZ.sa_measurable_complex hK.to_univ
  set ψ : (Fin (q + 1) → ℝ) → ℝ := fun u => if c - η' < u 0 ∧ u 0 < c + η' then ‖K u‖ else 0
    with hψ
  have hψm : Measurable ψ :=
    Measurable.ite ((measurableSet_lt measurable_const (measurable_pi_apply 0)).inter
      (measurableSet_lt (measurable_pi_apply 0) measurable_const)) hKm.norm measurable_const
  refine ⟨hψm.aestronglyMeasurable, ?_⟩
  have hψ0 : 0 ≤ᵐ[volume] ψ := Eventually.of_forall fun u => by
    simp only [Pi.zero_apply, ψ]; split_ifs <;> simp
  rw [hasFiniteIntegral_iff_ofReal hψ0]
  have hmp := (volume_preserving_piFinSuccAbove (fun _ : Fin (q + 1) => ℝ) 0).symm
  rw [← hmp.lintegral_comp hψm.ennreal_ofReal, Measure.volume_eq_prod,
    lintegral_prod (fun z => ENNReal.ofReal (ψ ((MeasurableEquiv.piFinSuccAbove
      (fun _ : Fin (q + 1) => ℝ) 0).symm z)))
      ((hψm.ennreal_ofReal.comp hmp.measurable).aemeasurable)]
  calc ∫⁻ r, ∫⁻ x, ENNReal.ofReal (ψ ((MeasurableEquiv.piFinSuccAbove
        (fun _ : Fin (q + 1) => ℝ) 0).symm (r, x)))
      ≤ ∫⁻ r, (Ioo (c - η') (c + η')).indicator (fun _ => ENNReal.ofReal (F t₀ + 1)) r := by
        refine lintegral_mono fun r => ?_
        simp only [symm_piFinSuccAbove_zero, ψ, Fin.cons_zero]
        by_cases hr' : r ∈ Ioo (c - η') (c + η')
        · simp only [show c - η' < r ∧ r < c + η' from hr', and_self, ite_true,
            indicator_of_mem hr']
          exact hr r hr'
        · have : ¬ (c - η' < r ∧ r < c + η') := hr'
          simp [this]
    _ = ENNReal.ofReal (F t₀ + 1) * volume (Ioo (c - η') (c + η')) :=
        lintegral_indicator_const measurableSet_Ioo _
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (by simp)

/-! ## Step 2: local integrability near `0⁺` -/

/-- **Local integrability.** There is `κ ∈ (0, 1]` such that every slab `δ ≤ r < κ` has finite
mass. -/
theorem locInt {k : Set ℝ} (hk : k.Countable) {K : (Fin (q + 1) → ℝ) → ℂ} (hK : SA k K) {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    (hfib : ∀ r ∈ Ioo 0 ε₀, Integrable (fib K r)) :
    ∃ κ : ℝ, 0 < κ ∧ κ ≤ 1 ∧ ∀ δ : ℝ, 0 < δ →
      Integrable (fun u : Fin (q + 1) → ℝ => if δ ≤ u 0 ∧ u 0 < κ then ‖K u‖ else 0) := by
  classical
  obtain ⟨J, hJ, hJe⟩ := SemialgMoments.R.ThmZ.jac_sig_sa (N := q + 1)
  have hs := SemialgMoments.R.ThmZ.sa_sig (N := q + 1)
  have hKu := hK.to_univ
  set t : BoxSpace (q + 1) → ℝ := fun y =>
    if 0 < sig y 0 ∧ sig y 0 < ε₀ then sig y 0 else 0 with ht_def
  set h : BoxSpace (q + 1) → ℝ := fun y => |J y| * ‖K (sig y)‖ with hh_def
  have hts : SA univ t := by simp only [ht_def]; sadef
  have hhs : SA univ h := by simp only [hh_def]; sadef
  obtain ⟨ι, _, τ, hcov, hP⟩ := SemialgMoments.R.Rect.complete (q + 1) ![t, h] (by
    intro i
    fin_cases i
    · simpa using hts
    · simpa using hhs)
  have := Fintype.ofFinite ι
  have hKm : Measurable K := SemialgMoments.R.ThmZ.sa_measurable_complex hKu
  have hJm : Measurable J := SemialgMoments.R.ThmZ.sa_measurable hJ
  have hsm : Measurable (sig (N := q + 1)) := SemialgMoments.R.ThmZ.sa_measurable_vec hs
  have htm : Measurable t := SemialgMoments.R.ThmZ.sa_measurable hts
  have hhm : Measurable h := SemialgMoments.R.ThmZ.sa_measurable hhs
  have hτm : ∀ k, Measurable (τ k) := fun k =>
    SemialgMoments.R.ThmZ.sa_measurable_vec (hcov.chart k).sa
  have hjm : ∀ k, Measurable (jac (τ k)) := fun k =>
    ContinuousLinearMap.continuous_det.measurable.comp (measurable_fderiv ℝ (τ k))
  -- the chart condition
  have hloc : ∀ k, ∃ κ > 0, ∀ δ : ℝ, 0 < δ → IntegrableOn (fun y =>
      if δ ≤ t (τ k y) ∧ t (τ k y) < κ then |jac (τ k) y| * h (τ k y) else 0) box := by
    intro k
    refine SemialgMoments.R.MassLoc.chart_loc (ρ := ε₀) (T := fun y => t (τ k y))
      (H := fun y => |jac (τ k) y| * h (τ k y)) ?_ ?_ ?_ ?_ ?_ (htm.comp (hτm k))
      ((continuous_abs.measurable.comp (hjm k)).mul (hhm.comp (hτm k))) ?_
    · simpa [Function.comp_def] using (hP k).2 0
    · exact (hP k).1.abs.mul (by simpa [Function.comp_def] using (hP k).2 1)
    · intro y _
      simp only [ht_def]
      split_ifs with h1
      exacts [h1.1.le, le_rfl]
    · intro y _
      simp only [ht_def]
      split_ifs with h1
      exacts [h1.2.le, hε₀.le]
    · intro y _
      exact mul_nonneg (abs_nonneg _) (mul_nonneg (abs_nonneg _) (norm_nonneg _))
    · intro m hm
      obtain ⟨α, β, hα, hαβ, hβm, hint⟩ :=
        slab_generic hk hK hfib (m := min m ε₀) (lt_min hm hε₀) (min_le_right _ _)
      refine ⟨α, β, hα, hαβ, hβm.trans_le (min_le_left _ _), ?_⟩
      have h1 := (integrable_sig_iff _).mp hint
      have h2 := SemialgMoments.R.ThmZ.cover_integrableOn_chart hcov h1 k
      refine h2.congr_fun (fun y hy => ?_) open_box.measurableSet
      have hy' := hcov.maps k hy
      have hβε : β < ε₀ := hβm.trans_le (min_le_right _ _)
      simp only [smul_eq_mul, hJe hy', ht_def, hh_def]
      by_cases hc : α < sig (τ k y) 0 ∧ sig (τ k y) 0 < β
      · have hc' : 0 < sig (τ k y) 0 ∧ sig (τ k y) 0 < ε₀ :=
          ⟨hα.trans hc.1, hc.2.trans hβε⟩
        simp [hc, hc']
      · by_cases hc' : 0 < sig (τ k y) 0 ∧ sig (τ k y) 0 < ε₀
        · simp [hc, hc']
        · have : ¬ (α < 0 ∧ 0 < β) := fun h => by linarith [h.1]
          simp [hc, hc', this]
  choose κk hκk hk using hloc
  obtain ⟨κ₁, hκ₁, hκ₁le⟩ := exists_pos_le_finite κk hκk
  set κ := min κ₁ (min ε₀ 1) with hκ_def
  have hκ : 0 < κ := lt_min hκ₁ (lt_min hε₀ one_pos)
  have hκε : κ ≤ ε₀ := (min_le_right _ _).trans (min_le_left _ _)
  refine ⟨κ, hκ, (min_le_right _ _).trans (min_le_right _ _), fun δ hδ => ?_⟩
  set f : BoxSpace (q + 1) → ℝ := fun z =>
    |J z| * (if δ ≤ sig z 0 ∧ sig z 0 < κ then ‖K (sig z)‖ else 0) with hf_def
  have hfm : Measurable f :=
    (continuous_abs.measurable.comp hJm).mul (Measurable.ite ((measurableSet_le measurable_const
      ((measurable_pi_apply 0).comp hsm)).inter (measurableSet_lt
      ((measurable_pi_apply 0).comp hsm) measurable_const)) (hKm.comp hsm).norm measurable_const)
  have hpiece : ∀ k, IntegrableOn (fun y => |jac (τ k) y| * f (τ k y)) box := by
    intro k
    refine Integrable.mono' (hk k δ hδ).norm
      (((continuous_abs.measurable.comp (hjm k)).mul (hfm.comp (hτm k))).aestronglyMeasurable) ?_
    filter_upwards with y
    have hnn : 0 ≤ |jac (τ k) y| * f (τ k y) := mul_nonneg (abs_nonneg _)
      (mul_nonneg (abs_nonneg _) (by split_ifs <;> simp))
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    by_cases hc : δ ≤ sig (τ k y) 0 ∧ sig (τ k y) 0 < κ
    · have hc' : 0 < sig (τ k y) 0 ∧ sig (τ k y) 0 < ε₀ :=
        ⟨hδ.trans_le hc.1, hc.2.trans_le hκε⟩
      have ht' : t (τ k y) = sig (τ k y) 0 := by simp only [ht_def, hc', and_self, ite_true]
      have hc'' : δ ≤ t (τ k y) ∧ t (τ k y) < κk k :=
        ⟨ht' ▸ hc.1, ht' ▸ (hc.2.trans_le ((min_le_left _ _).trans (hκ₁le k)))⟩
      simp only [hf_def, hc, and_self, ite_true, hc'', hh_def]
      exact le_abs_self _
    · simp only [hf_def, hc, ite_false, mul_zero]
      exact norm_nonneg _
  have hbox := SemialgMoments.R.TameMassProof.integrableOn_box_of_charts hcov hpiece
  rw [integrable_sig_iff]
  refine hbox.congr_fun (fun y hy => ?_) open_box.measurableSet
  simp only [smul_eq_mul, hJe hy, hf_def]

/-! ## Step 3: the mass bound -/

/-- **Lemma growth (3).** Every presentation satisfies the mass bound. -/
theorem massBound_of_paramRepK {k : Set ℝ} (hk : k.Countable) {K : (Fin (q + 1) → ℝ) → ℂ}
    {P : ℝ → ℂ} (hR : ParamRepK k q K P) : MassBound K := by
  classical
  obtain ⟨ε₀, hε₀, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hR.ev
  obtain ⟨κ, hκ, hκ1, hloc⟩ := locInt hk hR.sa (show 0 < ε₀ from hε₀) fun r hr => (hsub hr).1
  set F₀ : (Fin (q + 1) → ℝ) → ℂ := fun u =>
    if 0 < u 0 ∧ u 0 < κ then ((u 0 : ℝ) : ℂ) else 0 with hF₀
  set g₀ : (Fin (q + 1) → ℝ) → ℂ := fun u => if 0 < u 0 ∧ u 0 < κ then K u else 0 with hg₀
  have hKu := hR.sa.to_univ
  have hKm : Measurable K := SemialgMoments.R.ThmZ.sa_measurable_complex hKu
  have hF : SA univ F₀ := by simp only [hF₀]; sadef
  have hg : SA univ g₀ := by simp only [hg₀]; sadef
  have hFm := SemialgMoments.R.ThmZ.sa_measurable_complex hF
  have hgm := SemialgMoments.R.ThmZ.sa_measurable_complex hg
  have hnF : ∀ u, 0 < u 0 ∧ u 0 < κ → ‖F₀ u‖ = u 0 := fun u hu => by
    simp only [hF₀, hu, and_self, ite_true, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hu.1]
  obtain ⟨w₀, hw₀, hint⟩ := SemialgMoments.R.tameMass (q + 1) F₀ g₀ κ hF hg hFm hgm
    (fun u hu => by
      by_cases hc : 0 < u 0 ∧ u 0 < κ
      · rw [hnF u hc]; exact hc.2.le
      · simp [hg₀, hc] at hu)
    (fun r hr => by
      refine Integrable.mono' (hloc r hr).integrableOn hgm.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem (measurableSet_le measurable_const hFm.norm)] with u hu
      by_cases hc : 0 < u 0 ∧ u 0 < κ
      · have hru : r ≤ u 0 := by rw [← hnF u hc]; exact hu
        simp [hg₀, hc, hru]
      · have : ‖F₀ u‖ = 0 := by simp [hF₀, hc]
        have hu' : r ≤ ‖F₀ u‖ := hu
        rw [this] at hu'
        linarith)
  refine ⟨⌈w₀⌉₊, κ, hκ, Integrable.mono' hint ?_ ?_⟩
  · exact (Measurable.ite ((measurableSet_lt measurable_const (measurable_pi_apply 0)).inter
      (measurableSet_lt (measurable_pi_apply 0) measurable_const))
      (((measurable_pi_apply 0).pow_const _).mul hKm.norm) measurable_const).aestronglyMeasurable
  · filter_upwards with u
    by_cases hc : 0 < u 0 ∧ u 0 < κ
    · simp only [hc, and_self, ite_true, hnF u hc, hg₀]
      have hu1 : u 0 ≤ 1 := hc.2.le.trans hκ1
      have hpow : u 0 ^ ⌈w₀⌉₊ ≤ u 0 ^ (w₀ - 1) := by
        rw [← Real.rpow_natCast]
        refine Real.rpow_le_rpow_of_exponent_ge hc.1 hu1 ?_
        have := Nat.le_ceil w₀
        linarith
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg hc.1.le _) (norm_nonneg _))]
      exact mul_le_mul_of_nonneg_right hpow (norm_nonneg _)
    · simp only [hc, ite_false, norm_zero]
      exact mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (norm_nonneg _)

theorem massBound_of_paramRep {K : (Fin (q + 1) → ℝ) → ℂ} {P : ℝ → ℂ} (hR : ParamRep q K P) :
    MassBound K := massBound_of_paramRepK countable_empty hR

/-- **Lemma growth (3) in every dimension.** -/
theorem massHyp_all : ∀ q, MassHyp q := fun _ _ _ hR => massBound_of_paramRep hR

end SemialgMoments.MassHypAll

end
