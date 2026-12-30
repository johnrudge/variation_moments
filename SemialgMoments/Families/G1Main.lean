module

public import SemialgMoments.Families.G1Sig
public import SemialgMoments.Families.G1Exps
public import SemialgMoments.Families.SAFinite

/-!
# Lemma growth (1) in general

`eCont_of_paramRepK`: the germ of a parameter integral `P(r) = ∫ K(r,x) dx` is continuous at every
small `r` outside a finite set. Hence (`growth_one`) every presentation agrees near `0+` with a
Nilsson function, with no continuity hypothesis.

The proof transports to the cube by `sig`, rectilinearises the cut-off parameter, the density, the
Jacobian of `sig` and the real and imaginary parts of `K∘sig`, and treats each chart with
`ChartData.chart_eCont`. The set not covered by the charts is null and semialgebraic, so only
finitely many of its fibres have positive measure.
-/

@[expose] public section
noncomputable section

open Set Filter Topology MeasureTheory
open OAI.NumberTheory.Transcendence Geo
open OAI.NumberTheory.Transcendence.Rect (BoxSpace box tile mem_box box_tile open_box laur
  laur_pos jac MapBox)
open Problem26.ThmZ (sig sig_image sig_injOn sig_differentiableAt integrable_sig_iff)

namespace SemialgMoments.Growth1Gen

open SemialgMoments.ArithVar

variable {q : ℕ}

theorem sa_biUnion {N : ℕ} {ι : Type} (s : Finset ι) {S : ι → Set (Fin N → ℝ)}
    (h : ∀ k ∈ s, SA univ fun z => z ∈ S k) : SA univ fun z => z ∈ ⋃ k ∈ s, S k := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (show SA univ fun _ : Fin N → ℝ => False by sadef)
  | @insert i s hi ih =>
    simp only [Finset.forall_mem_insert] at h
    have h1 := h.1
    have h2 := ih h.2
    simp only [Finset.mem_insert, iUnion_iUnion_eq_or_left, mem_union]
    sadef

/-- The fibre integral over one chart image. -/
def chartInt (K : (Fin (q + 1) → ℝ) → ℂ) (Sg : (Fin (q + 1) → ℝ) → (Fin (q + 1) → ℝ)) (r : ℝ) :
    ℂ := ∫ x in {x | Fin.cons r x ∈ Sg '' box}, K (Fin.cons r x)

/-- **Continuity off a finite set.** -/
theorem eCont_of_paramRepK {k : Set ℝ} (hk : k.Countable) {K : (Fin (q + 1) → ℝ) → ℂ}
    {P : ℝ → ℂ} (hR : ParamRepK k q K P) : ECont P := by
  classical
  have : SA.QE := SA.QE.assembled
  obtain ⟨ε₀, hε₀, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hR.ev
  have hε₀ : 0 < ε₀ := hε₀
  have hfib : ∀ r ∈ Ioo 0 ε₀, Integrable (fib K r) := fun r hr => (hsub hr).1
  obtain ⟨J, hJ, hJe⟩ := SemialgMoments.R.ThmZ.jac_sig_sa (N := q + 1)
  have hs := SemialgMoments.R.ThmZ.sa_sig (N := q + 1)
  have hKu := hR.sa.to_univ
  set t : BoxSpace (q + 1) → ℝ := fun y =>
    if 0 < sig y 0 ∧ sig y 0 < ε₀ then sig y 0 else 0 with ht_def
  set h : BoxSpace (q + 1) → ℝ := fun y => |J y| * ‖K (sig y)‖ with hh_def
  set re : BoxSpace (q + 1) → ℝ := fun y => (K (sig y)).re with hre_def
  set im : BoxSpace (q + 1) → ℝ := fun y => (K (sig y)).im with him_def
  have hts : SA univ t := by simp only [ht_def]; sadef
  have hhs : SA univ h := by simp only [hh_def]; sadef
  have hJs : SA univ J := hJ.to_univ
  have hres : SA univ re := by simp only [hre_def]; sadef
  have hims : SA univ im := by simp only [him_def]; sadef
  obtain ⟨ι, _, τ, hcov, hP⟩ := SemialgMoments.R.Rect.complete (q + 1) ![t, h, J, re, im] (by
    intro i
    fin_cases i
    · simpa using hts
    · simpa using hhs
    · simpa using hJs
    · simpa using hres
    · simpa using hims)
  have := Fintype.ofFinite ι
  have hPt : ∀ c, SemialgMoments.R.Rect.Ready (fun y => t (τ c y)) := fun c => by
    simpa [Function.comp_def] using (hP c).2 0
  have hPh : ∀ c, SemialgMoments.R.Rect.Ready (fun y => h (τ c y)) := fun c => by
    simpa [Function.comp_def] using (hP c).2 1
  have hPJ : ∀ c, SemialgMoments.R.Rect.Ready (fun y => J (τ c y)) := fun c => by
    simpa [Function.comp_def] using (hP c).2 2
  have hPre : ∀ c, SemialgMoments.R.Rect.Ready (fun y => re (τ c y)) := fun c => by
    simpa [Function.comp_def] using (hP c).2 3
  have hPim : ∀ c, SemialgMoments.R.Rect.Ready (fun y => im (τ c y)) := fun c => by
    simpa [Function.comp_def] using (hP c).2 4
  set Sg : ι → (Fin (q + 1) → ℝ) → (Fin (q + 1) → ℝ) := fun c y => sig (τ c y) with hSg_def
  -- facts about one chart
  have hSi : ∀ c, InjOn (Sg c) box := fun c y hy y' hy' e =>
    (hcov.chart c).inj hy hy' (sig_injOn (hcov.maps c hy) (hcov.maps c hy') e)
  have hSd : ∀ c, ∀ y ∈ box, DifferentiableAt ℝ (Sg c) y := fun c y hy =>
    (sig_differentiableAt (hcov.maps c hy)).comp y ((hcov.chart c).deriv hy)
  have hdet : ∀ c, ∀ y ∈ box, (fderiv ℝ (Sg c) y).det = J (τ c y) * jac (τ c) y := by
    intro c y hy
    have hc : fderiv ℝ (Sg c) y = (fderiv ℝ sig (τ c y)).comp (fderiv ℝ (τ c) y) :=
      fderiv_comp y (sig_differentiableAt (hcov.maps c hy)) ((hcov.chart c).deriv hy)
    rw [hc, ← hJe (hcov.maps c hy)]
    exact LinearMap.det_comp _ _
  have hdet0 : ∀ c, ∀ y ∈ box, (fderiv ℝ (Sg c) y).det ≠ 0 := by
    intro c y hy
    rw [hdet c y hy, ← hJe (hcov.maps c hy)]
    exact mul_ne_zero (jac_sig_ne (hcov.maps c hy)) ((hcov.chart c).ne y hy)
  have hSsa : ∀ c, SA univ (Sg c) := fun c => hs.to_univ.comp (hcov.chart c).sa
  have hSφ : ∀ c, ∀ y ∈ box, (Sg c y 0 ∈ Ioo 0 ε₀ ∨ t (τ c y) ∈ Ioo 0 ε₀) →
      Sg c y 0 = t (τ c y) := by
    intro c y _ hor
    show sig (τ c y) 0 = if 0 < sig (τ c y) 0 ∧ sig (τ c y) 0 < ε₀ then sig (τ c y) 0 else 0
    rcases hor with h1 | h1
    · rw [ite_eq_left (show 0 < sig (τ c y) 0 ∧ sig (τ c y) 0 < ε₀ from h1)]
    · change (if 0 < sig (τ c y) 0 ∧ sig (τ c y) 0 < ε₀ then sig (τ c y) 0 else 0) ∈ Ioo 0 ε₀
        at h1
      split_ifs at h1 ⊢ with h2
      · rfl
      · exact absurd h1.1 (lt_irrefl 0)
  have hFn : ∀ c, ∀ y ∈ box, ‖((|(fderiv ℝ (Sg c) y).det| : ℝ) : ℂ) * K (Sg c y)‖ =
      |jac (τ c) y| * h (τ c y) := by
    intro c y hy
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_abs, hdet c y hy, abs_mul]
    show _ = |jac (τ c) y| * (|J (τ c y)| * ‖K (sig (τ c y))‖)
    ring
  have hFc : ∀ c, ContinuousOn
      (fun y => ((|(fderiv ℝ (Sg c) y).det| : ℝ) : ℂ) * K (Sg c y)) box := by
    intro c
    have h1 : ContinuousOn (fun y => ((|J (τ c y)| * |jac (τ c) y| : ℝ) : ℂ) *
        ((re (τ c y) : ℂ) + (im (τ c y) : ℂ) * Complex.I)) box := by
      have hJc := (hPJ c).smooth.continuousOn
      have hjc := (hP c).1.smooth.continuousOn
      have hrc := (hPre c).smooth.continuousOn
      have hic := (hPim c).smooth.continuousOn
      refine ContinuousOn.mul ?_ ?_
      · exact Complex.continuous_ofReal.comp_continuousOn (hJc.abs.mul hjc.abs)
      · exact (Complex.continuous_ofReal.comp_continuousOn hrc).add
          ((Complex.continuous_ofReal.comp_continuousOn hic).mul continuousOn_const)
    refine h1.congr fun y hy => ?_
    show ((|(fderiv ℝ (Sg c) y).det| : ℝ) : ℂ) * K (Sg c y) = _
    rw [hdet c y hy, abs_mul]
    congr 1
    exact (Complex.re_add_im _).symm
  -- the chart integrals are `ECont`
  have hchart : ∀ c, ECont (chartInt K (Sg c)) := by
    intro c
    rcases (hP c).1.abs.mul (hPh c) with hH0 | ⟨b, v, hv, hvn, hHv⟩
    · -- the density vanishes on the chart
      have hK0 : ∀ y ∈ box, K (Sg c y) = 0 := by
        intro y hy
        have h1 := hFn c y hy
        rw [show |jac (τ c) y| * h (τ c y) = 0 from hH0 y hy, norm_mul, Complex.norm_real,
          Real.norm_eq_abs, abs_abs] at h1
        have h2 : |(fderiv ℝ (Sg c) y).det| ≠ 0 := abs_ne_zero.2 (hdet0 c y hy)
        exact norm_eq_zero.1 ((mul_eq_zero.1 h1).resolve_left h2)
      refine ECont.zero.congr one_pos finite_empty fun r _ _ => ?_
      refine (setIntegral_eq_zero_of_forall_eq_zero fun x hx => ?_).symm
      obtain ⟨y, hy, e⟩ := hx
      rw [← e]; exact hK0 y hy
    rcases hPt c with hT0 | ⟨a, u, hu, hun, hTu⟩
    · -- the chart lies over `r ∉ (0, ε₀)`
      refine ECont.zero.congr hε₀ finite_empty fun r hr _ => ?_
      refine (setIntegral_eq_zero_of_forall_eq_zero fun x hx => ?_).symm
      obtain ⟨y, hy, e⟩ := hx
      have h0 : Sg c y 0 = r := by rw [e, Fin.cons_zero]
      have := hSφ c y hy (Or.inl (h0 ▸ hr))
      rw [h0, show t (τ c y) = 0 from hT0 y hy] at this
      exact absurd this hr.1.ne'
    have hT0' : ∀ y ∈ box, 0 ≤ t (τ c y) := fun y _ => by
      simp only [ht_def]; split_ifs with h1
      exacts [h1.1.le, le_rfl]
    have ha : 0 ≤ a := by
      by_contra hd
      exact ((show SemialgMoments.R.Rect.Order a (fun y => t (τ c y)) from
        ⟨u, hu, hun, hTu⟩).pole hd).unbdd ε₀ fun y hy => by
          rw [abs_of_nonneg (hT0' y hy)]
          simp only [ht_def]; split_ifs with h1
          exacts [h1.2.le, hε₀.le]
    by_cases hA : ∀ i, a i = 0
    · -- the chart lies over `r ≥ κ_u`
      obtain ⟨κu, hκu, hlu⟩ := hu.lower hun
      refine ECont.zero.congr (lt_min hε₀ hκu) finite_empty fun r hr _ => ?_
      refine (setIntegral_eq_zero_of_forall_eq_zero fun x hx => ?_).symm
      obtain ⟨y, hy, e⟩ := hx
      have h0 : Sg c y 0 = r := by rw [e, Fin.cons_zero]
      have hrε : r ∈ Ioo 0 ε₀ := ⟨hr.1, hr.2.trans_le (min_le_left _ _)⟩
      have h1 := hSφ c y hy (Or.inl (h0 ▸ hrε))
      rw [h0, show t (τ c y) = laur a y * u y from hTu y hy] at h1
      have hl : laur a y = 1 := by simp [laur, hA]
      rw [hl, one_mul] at h1
      have h2 := hlu y (box_tile hy)
      rw [← h1, abs_of_pos hr.1] at h2
      linarith [hr.2.trans_le (min_le_right _ _)]
    push Not at hA
    obtain ⟨j, hj⟩ := hA
    -- the exponents of the density
    have hgen : ∀ m : ℝ, 0 < m → ∃ α β : ℝ, 0 < α ∧ α < β ∧ β < m ∧
        IntegrableOn (fun y => if α < t (τ c y) ∧ t (τ c y) < β then
          |jac (τ c) y| * h (τ c y) else 0) box := by
      intro m hm
      obtain ⟨α, β, hα, hαβ, hβm, hint⟩ :=
        MassHypAll.slab_generic hk hR.sa hfib (m := min m ε₀) (lt_min hm hε₀)
          (min_le_right _ _)
      refine ⟨α, β, hα, hαβ, hβm.trans_le (min_le_left _ _), ?_⟩
      have h1 := (integrable_sig_iff _).mp hint
      have h2 := SemialgMoments.R.ThmZ.cover_integrableOn_chart hcov h1 c
      refine h2.congr_fun (fun y hy => ?_) open_box.measurableSet
      have hy' := hcov.maps c hy
      have hβε : β < ε₀ := hβm.trans_le (min_le_right _ _)
      simp only [smul_eq_mul, hJe hy', ht_def, hh_def]
      by_cases hc : α < sig (τ c y) 0 ∧ sig (τ c y) 0 < β
      · have hc' : 0 < sig (τ c y) 0 ∧ sig (τ c y) 0 < ε₀ :=
          ⟨hα.trans hc.1, hc.2.trans hβε⟩
        simp [hc, hc']
      · by_cases hc' : 0 < sig (τ c y) 0 ∧ sig (τ c y) 0 < ε₀
        · simp [hc, hc']
        · have : ¬ (α < 0 ∧ 0 < β) := fun h => by linarith [h.1]
          simp [hc, hc', this]
    have hb := SemialgMoments.R.MassLoc.exps_ok hu hun hTu hv hvn hHv ha hT0'
      (fun y _ => mul_nonneg (abs_nonneg _) (mul_nonneg (abs_nonneg _) (norm_nonneg _)))
      hgen hj
    have d : ChartData q K ε₀ (Sg c) (fun y => t (τ c y)) (fun y => |jac (τ c) y| * h (τ c y)) :=
      { a := a, b := b, u := u, v := v, hu := hu, hun := hun, hv := hv, ha := ha,
        hA := ⟨j, hj⟩, hb := hb, hφ := hTu, hφ0 := hT0', hH := hHv,
        hφsa := hts.comp (hcov.chart c).sa, hSi := hSi c, hSd := hSd c, hSφ := hSφ c,
        hFc := hFc c, hFn := hFn c }
    exact d.chart_eCont hε₀ (fun r hr => hfib r hr) (hSsa c)
  -- the set not covered by the charts
  set Unc : Set (Fin (q + 1) → ℝ) := (⋃ c ∈ (Finset.univ : Finset ι), Sg c '' box)ᶜ
  have hUsa : SA univ fun z => z ∈ Unc := by
    have := sa_biUnion (Finset.univ : Finset ι) fun c _ =>
      sa_image (hSsa c) (SemialgMoments.VolTame.sa_box (k := univ) (n := q + 1))
    simp only [Unc, mem_compl_iff]
    sadef
  set V : Set (BoxSpace (q + 1)) := box \ ⋃ c ∈ (Finset.univ : Finset ι), τ c '' box
  have hVsa : SA univ fun y => y ∈ V := by
    have h1 := sa_biUnion (Finset.univ : Finset ι) fun c _ =>
      sa_image (hcov.chart c).sa (SemialgMoments.VolTame.sa_box (k := univ) (n := q + 1))
    have h2 := SemialgMoments.VolTame.sa_box (k := univ) (n := q + 1)
    simp only [V, Set.mem_sdiff]
    sadef
  have hV0 : volume V = 0 := by
    refine SemialgMoments.VolTame.volume_zero_of_sa hVsa ?_
    refine eq_empty_iff_forall_notMem.2 fun y hy => ?_
    obtain ⟨U, hUV, hUo, hyU⟩ := mem_interior.1 hy
    have hyb : y ∈ (box : Set (BoxSpace (q + 1))) := (hUV hyU).1
    obtain ⟨z, hzU, hz⟩ := mem_closure_iff.1 (hcov.dense hyb) U hUo hyU
    obtain ⟨c, hc⟩ := mem_iUnion.1 hz
    obtain ⟨w, hw, rfl⟩ := hc
    exact (hUV hzU).2 (mem_biUnion (Finset.mem_univ c) ⟨w, hw, rfl⟩)
  have hUnc0 : volume Unc = 0 := by
    refine measure_mono_null (t := sig '' V) ?_
      (addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
        (fun y hy => (sig_differentiableAt hy.1).differentiableWithinAt) hV0)
    intro z hz
    have : z ∈ sig '' (box : Set (BoxSpace (q + 1))) := by rw [sig_image]; exact mem_univ z
    obtain ⟨w, hw, rfl⟩ := this
    refine ⟨w, ⟨hw, fun hw' => ?_⟩, rfl⟩
    obtain ⟨c, -, y, hy, e⟩ := mem_iUnion₂.1 hw'
    exact hz (mem_biUnion (Finset.mem_univ c) ⟨y, hy, by simp only [hSg_def, e]⟩)
  have hE := fat_finite hUsa hUnc0
  -- assembly
  refine (ECont.sum Finset.univ fun c _ => hchart c).congr hε₀ hE fun r hr hrE => ?_
  have hrE' : volume (fibre Unc r) = 0 := by_contra fun h => hrE h
  rw [(hsub hr).2]
  have hmeas : ∀ c ∈ (Finset.univ : Finset ι),
      MeasurableSet {x : Fin q → ℝ | Fin.cons r x ∈ Sg c '' box} := fun c _ =>
    measurableSet_fibre_image (hSsa c) (SemialgMoments.VolTame.sa_box (k := univ)) r
  have hdisj : Set.Pairwise ((Finset.univ : Finset ι) : Set ι)
      (Function.onFun Disjoint fun c => {x : Fin q → ℝ | Fin.cons r x ∈ Sg c '' box}) := by
    intro c _ c' _ hcc
    refine Set.disjoint_left.2 fun x ⟨y, hy, e⟩ ⟨y', hy', e'⟩ => hcc ?_
    have : τ c y = τ c' y' :=
      sig_injOn (hcov.maps c hy) (hcov.maps c' hy') (e.trans e'.symm)
    exact hcov.sep c c' hy hy' this
  have hint : ∀ c ∈ (Finset.univ : Finset ι),
      IntegrableOn (fun x => K (Fin.cons r x)) {x : Fin q → ℝ | Fin.cons r x ∈ Sg c '' box} :=
    fun c _ => (hfib r hr).integrableOn
  simp only [chartInt]
  rw [← integral_biUnion_finset Finset.univ hmeas hdisj hint,
    show (∫ x, fib K r x) = ∫ x in univ, K (Fin.cons r x) from setIntegral_univ.symm]
  refine setIntegral_congr_set (ae_eq_set.2 ⟨?_, ?_⟩)
  · refine measure_mono_null (fun x hx => ?_) measure_empty
    obtain ⟨hx1, hx2⟩ := hx
    obtain ⟨c, -, hc⟩ := mem_iUnion₂.1 hx1
    exact absurd (mem_univ x) hx2
  · refine measure_mono_null (fun x hx => ?_) hrE'
    obtain ⟨-, hx2⟩ := hx
    simp only [fibre, Unc, mem_ofPred_eq, mem_compl_iff]
    intro h'
    obtain ⟨c, hc, hz⟩ := mem_iUnion₂.1 h'
    exact hx2 (mem_iUnion₂.2 ⟨c, hc, hz⟩)

/-- **Lemma growth (1).** Every presentation agrees near `0+` with a Nilsson function. -/
theorem growth_one {k : Set ℝ} {K : (Fin (q + 1) → ℝ) → ℂ} {P : ℝ → ℂ}
    (hR : ParamRepK k q K P) : NilGerm P := by
  obtain ⟨s, hs, -, hsK⟩ := SAFinite.exists_finite_complex hR.sa
  have hR' : ParamRepK s q K P := ⟨hsK, hR.ev⟩
  exact growth_one_of_eCont hR (eCont_of_paramRepK hs.countable hR')

end SemialgMoments.Growth1Gen

end
