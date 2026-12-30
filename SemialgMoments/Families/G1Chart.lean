module

public import SemialgMoments.Families.G1Deriv

/-!
# One chart

For a chart on which the parameter is `φ = y^a u` with `a ≥ 0`, `a ≠ 0`, and the density is
`H = y^b v` with `b_i ≥ 0` whenever `a_i = 0`, the fibre integral of `K` over the chart image is
continuous at every small `r` outside a finite set (`chart_eCont`).

The cube is cut into the regions `R_j = {y_j < δ, y_i > δ for i ∈ supp a, i < j}` (`j ∈ supp a`),
the region `{y_i > δ for all i ∈ supp a}`, which lies over `r ≥ δ^{|a|} κ_u`, and the null
hyperplanes `y_i = δ`. On `R_j` we have `∂_jφ > 0` (`G1Deriv`), and `region_eCont` applies.
-/

@[expose] public section
noncomputable section

open Set Filter Topology MeasureTheory
open OAI.NumberTheory.Transcendence Geo
open OAI.NumberTheory.Transcendence.Rect (BoxSpace box tile mem_box box_tile open_box laur
  laur_pos compact_tile)
open scoped ContDiff

namespace SemialgMoments.Growth1Gen

variable {M : ℕ}

/-- Lower ends of the region `R_j`. -/
def rlo (a : Fin (M + 1) → ℤ) (δ : ℝ) (j : Fin (M + 1)) : Fin (M + 1) → ℝ :=
  fun i => if a i ≠ 0 ∧ i < j then δ else 0

/-- Upper ends of the region `R_j`. -/
def rhi (δ : ℝ) (j : Fin (M + 1)) : Fin (M + 1) → ℝ := fun i => if i = j then δ else 1

theorem mem_rregion {a : Fin (M + 1) → ℤ} {δ : ℝ} {j : Fin (M + 1)} {y : Fin (M + 1) → ℝ} :
    y ∈ region (rlo a δ j) (rhi δ j) ↔ ∀ i, (if a i ≠ 0 ∧ i < j then δ else 0) < y i ∧
      y i < (if i = j then δ else 1) := by
  simp [region, rlo, rhi, Set.mem_pi]

theorem rregion_sub_box {a : Fin (M + 1) → ℤ} {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (j : Fin (M + 1)) : region (rlo a δ j) (rhi δ j) ⊆ box := by
  intro y hy
  rw [mem_rregion] at hy
  rw [mem_box]
  intro i
  obtain ⟨h1, h2⟩ := hy i
  constructor
  · split_ifs at h1 <;> linarith
  · split_ifs at h2 <;> linarith

theorem zpow_le_max {y m : ℝ} (hm : 0 < m) (hy : m ≤ y) (hy1 : y ≤ 1) (e : ℤ) :
    y ^ e ≤ max 1 (m ^ e) := by
  have := SemialgMoments.R.MassLoc.rpow_le_max (c := (e : ℝ)) hm hy hy1
  simpa only [Real.rpow_intCast] using this

/-- The hypotheses on one chart. -/
structure ChartData (M : ℕ) (K : (Fin (M + 1) → ℝ) → ℂ) (ε₀ : ℝ)
    (Sg : (Fin (M + 1) → ℝ) → (Fin (M + 1) → ℝ)) (φ H : BoxSpace (M + 1) → ℝ) where
  a : Fin (M + 1) → ℤ
  b : Fin (M + 1) → ℤ
  u : BoxSpace (M + 1) → ℝ
  v : BoxSpace (M + 1) → ℝ
  hu : SemialgMoments.R.Rect.Gate u
  hun : ∀ y ∈ tile, u y ≠ 0
  hv : SemialgMoments.R.Rect.Gate v
  ha : 0 ≤ a
  hA : ∃ j, a j ≠ 0
  hb : ∀ i, a i = 0 → 0 ≤ b i
  hφ : ∀ y ∈ box, φ y = laur a y * u y
  hφ0 : ∀ y ∈ box, 0 ≤ φ y
  hH : ∀ y ∈ box, H y = laur b y * v y
  hφsa : SA univ φ
  hSi : InjOn Sg box
  hSd : ∀ y ∈ box, DifferentiableAt ℝ Sg y
  hSφ : ∀ y ∈ box, (Sg y 0 ∈ Ioo 0 ε₀ ∨ φ y ∈ Ioo 0 ε₀) → Sg y 0 = φ y
  hFc : ContinuousOn (fun y => ((|(fderiv ℝ Sg y).det| : ℝ) : ℂ) * K (Sg y)) box
  hFn : ∀ y ∈ box, ‖((|(fderiv ℝ Sg y).det| : ℝ) : ℂ) * K (Sg y)‖ = H y

namespace ChartData

variable {K : (Fin (M + 1) → ℝ) → ℂ} {ε₀ : ℝ} {Sg : (Fin (M + 1) → ℝ) → (Fin (M + 1) → ℝ)}
  {φ H : BoxSpace (M + 1) → ℝ}

/-- `φ` agrees with the smooth function `y^a u` near every point of the cube. -/
theorem psi_smooth (d : ChartData M K ε₀ Sg φ H) :
    ContDiffOn ℝ ω (fun y => laur d.a y * d.u y) tile :=
  ((SemialgMoments.R.Rect.laur_gate d.ha).mul d.hu).smooth

theorem fderiv_eq (d : ChartData M K ε₀ Sg φ H) {y : BoxSpace (M + 1)} (hy : y ∈ box) :
    fderiv ℝ φ y = fderiv ℝ (fun y => laur d.a y * d.u y) y := by
  refine Filter.EventuallyEq.fderiv_eq ?_
  filter_upwards [open_box.mem_nhds hy] with z hz
  exact d.hφ z hz

/-- The constants of a chart. -/
theorem consts (d : ChartData M K ε₀ Sg φ H) :
    ∃ κu > 0, ∃ U ≥ 1, ∃ L : NNReal, (∀ y ∈ box, κu ≤ d.u y ∧ d.u y ≤ U) ∧
      LipschitzOnWith L d.u tile := by
  obtain ⟨κu, hκu, hlu⟩ := d.hu.lower d.hun
  obtain ⟨Cu, hCu⟩ := d.hu.bdd
  obtain ⟨L, hL⟩ := d.hu.smooth.exists_lipschitzOnWith (by simp)
    SemialgMoments.R.MassLoc.convex_tile compact_tile
  refine ⟨κu, hκu, max Cu 1, le_max_right _ _, L, fun y hy => ?_, hL⟩
  have hφ0 := d.hφ0 y hy
  rw [d.hφ y hy] at hφ0
  have hu0 : 0 ≤ d.u y := nonneg_of_mul_nonneg_right (by linarith) (laur_pos d.a hy)
  have := hlu y (box_tile hy)
  rw [abs_of_nonneg hu0] at this
  exact ⟨this, (le_abs_self _).trans ((hCu y (box_tile hy)).trans (le_max_left _ _))⟩

/-- **One region of one chart.** -/
theorem region_ok (d : ChartData M K ε₀ Sg φ H) (hε₀ : 0 < ε₀) {κu U : ℝ} (hκu : 0 < κu)
    (hU : 1 ≤ U) {L : NNReal} (hb : ∀ y ∈ box, κu ≤ d.u y ∧ d.u y ≤ U)
    (hL : LipschitzOnWith L d.u tile) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hδL : δ * L ≤ κu / 2) {j : Fin (M + 1)} (hj : d.a j ≠ 0) :
    ECont fun r => ∫ x in {x | Fin.cons r x ∈ Sg '' region (rlo d.a δ j) (rhi δ j)},
      K (Fin.cons r x) := by
  set R := region (rlo d.a δ j) (rhi δ j)
  have hRb : R ⊆ box := rregion_sub_box hδ0 hδ1 j
  have hRt : R ⊆ tile := hRb.trans box_tile
  have hj1 : 1 ≤ d.a j := by have := d.ha j; simp only [Pi.zero_apply] at this; omega
  have hψ := d.psi_smooth
  have hφc : ContDiffOn ℝ 1 φ R :=
    ((hψ.mono hRt).of_le (by simp)).congr fun y hy => d.hφ y (hRb hy)
  have hyj : ∀ y ∈ R, y j < δ := fun y hy => by
    have := ((mem_rregion.1 hy) j).2
    simpa using this
  have hlow : ∀ y ∈ R, κu / 2 * (y j ^ (d.a j - 1) * ∏ i ∈ Finset.univ.erase j, y i ^ d.a i) ≤
      fderiv ℝ φ y (Pi.single j 1) := by
    intro y hy
    rw [d.fderiv_eq (hRb hy)]
    refine deriv_lower d.ha (d.hu.smooth.of_le (by simp)) hL hj1 (hRb hy) (hb y (hRb hy)).1 ?_
    calc y j * L ≤ δ * L := mul_le_mul_of_nonneg_right (hyj y hy).le L.coe_nonneg
      _ ≤ κu / 2 := hδL
  have hprod_pos : ∀ y ∈ R, 0 < y j ^ (d.a j - 1) * ∏ i ∈ Finset.univ.erase j, y i ^ d.a i :=
    fun y hy => mul_pos (zpow_pos ((mem_box.1 (hRb hy)) j).1 _)
      (Finset.prod_pos fun i _ => zpow_pos ((mem_box.1 (hRb hy)) i).1 _)
  have hpos : ∀ y ∈ R, 0 < fderiv ℝ φ y (Pi.single j 1) := fun y hy =>
    lt_of_lt_of_le (mul_pos (by linarith) (hprod_pos y hy)) (hlow y hy)
  have hφ' : ContinuousOn (fun y => fderiv ℝ φ y (Pi.single j 1)) R := by
    have h1 := ((hψ.mono hRt).continuousOn_fderiv_of_isOpen (isOpen_region _ _) (by simp))
    have h2 := (ContinuousLinearMap.apply ℝ ℝ (Pi.single j (1 : ℝ))).continuous.comp_continuousOn h1
    refine h2.congr fun y hy => ?_
    simp [d.fderiv_eq (hRb hy)]
  refine region_eCont hφc hpos d.hφsa (d.hSi.mono hRb) (fun y hy => d.hSd y (hRb hy)) hε₀
    (fun y hy => d.hSφ y (hRb hy)) K (d.hFc.mono hRb) hφ' ?_
  -- the bounds on `{φ ≥ r₁}`
  intro r₁ hr₁
  set m := min 1 (r₁ / U)
  have hm : 0 < m := lt_min one_pos (div_pos hr₁ (by linarith))
  have hm1 : m ≤ 1 := min_le_left _ _
  obtain ⟨Cv, hCv⟩ := d.hv.bdd
  refine ⟨max Cv 0 * ∏ i, max 1 (m ^ d.b i),
    κu / 2 * (m ^ (d.a j - 1) * ∏ i ∈ Finset.univ.erase j, m ^ d.a i),
    mul_nonneg (le_max_right _ _) (Finset.prod_nonneg fun _ _ => zero_le_one.trans
      (le_max_left _ _)),
    mul_pos (by linarith) (mul_pos (zpow_pos hm _) (Finset.prod_pos fun _ _ => zpow_pos hm _)),
    fun y hy hφy => ?_⟩
  have hyb := hRb hy
  have hy1 : ∀ i, y i ≤ 1 := fun i => ((mem_box.1 hyb) i).2.le
  have hy0 : ∀ i, 0 < y i := fun i => ((mem_box.1 hyb) i).1
  have hcoord : ∀ i, d.a i ≠ 0 → m ≤ y i := by
    intro i hi
    have hi1 : 1 ≤ d.a i := by have := d.ha i; simp only [Pi.zero_apply] at this; omega
    have h1 := SemialgMoments.R.MassLoc.laur_le_coord d.ha hi1 hyb
    have h2 : r₁ ≤ y i * U := by
      calc r₁ ≤ φ y := hφy
        _ = laur d.a y * d.u y := d.hφ y hyb
        _ ≤ y i * U := mul_le_mul h1 (hb y hyb).2 (hκu.le.trans (hb y hyb).1) (hy0 i).le
    exact (min_le_right _ _).trans ((div_le_iff₀ (by linarith)).2 h2)
  constructor
  · rw [d.hFn y hyb, d.hH y hyb]
    have hlb : laur d.b y ≤ ∏ i, max 1 (m ^ d.b i) := by
      unfold laur
      refine Finset.prod_le_prod₀ (fun i _ => zpow_nonneg (hy0 i).le _) fun i _ => ?_
      by_cases hi : d.a i = 0
      · exact (zpow_le_one₀ (hy0 i) (hy1 i) (d.hb i hi)).trans (le_max_left _ _)
      · exact zpow_le_max hm (hcoord i hi) (hy1 i) _
    have hv' : d.v y ≤ max Cv 0 :=
      (le_abs_self _).trans ((hCv y (box_tile hyb)).trans (le_max_left _ _))
    calc laur d.b y * d.v y ≤ laur d.b y * max Cv 0 :=
          mul_le_mul_of_nonneg_left hv' (laur_pos d.b hyb).le
      _ ≤ (∏ i, max 1 (m ^ d.b i)) * max Cv 0 :=
          mul_le_mul_of_nonneg_right hlb (le_max_right _ _)
      _ = max Cv 0 * ∏ i, max 1 (m ^ d.b i) := mul_comm _ _
  · refine le_trans ?_ (hlow y hy)
    refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    have hmj : m ≤ y j := hcoord j hj
    refine mul_le_mul (zpow_le_zpow_left₀ (by omega) hm.le hmj) ?_
      (Finset.prod_nonneg fun _ _ => zpow_nonneg hm.le _) (zpow_nonneg (hy0 j).le _)
    refine Finset.prod_le_prod₀ (fun i _ => zpow_nonneg hm.le _) fun i _ => ?_
    by_cases hi : d.a i = 0
    · simp [hi]
    · exact zpow_le_zpow_left₀ (d.ha i) hm.le (hcoord i hi)

end ChartData

theorem volume_hyper {N : ℕ} (i : Fin N) (δ : ℝ) :
    volume {y : Fin N → ℝ | y ∈ (box : Set (BoxSpace N)) ∧ y i = δ} = 0 := by
  classical
  refine measure_mono_null (t := univ.pi fun k => if k = i then {δ} else univ) ?_ ?_
  · intro y hy k _
    by_cases hk : k = i
    · subst hk; simp [hy.2]
    · simp [hk]
  · rw [volume_pi_pi]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)

theorem sa_image {N : ℕ} {Sg : (Fin N → ℝ) → (Fin N → ℝ)} (hSg : SA univ Sg)
    {s : Set (Fin N → ℝ)} (hs : SA univ fun y => y ∈ s) :
    SA univ fun z => z ∈ Sg '' s := by
  have : ∀ z, z ∈ Sg '' s ↔ ∃ y, y ∈ s ∧ Sg y = z := fun z => Iff.rfl
  simp only [this]
  sadef

theorem measurableSet_fibre_image {N : ℕ} {Sg : (Fin (N + 1) → ℝ) → (Fin (N + 1) → ℝ)}
    (hSg : SA univ Sg) {s : Set (Fin (N + 1) → ℝ)} (hs : SA univ fun y => y ∈ s) (r : ℝ) :
    MeasurableSet {x : Fin N → ℝ | Fin.cons r x ∈ Sg '' s} :=
  (SemialgMoments.VolTame.measurableSet_of_sa (sa_image hSg hs)).preimage
    (continuous_const.finCons continuous_id).measurable

namespace ChartData

variable {K : (Fin (M + 1) → ℝ) → ℂ} {ε₀ : ℝ} {Sg : (Fin (M + 1) → ℝ) → (Fin (M + 1) → ℝ)}
  {φ H : BoxSpace (M + 1) → ℝ}

/-- **One chart.** -/
theorem chart_eCont (d : ChartData M K ε₀ Sg φ H) (hε₀ : 0 < ε₀)
    (hint : ∀ r ∈ Ioo 0 ε₀, Integrable fun x : Fin M → ℝ => K (Fin.cons r x))
    (hSg : SA univ Sg) :
    ECont fun r => ∫ x in {x | Fin.cons r x ∈ Sg '' box}, K (Fin.cons r x) := by
  classical
  obtain ⟨κu, hκu, U, hU, L, hb, hL⟩ := d.consts
  set δ : ℝ := min (1 / 2) (κu / (2 * (L + 1)))
  have hL0 : (0 : ℝ) ≤ L := L.coe_nonneg
  have hδ0 : 0 < δ := lt_min (by norm_num) (div_pos hκu (by linarith))
  have hδ1 : δ < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hδL : δ * L ≤ κu / 2 := by
    have h1 : δ ≤ κu / (2 * (L + 1)) := min_le_right _ _
    calc δ * L ≤ κu / (2 * (L + 1)) * L := mul_le_mul_of_nonneg_right h1 hL0
      _ = κu / 2 * (L / (L + 1)) := by field_simp
      _ ≤ κu / 2 * 1 := by
          refine mul_le_mul_of_nonneg_left ?_ (by linarith)
          rw [div_le_one (by linarith)]; linarith
      _ = κu / 2 := mul_one _
  set supp := Finset.univ.filter fun i => d.a i ≠ 0
  set A : ℝ → Fin (M + 1) → Set (Fin M → ℝ) := fun r j =>
    {x | Fin.cons r x ∈ Sg '' region (rlo d.a δ j) (rhi δ j)}
  -- the hyperplanes
  set Z : Fin (M + 1) → Set (Fin (M + 1) → ℝ) := fun i =>
    Sg '' {y | y ∈ (box : Set (BoxSpace (M + 1))) ∧ y i = δ}
  have hZsa : ∀ i, SA univ fun z => z ∈ Z i := fun i => by
    refine sa_image hSg ?_
    have := SemialgMoments.VolTame.sa_box (k := univ) (n := M + 1)
    have hδc : SA.Const univ δ := SA.of_mem (mem_univ _)
    sadef
  have hZ0 : ∀ i, volume (Z i) = 0 := fun i =>
    addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
      (fun y hy => (d.hSd y hy.1).differentiableWithinAt) (volume_hyper i δ)
  set E : Set ℝ := ⋃ i, {r | volume (fibre (Z i) r) ≠ 0}
  have hE : E.Finite := finite_iUnion fun i => fat_finite (hZsa i) (hZ0 i)
  set κc := min ε₀ ((∏ i, δ ^ d.a i) * κu)
  have hκc : 0 < κc := lt_min hε₀ (mul_pos (Finset.prod_pos fun _ _ => zpow_pos hδ0 _) hκu)
  have hRsa : ∀ j, SA univ fun y => y ∈ region (rlo d.a δ j) (rhi δ j) := fun j => sa_region _ _
  refine (ECont.sum supp fun j hj => d.region_ok hε₀ hκu hU hb hL hδ0 hδ1 hδL
    (Finset.mem_filter.1 hj).2).congr hκc hE fun r hr hrE => ?_
  have hrε : r ∈ Ioo 0 ε₀ := ⟨hr.1, hr.2.trans_le (min_le_left _ _)⟩
  -- disjoint regions
  have hdisj : Set.Pairwise (supp : Set (Fin (M + 1))) (Function.onFun Disjoint (A r)) := by
    intro j hj j' hj' hjj'
    refine Set.disjoint_left.2 fun x hx hx' => ?_
    obtain ⟨y, hy, e⟩ := hx
    obtain ⟨y', hy', e'⟩ := hx'
    have hyy : y = y' := d.hSi (rregion_sub_box hδ0 hδ1 j hy) (rregion_sub_box hδ0 hδ1 j' hy')
      (e.trans e'.symm)
    subst hyy
    rw [mem_rregion] at hy hy'
    have hja := (Finset.mem_filter.1 hj).2
    have hja' := (Finset.mem_filter.1 hj').2
    rcases lt_or_gt_of_ne hjj' with h | h
    · have h1 := (hy' j).1
      have h2 := (hy j).2
      rw [ite_eq_left ⟨hja, h⟩] at h1
      rw [ite_eq_left rfl] at h2
      linarith
    · have h1 := (hy j').1
      have h2 := (hy' j').2
      rw [ite_eq_left ⟨hja', h⟩] at h1
      rw [ite_eq_left rfl] at h2
      linarith
  have hmeas : ∀ j ∈ supp, MeasurableSet (A r j) := fun j _ =>
    measurableSet_fibre_image hSg (hRsa j) r
  have hintj : ∀ j ∈ supp, IntegrableOn (fun x => K (Fin.cons r x)) (A r j) := fun j _ =>
    (hint r hrε).integrableOn
  rw [← integral_biUnion_finset supp hmeas hdisj hintj]
  -- the full fibre agrees with the union of the regions up to a null set
  refine setIntegral_congr_set (ae_eq_set.2 ⟨?_, ?_⟩)
  · refine measure_mono_null (fun x hx => ?_) measure_empty
    obtain ⟨hx1, hx2⟩ := hx
    obtain ⟨j, hj, y, hy, e⟩ := mem_iUnion₂.1 hx1
    exact absurd ⟨y, rregion_sub_box hδ0 hδ1 j hy, e⟩ hx2
  · refine measure_mono_null (t := ⋃ i, fibre (Z i) r) ?_ (measure_iUnion_null fun i => ?_)
    · rintro x ⟨⟨y, hy, e⟩, hx⟩
      by_contra hxZ
      simp only [mem_iUnion, not_exists] at hxZ
      have hne : ∀ i, d.a i ≠ 0 → y i ≠ δ := fun i _ he => hxZ i ⟨y, ⟨hy, he⟩, e⟩
      have hφr : φ y = r := by
        have h0 : Sg y 0 = r := by rw [e, Fin.cons_zero]
        rw [← d.hSφ y hy (Or.inl (h0 ▸ hrε)), h0]
      by_cases hlow : ∃ i ∈ supp, y i < δ
      · -- `y` lies in the region of the first small coordinate
        set T := supp.filter fun i => y i < δ
        have hT : T.Nonempty := by
          obtain ⟨i, hi, hyi⟩ := hlow
          exact ⟨i, Finset.mem_filter.2 ⟨hi, hyi⟩⟩
        set j := T.min' hT
        have hjT := Finset.mem_filter.1 (T.min'_mem hT)
        apply hx
        refine mem_biUnion hjT.1 ⟨y, ?_, e⟩
        rw [mem_rregion]
        intro i
        have hyi := (mem_box.1 hy) i
        constructor
        · split_ifs with hi
          · have hiT : i ∉ T := fun hiT => absurd (T.min'_le i hiT) (not_le.2 hi.2)
            have : ¬ y i < δ := fun h => hiT (Finset.mem_filter.2
              ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, hi.1⟩, h⟩)
            exact lt_of_le_of_ne (not_lt.1 this) (Ne.symm (hne i hi.1))
          · exact hyi.1
        · split_ifs with hi
          · subst hi; exact hjT.2
          · exact hyi.2
      · -- otherwise `φ y` is large
        push Not at hlow
        have hbig : (∏ i, δ ^ d.a i) * κu ≤ φ y := by
          rw [d.hφ y hy]
          refine mul_le_mul ?_ (hb y hy).1 hκu.le (laur_pos d.a hy).le
          unfold laur
          refine Finset.prod_le_prod₀ (fun i _ => zpow_nonneg hδ0.le _) fun i _ => ?_
          by_cases hi : d.a i = 0
          · simp [hi]
          · exact zpow_le_zpow_left₀ (d.ha i) hδ0.le
              (hlow i (Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩))
        have : κc ≤ r := (min_le_right _ _).trans (hφr ▸ hbig)
        linarith [hr.2]
    · by_contra h
      exact hrE (mem_iUnion.2 ⟨i, h⟩)

end ChartData

end SemialgMoments.Growth1Gen

end
