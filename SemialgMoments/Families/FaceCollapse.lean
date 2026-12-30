module

public import SemialgMoments.Families.HatInterp

/-!
# Collapsing a neighbourhood of the faces

`exists_collapse`: a smooth `g : ℂ → ℂ` with `g = 0` near `0`, `g = 1` near `1` and `|g - id| ≤ 2δ`.
`colMap g t` replaces each coordinate `z_j` by `(1 - t) z_j + t g(z_j)`; it preserves the faces.

**`face_collapse`**: off a finite set, every smooth relative cycle `Z'` of `(F_s, D ∩ F_s)` is
face-adapted homologous, with smooth relative terms, to a smooth relative cycle whose boundary
cubes are grid face-adapted. Take `π ∘ colMap g 1 ∘ Z'` with a face retraction `π`.
-/

@[expose] public section
noncomputable section

open Set Filter Topology Metric

namespace SemialgMoments.ArithVar.VarN.RayTop

open CubeDatum TrivChains TrivHyp

variable {𝔇 : CubeDatum} {q : ℕ}

/-! ## Homotopies of smooth relative cycles -/

theorem contDiff_tail : ContDiff ℝ (⊤ : ℕ∞) (fun v : Fin (q + 1) → ℝ => Fin.tail v) :=
  contDiff_pi.2 fun m => contDiff_apply ℝ ℝ m.succ

theorem contDiff_prismCube {N : ℕ} {H : ℝ → (Fin N → ℂ) → (Fin N → ℂ)}
    (hH : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin N → ℂ) => H p.1 p.2)) {c : Cub q N}
    (hc : ContDiff ℝ (⊤ : ℕ∞) c) : ContDiff ℝ (⊤ : ℕ∞) (prismCube H c) := by
  have : prismCube H c = (fun p : ℝ × (Fin N → ℂ) => H p.1 p.2) ∘
      (fun v : Fin (q + 1) → ℝ => (v 0, c (Fin.tail v))) := rfl
  rw [this]
  exact hH.comp ((contDiff_apply ℝ ℝ 0).prodMk (hc.comp contDiff_tail))

/-- **Homotopy invariance** for smooth relative cycles and jointly smooth homotopies; the relative
terms are smooth. -/
theorem homCF_homotopy_smooth {Z : Chain q 𝔇.N} {S T S' T' : Set (Fin 𝔇.N → ℂ)}
    (hZ : SuppIn Z S) (hbZ : RelCycle q Z T) {H : ℝ → (Fin 𝔇.N → ℂ) → (Fin 𝔇.N → ℂ)}
    (hH : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin 𝔇.N → ℂ) => H p.1 p.2))
    (hHS : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ S, H t y ∈ S')
    (hHT : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ T, H t y ∈ T') :
    HomCF 𝔇 S' T' (TrivChains.push (H 0) Z) (TrivChains.push (H 1) Z) := by
  cases q with
  | zero =>
    refine ⟨prism H Z, 0, suppInC_prism (suppInC_of_suppIn hZ) hH.continuous.continuousOn hHS,
      suppInC_zero _, allGood_zero, ?_⟩
    rw [bdry_prism0, add_zero]
  | succ p =>
    refine ⟨prism H Z, prism H (bdry Z),
      suppInC_prism (suppInC_of_suppIn hZ) hH.continuous.continuousOn hHS,
      suppInC_prism (suppInC_of_suppIn hbZ) hH.continuous.continuousOn hHT,
      fun c' hc' => ?_, ?_⟩
    · obtain ⟨c, hc, rfl⟩ := mem_support_prism hc'
      exact Or.inr ⟨_, contDiff_prismCube hH (hbZ c hc).1, fun _ _ => rfl⟩
    · rw [bdry_prism]; abel

/-- A map which is the identity on the images, for smooth relative cycles. -/
theorem homCF_push_of_eqOn_smooth {Z : Chain q 𝔇.N} {S T : Set (Fin 𝔇.N → ℂ)}
    (hZ : SuppIn Z S) (hbZ : RelCycle q Z T) (hTS : T ⊆ S) {f : (Fin 𝔇.N → ℂ) → (Fin 𝔇.N → ℂ)}
    (hf : ∀ y ∈ S, f y = y) : HomCF 𝔇 S T (TrivChains.push f Z) Z := by
  classical
  set H : ℝ → (Fin 𝔇.N → ℂ) → (Fin 𝔇.N → ℂ) := fun τ => if τ = 0 then f else id with hH
  have hHc : ∀ {A : Set (Fin 𝔇.N → ℂ)}, A ⊆ S →
      ContinuousOn (fun p : ℝ × (Fin 𝔇.N → ℂ) => H p.1 p.2) (Icc (0 : ℝ) 1 ×ˢ A) :=
    fun {A} hA => (continuous_snd.continuousOn).congr fun p hp => by
      by_cases h0 : p.1 = 0
      · simp [hH, h0, hf p.2 (hA hp.2)]
      · simp [hH, h0]
  have hHA : ∀ {A : Set (Fin 𝔇.N → ℂ)}, A ⊆ S → ∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ A, H t y ∈ A :=
    fun {A} hA t _ y hy => by by_cases h0 : t = 0 <;> simp [hH, h0, hf y (hA hy), hy]
  have h0 : H 0 = f := by simp [hH]
  have h1 : H 1 = id := by simp [hH]
  cases q with
  | zero =>
    refine ⟨prism H Z, 0, suppInC_prism (suppInC_of_suppIn hZ) (hHc subset_rfl)
      (hHA subset_rfl), suppInC_zero _, allGood_zero, ?_⟩
    rw [bdry_prism0, add_zero, h0, h1, push_id]
  | succ p =>
    refine ⟨prism H Z, prism H (bdry Z),
      suppInC_prism (suppInC_of_suppIn hZ) (hHc subset_rfl) (hHA subset_rfl),
      suppInC_prism (suppInC_of_suppIn hbZ) (hHc hTS) (hHA hTS), fun c' hc' => ?_, ?_⟩
    · obtain ⟨c, hc, rfl⟩ := mem_support_prism hc'
      refine Or.inr ⟨fun v => c (Fin.tail v), (hbZ c hc).1.comp contDiff_tail, fun v hv => ?_⟩
      have hy := hTS ((hbZ c hc).2 _ (tail_mem_cube hv))
      show H (v 0) (c (Fin.tail v)) = c (Fin.tail v)
      by_cases h0 : v 0 = 0 <;> simp [hH, h0, hf _ hy]
    · rw [bdry_prism, h0, h1, push_id]; abel

/-! ## The collapsing map -/

theorem exists_collapse {δ : ℝ} (hδ : 0 < δ) (hδ4 : δ ≤ 1 / 4) :
    ∃ g : ℂ → ℂ, ContDiff ℝ (⊤ : ℕ∞) g ∧ (∀ w, ‖w‖ ≤ δ → g w = 0) ∧
      (∀ w, ‖w - 1‖ ≤ δ → g w = 1) ∧ ∀ w, ‖g w - w‖ ≤ 2 * δ := by
  let χ₀ : ContDiffBump (0 : ℂ) := ⟨δ, 2 * δ, hδ, by linarith⟩
  let χ₁ : ContDiffBump (1 : ℂ) := ⟨δ, 2 * δ, hδ, by linarith⟩
  refine ⟨fun w => w - (χ₀ w : ℂ) * w - (χ₁ w : ℂ) * (w - 1), ?_, ?_, ?_, ?_⟩
  · have h0 : ContDiff ℝ (⊤ : ℕ∞) fun w : ℂ => (χ₀ w : ℂ) :=
      Complex.ofRealCLM.contDiff.comp χ₀.contDiff
    have h1 : ContDiff ℝ (⊤ : ℕ∞) fun w : ℂ => (χ₁ w : ℂ) :=
      Complex.ofRealCLM.contDiff.comp χ₁.contDiff
    exact (contDiff_id.sub (h0.mul contDiff_id)).sub (h1.mul (contDiff_id.sub contDiff_const))
  · intro w hw
    have e0 : χ₀ w = 1 := χ₀.one_of_mem_closedBall (by simpa [dist_eq_norm] using hw)
    have e1 : χ₁ w = 0 := χ₁.zero_of_le_dist (by
      show 2 * δ ≤ dist w 1
      rw [dist_eq_norm]
      have := norm_sub_norm_le (1 : ℂ) w
      rw [norm_one, norm_sub_rev] at this
      linarith)
    simp [e0, e1]
  · intro w hw
    have e1 : χ₁ w = 1 := χ₁.one_of_mem_closedBall (by simpa [dist_eq_norm] using hw)
    have e0 : χ₀ w = 0 := χ₀.zero_of_le_dist (by
      show 2 * δ ≤ dist w 0
      rw [dist_zero_right]
      have := norm_sub_norm_le (1 : ℂ) (1 - w)
      rw [norm_one, sub_sub_cancel, norm_sub_rev] at this
      linarith)
    simp [e0, e1]
  · intro w
    have hb0 : ‖(χ₀ w : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_of_nonneg χ₀.nonneg]; exact χ₀.le_one
    have hb1 : ‖(χ₁ w : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_of_nonneg χ₁.nonneg]; exact χ₁.le_one
    have he : w - (χ₀ w : ℂ) * w - (χ₁ w : ℂ) * (w - 1) - w =
        -((χ₀ w : ℂ) * w + (χ₁ w : ℂ) * (w - 1)) := by ring
    rw [he, norm_neg]
    by_cases hw : ‖w‖ < 2 * δ
    · have e1 : χ₁ w = 0 := χ₁.zero_of_le_dist (by
        show 2 * δ ≤ dist w 1
        rw [dist_eq_norm]
        have := norm_sub_norm_le (1 : ℂ) w
        rw [norm_one, norm_sub_rev] at this
        linarith)
      simp only [e1, Complex.ofReal_zero, zero_mul, add_zero, norm_mul]
      nlinarith [norm_nonneg w, norm_nonneg (χ₀ w : ℂ)]
    · have e0 : χ₀ w = 0 := χ₀.zero_of_le_dist (by rw [dist_zero_right]; linarith)
      simp only [e0, Complex.ofReal_zero, zero_mul, zero_add, norm_mul]
      by_cases hw1 : ‖w - 1‖ < 2 * δ
      · nlinarith [norm_nonneg (w - 1), norm_nonneg (χ₁ w : ℂ)]
      · have e1 : χ₁ w = 0 := χ₁.zero_of_le_dist (by rw [dist_eq_norm]; linarith)
        simp [e1]; linarith

variable (𝔇) in
/-- Replace each `z_j` by `z_j + t (g(z_j) - z_j)`. -/
def colMap (g : ℂ → ℂ) (t : ℝ) (y : Fin 𝔇.N → ℂ) : Fin 𝔇.N → ℂ :=
  fun m => if (m : ℕ) < 𝔇.q + 1 then y m + (t : ℂ) * (g (y m) - y m) else y m

theorem z_colMap (g : ℂ → ℂ) (t : ℝ) (y : Fin 𝔇.N → ℂ) (i : Fin (𝔇.q + 1)) :
    𝔇.z (colMap 𝔇 g t y) i = 𝔇.z y i + (t : ℂ) * (g (𝔇.z y i) - 𝔇.z y i) := by
  have := i.2
  simp only [colMap, CubeDatum.z, Fin.val_castAdd]
  rw [ite_eq_left this]

theorem colMap_zero (g : ℂ → ℂ) : colMap 𝔇 g 0 = id := by
  funext y m; simp [colMap]

theorem contDiff_colMap {g : ℂ → ℂ} (hg : ContDiff ℝ (⊤ : ℕ∞) g) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin 𝔇.N → ℂ) => colMap 𝔇 g p.1 p.2) := by
  refine contDiff_pi.2 fun m => ?_
  simp only [colMap]
  split_ifs
  · have hy : ContDiff ℝ (⊤ : ℕ∞) fun p : ℝ × (Fin 𝔇.N → ℂ) => p.2 m :=
      (contDiff_apply ℝ ℂ m).comp contDiff_snd
    have ht : ContDiff ℝ (⊤ : ℕ∞) fun p : ℝ × (Fin 𝔇.N → ℂ) => ((p.1 : ℝ) : ℂ) :=
      Complex.ofRealCLM.contDiff.comp contDiff_fst
    exact hy.add (ht.mul ((hg.comp hy).sub hy))
  · exact (contDiff_apply ℝ ℂ m).comp contDiff_snd

theorem facePres_colMap {g : ℂ → ℂ} (hg0 : g 0 = 0) (hg1 : g 1 = 1) (t : ℝ)
    (A : Set (Fin 𝔇.N → ℂ)) : FacePres 𝔇 (colMap 𝔇 g t) A := by
  intro y _ j ε hε hj
  rw [z_colMap, hj]
  rcases hε with rfl | rfl <;> simp [hg0, hg1]

theorem norm_colMap_sub_le {g : ℂ → ℂ} {δ : ℝ} (hδ : 0 ≤ δ) (hg : ∀ w, ‖g w - w‖ ≤ 2 * δ)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (y : Fin 𝔇.N → ℂ) : ‖colMap 𝔇 g t y - y‖ ≤ 2 * δ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun m => ?_
  simp only [Pi.sub_apply, colMap]
  split_ifs
  · rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
    nlinarith [hg (y m), norm_nonneg (g (y m) - y m), ht.2]
  · simp; positivity

/-! ## The collapse theorem -/

variable (𝔇) in
/-- The boundary cubes are grid face-adapted at level `k`. -/
def BdryGrid (k : ℕ) : (q : ℕ) → Chain q 𝔇.N → Prop
  | 0, _ => True
  | _ + 1, Z => ∀ c' ∈ (bdry Z).support, GridInFace 𝔇 k c'

theorem chainImg_bdry_sub {N p : ℕ} {Z : Chain (p + 1) N} : chainImg (bdry Z) ⊆ chainImg Z := by
  intro y hy
  simp only [chainImg, mem_iUnion] at hy
  obtain ⟨c', hc', x, hx, rfl⟩ := hy
  obtain ⟨c, hc, i, b, rfl⟩ := mem_support_bdry hc'
  exact mem_chainImg hc (insertNth_mem_cube i (ev_mem b) hx)

/-- A cube of `D` becomes grid face-adapted after collapsing. -/
theorem gridInFace_collapse {p : ℕ} {c' : Cub p 𝔇.N} (hc' : Continuous c')
    (hcD : ∀ x ∈ cube p, c' x ∈ 𝔇.D) {δ : ℝ} (hδ : 0 < δ) {f : (Fin 𝔇.N → ℂ) → (Fin 𝔇.N → ℂ)}
    (hf : ∀ x ∈ cube p, ∀ j (ε : ℂ), (ε = 0 ∨ ε = 1) → ‖𝔇.z (c' x) j - ε‖ < δ →
      𝔇.z (f (c' x)) j = ε) :
    ∃ k : ℕ, GridInFace 𝔇 k (f ∘ c') := by
  set U : Fin (𝔇.q + 1) × Bool → Set (Fin p → ℝ) :=
    fun i => c' ⁻¹' {y | ‖𝔇.z y i.1 - (if i.2 then 1 else 0)‖ < δ} with hU
  have hUo : ∀ i, IsOpen (U i) := fun i =>
    (isOpen_lt (continuous_norm.comp ((continuous_apply _).sub continuous_const))
      continuous_const).preimage hc'
  have hcov : cube p ⊆ ⋃ i, U i := by
    intro x hx
    obtain ⟨-, i, hi⟩ := hcD x hx
    rcases hi with hi | hi
    · exact mem_iUnion.2 ⟨(i, false), by simp [hU, CubeDatum.z] at hi ⊢; simp [hi, hδ]⟩
    · exact mem_iUnion.2 ⟨(i, true), by simp [hU, CubeDatum.z] at hi ⊢; simp [hi, hδ]⟩
  obtain ⟨r₀, hr₀, hball⟩ := lebesgue_number_lemma_of_metric (isCompact_Icc : IsCompact (cube p))
    hUo hcov
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hr₀ (by norm_num : (1 / 2 : ℝ) < 1)
  refine ⟨k, fun j hj => ?_⟩
  have h0 : (0 : Fin p → ℝ) ∈ cube p := ⟨le_rfl, fun _ => zero_le_one⟩
  obtain ⟨i, hi⟩ := hball _ (cell_mem_cube hj h0)
  refine ⟨i.1, if i.2 then 1 else 0, by cases i.2 <;> simp, fun x hx => ?_⟩
  have hxc := cell_mem_cube hj hx
  have hd : cell k j x ∈ ball (cell k j 0) r₀ := by
    rw [mem_ball]
    refine lt_of_le_of_lt ?_ hk
    refine (dist_pi_le_iff (by positivity)).2 fun m => ?_
    simp only [cell, Pi.zero_apply, add_zero, Real.dist_eq]
    rw [← sub_div, add_sub_cancel_left, abs_div, abs_of_nonneg (hx.1 m),
      abs_of_pos (by positivity : (0 : ℝ) < 2 ^ k), one_div, inv_pow]
    rw [div_eq_mul_inv]
    have := hx.2 m
    simp only [Pi.one_apply] at this
    nlinarith [inv_pos.2 (by positivity : (0 : ℝ) < 2 ^ k)]
  exact hf _ hxc i.1 _ (by cases i.2 <;> simp) (hi hd)

theorem exists_bdryGrid {p : ℕ} {Z : Chain (p + 1) 𝔇.N} (hbZ : SuppIn (bdry Z) 𝔇.D) {δ : ℝ}
    (hδ : 0 < δ) {f : (Fin 𝔇.N → ℂ) → (Fin 𝔇.N → ℂ)}
    (hf : ∀ y ∈ chainImg (bdry Z), ∀ j (ε : ℂ), (ε = 0 ∨ ε = 1) → ‖𝔇.z y j - ε‖ < δ →
      𝔇.z (f y) j = ε) :
    ∃ k : ℕ, ∀ c' ∈ (bdry (TrivChains.push f Z)).support, GridInFace 𝔇 k c' := by
  classical
  have hk : ∀ c' ∈ (bdry Z).support, ∃ k : ℕ, GridInFace 𝔇 k (f ∘ c') := fun c' hc' =>
    gridInFace_collapse (hbZ c' hc').1.continuous (fun x hx => (hbZ c' hc').2 x hx) hδ
      fun x hx => hf _ (mem_chainImg hc' hx)
  choose! kf hkf using hk
  refine ⟨(bdry Z).support.sup kf, fun c' hc' => ?_⟩
  rw [← push_bdry] at hc'
  obtain ⟨c, hc, rfl⟩ := mem_support_push hc'
  exact (hkf c hc).mono (Finset.le_sup hc)

theorem face_collapse_aux {s : ℂ} {V : Set (Fin 𝔇.N → ℂ)} (R : FaceRetr 𝔇 s V)
    {Z' : Chain q 𝔇.N} (hZ' : SuppIn Z' (𝔇.F s)) (hZ'r : RelCycle q Z' (𝔇.D ∩ 𝔇.F s))
    (hKV : chainImg Z' ⊆ V) :
    ∃ (Z₁ : Chain q 𝔇.N) (k : ℕ), SuppIn Z₁ (𝔇.F s) ∧ RelCycle q Z₁ (𝔇.D ∩ 𝔇.F s) ∧
      BdryGrid 𝔇 k q Z₁ ∧ HomCF 𝔇 (𝔇.F s) (𝔇.D ∩ 𝔇.F s) Z' Z₁ := by
  set K := chainImg Z' with hK
  have hKc : IsCompact K := isCompact_chainImg (suppInC_of_suppIn hZ')
  obtain ⟨η, hη, hηV⟩ := hKc.exists_cthickening_subset_open R.isOpen hKV
  set δ := min (1 / 4) (η / 4) with hδdef
  have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ4 : δ ≤ 1 / 4 := min_le_left _ _
  have hδη : 2 * δ ≤ η := by have := min_le_right (1 / 4 : ℝ) (η / 4); linarith
  obtain ⟨g, hgs, hg0, hg1, hgb⟩ := exists_collapse hδ hδ4
  have hg00 : g 0 = 0 := hg0 0 (by simp [hδ.le])
  have hg11 : g 1 = 1 := hg1 1 (by simp [hδ.le])
  set H : ℝ → (Fin 𝔇.N → ℂ) → (Fin 𝔇.N → ℂ) := fun t y => R.π (colMap 𝔇 g t y) with hH
  have hHs : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin 𝔇.N → ℂ) => H p.1 p.2) :=
    R.smooth.comp (contDiff_colMap hgs)
  have hmemV : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ K, colMap 𝔇 g t y ∈ V := fun t ht y hy =>
    hηV (mem_cthickening_of_dist_le _ y _ _ hy (by
      rw [dist_eq_norm]; exact (norm_colMap_sub_le hδ.le hgb ht y).trans hδη))
  have hHF : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ 𝔇.F s ∩ K, H t y ∈ 𝔇.F s := fun t ht y hy =>
    R.mem _ (hmemV t ht y hy.2)
  have hHD : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ 𝔇.D ∩ 𝔇.F s ∩ K, H t y ∈ 𝔇.D ∩ 𝔇.F s :=
    fun t ht y hy => by
      have hF := hHF t ht y ⟨hy.1.2, hy.2⟩
      obtain ⟨-, i, hi⟩ := hy.1.1
      refine ⟨⟨hF.1, i, ?_⟩, hF⟩
      have hV := hmemV t ht y hy.2
      rcases hi with hi | hi
      · exact Or.inl (R.face _ hV i 0 (Or.inl rfl)
          (facePres_colMap hg00 hg11 t univ y trivial i 0 (Or.inl rfl) hi))
      · exact Or.inr (R.face _ hV i 1 (Or.inr rfl)
          (facePres_colMap hg00 hg11 t univ y trivial i 1 (Or.inr rfl) hi))
  have hZK : SuppIn Z' (𝔇.F s ∩ K) := fun c hc =>
    ⟨(hZ' c hc).1, fun x hx => ⟨(hZ' c hc).2 x hx, mem_chainImg hc hx⟩⟩
  have hZKr : RelCycle q Z' (𝔇.D ∩ 𝔇.F s ∩ K) := by
    cases q with
    | zero => trivial
    | succ p =>
      intro c hc
      exact ⟨(hZ'r c hc).1, fun x hx => ⟨(hZ'r c hc).2 x hx, chainImg_bdry_sub (mem_chainImg hc hx)⟩⟩
  have h0 : H 0 = R.π := by funext y; simp [hH, colMap_zero]
  have h1s : ContDiff ℝ (⊤ : ℕ∞) (H 1) :=
    hHs.comp ((contDiff_const (c := (1 : ℝ))).prodMk contDiff_id)
  have hI1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have step1 : HomCF 𝔇 (𝔇.F s) (𝔇.D ∩ 𝔇.F s) (TrivChains.push R.π Z') Z' :=
    (homCF_push_of_eqOn_smooth hZK hZKr (fun y hy => ⟨hy.1.2, hy.2⟩)
      (fun y hy => R.id y (hKV hy.2) hy.1)).mono inter_subset_left inter_subset_left
  have step2 := homCF_homotopy_smooth (𝔇 := 𝔇) hZK hZKr hHs hHF hHD
  rw [h0] at step2
  have hk : ∃ k, BdryGrid 𝔇 k q (TrivChains.push (H 1) Z') := by
    cases q with
    | zero => exact ⟨0, trivial⟩
    | succ p =>
      refine exists_bdryGrid (fun c hc => ⟨(hZ'r c hc).1, fun x hx => ((hZ'r c hc).2 x hx).1⟩)
        hδ fun y hy j ε hε hd => ?_
      have hV := hmemV 1 hI1 y (chainImg_bdry_sub hy)
      refine R.face _ hV j ε hε ?_
      rw [z_colMap]
      simp only [Complex.ofReal_one, one_mul, add_sub_cancel]
      rcases hε with rfl | rfl
      · exact hg0 _ (by simpa using hd.le)
      · exact hg1 _ hd.le
  obtain ⟨k, hk⟩ := hk
  exact ⟨TrivChains.push (H 1) Z', k, TrivHyp.suppIn_push hZK h1s (hHF 1 hI1),
    FibLoc.relCycle_push (K := K) (fun c hc x hx => mem_chainImg hc hx) hZ'r h1s
      (fun y hy => hHD 1 hI1 y hy), hk, step1.symm.trans step2⟩

/-- **The collapse theorem.** -/
theorem face_collapse (𝔇 : CubeDatum) : ∃ E : Set ℂ, E.Finite ∧ ∀ s ∉ E,
    ∀ Z' : Chain 𝔇.q 𝔇.N, SuppIn Z' (𝔇.F s) → RelCycle 𝔇.q Z' (𝔇.D ∩ 𝔇.F s) →
    ∃ (Z₁ : Chain 𝔇.q 𝔇.N) (k : ℕ), SuppIn Z₁ (𝔇.F s) ∧ RelCycle 𝔇.q Z₁ (𝔇.D ∩ 𝔇.F s) ∧
      BdryGrid 𝔇 k 𝔇.q Z₁ ∧ HomCF 𝔇 (𝔇.F s) (𝔇.D ∩ 𝔇.F s) Z' Z₁ := by
  obtain ⟨E, hE, hR⟩ := faceRetrHyp 𝔇
  refine ⟨E, hE, fun s hs Z' hZ' hZ'r => ?_⟩
  obtain ⟨V, hKV, ⟨R⟩⟩ := hR s hs (chainImg Z') (isCompact_chainImg (suppInC_of_suppIn hZ'))
    (chainImg_sub (suppInC_of_suppIn hZ'))
  exact face_collapse_aux R hZ' hZ'r hKV

end SemialgMoments.ArithVar.VarN.RayTop
