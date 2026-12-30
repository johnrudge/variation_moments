module

public import SemialgMoments.Families.Smooth1

/-!
# Smoothing relative cycles, II: the smoothing theorem, given a face-preserving retraction

**`smoothing_of_retr`**: let `π` retract an open neighbourhood `V` of the images onto `F_s`,
smoothly, as the identity on `F_s ∩ V`, preserving each face `{z_j = 0}`, `{z_j = 1}`. Then a
continuous relative cycle of `(F_s, D ∩ F_s)` in `V` whose boundary cubes lie in single faces is
continuously homologous to the smooth relative cycle `π ∘ bern n Z` (for `n` large), which has the
same property.
-/

@[expose] public section
noncomputable section

open Set Filter Topology Metric

namespace SemialgMoments.ArithVar.VarN.RayTop

open CubeDatum TrivChains SemialgMoments.Families.Bern
open OAI.NumberTheory.Transcendence.Geo OAI.NumberTheory.Transcendence.Geo.SA

local notation "Uℝ" => (Set.univ : Set ℝ)

variable (𝔇 : CubeDatum)

/-- A smooth retraction of `V` onto `F_s` preserving each face. -/
structure FaceRetr (s : ℂ) (V : Set (Fin 𝔇.N → ℂ)) where
  π : (Fin 𝔇.N → ℂ) → (Fin 𝔇.N → ℂ)
  smooth : ContDiff ℝ (⊤ : ℕ∞) π
  isOpen : IsOpen V
  mem : ∀ y ∈ V, π y ∈ 𝔇.F s
  id : ∀ y ∈ V, y ∈ 𝔇.F s → π y = y
  face : ∀ y ∈ V, ∀ j (ε : ℂ), (ε = 0 ∨ ε = 1) → 𝔇.z y j = ε → 𝔇.z (π y) j = ε

variable {𝔇}

theorem inFace_bern {q : ℕ} {c : Cub q 𝔇.N} (h : InFace 𝔇 c) (n : ℕ) (hn : 0 < n) :
    ∃ j : Fin (𝔇.q + 1), ∃ ε : ℂ, (ε = 0 ∨ ε = 1) ∧ (∀ x ∈ cube q, 𝔇.z (c x) j = ε) ∧
      ∀ x, 𝔇.z (bern n c x) j = ε := by
  obtain ⟨j, ε, hε, hc⟩ := h
  exact ⟨j, ε, hε, hc, fun x => bern_apply_eq_of_grid n (fun k => hc _ (gp_mem_cube n hn k)) x⟩

/-- Uniform Bernstein approximation of finitely many cubes. -/
theorem bern_close {q : ℕ} (S : Finset (Cub q 𝔇.N)) (hS : ∀ c ∈ S, ContinuousOn c (cube q))
    {η : ℝ} (hη : 0 < η) : ∃ n : ℕ, 0 < n ∧ ∀ c ∈ S, ∀ x ∈ cube q, ‖bern n c x - c x‖ ≤ η := by
  classical
  choose! n₀ hn₀ hn₀' using fun c (hc : c ∈ S) => bern_tendsto (hS c hc) hη
  refine ⟨S.sup n₀ + 1, Nat.succ_pos _, fun c hc x hx => hn₀' c hc _ ?_ x hx⟩
  exact (Finset.le_sup hc).trans (Nat.le_succ _)

/-- **Smoothing in positive degree.** -/
theorem smoothing_of_retr_succ {p : ℕ} {s : ℂ} {V : Set (Fin 𝔇.N → ℂ)} (R : FaceRetr 𝔇 s V)
    {Z : Chain (p + 1) 𝔇.N} (hZ : RelCycC (p + 1) Z (𝔇.F s) (𝔇.D ∩ 𝔇.F s))
    (hZV : chainImg Z ⊆ V) (hf : BdryInFaces 𝔇 (p + 1) Z) :
    ∃ W' : Chain (p + 1) 𝔇.N, SuppIn W' (𝔇.F s) ∧ RelCycle (p + 1) W' (𝔇.D ∩ 𝔇.F s) ∧
      BdryInFaces 𝔇 (p + 1) W' ∧ HomC (𝔇.F s) (𝔇.D ∩ 𝔇.F s) Z W' := by
  classical
  obtain ⟨hZs, hbZ⟩ := hZ
  obtain ⟨η, hη, hηV⟩ := (isCompact_chainImg hZs).exists_cthickening_subset_open R.isOpen hZV
  obtain ⟨n, hn, hclose⟩ := bern_close Z.support (fun c hc => (hZs c hc).1) (half_pos hη)
  have himg : ∀ c ∈ Z.support, ∀ x ∈ cube (p + 1), c x ∈ chainImg Z :=
    fun c hc x hx => mem_chainImg hc hx
  -- the segment points stay in `V`
  have hseg : ∀ c ∈ Z.support, ∀ x ∈ cube (p + 1), ∀ t ∈ Icc (0 : ℝ) 1,
      (1 - t) • c x + t • bern n c x ∈ V := fun c hc x hx t ht => by
    apply hηV
    refine mem_cthickening_of_dist_le _ (c x) _ _ (himg c hc x hx) ?_
    rw [dist_eq_norm, show (1 - t) • c x + t • bern n c x - c x = t • (bern n c x - c x) by
      simp only [sub_smul, one_smul, smul_sub]; abel, norm_smul, Real.norm_of_nonneg ht.1]
    nlinarith [hclose c hc x hx, ht.2, ht.1, norm_nonneg (bern n c x - c x)]
  -- boundary cubes are faces of cubes
  have hbd : ∀ c' ∈ (bdry Z).support, ∃ c ∈ Z.support, ∃ i, ∃ b : Bool,
      c' = face i (ev b) c := fun c' hc' => mem_support_bdry hc'
  have hsegb : ∀ c' ∈ (bdry Z).support, ∀ x ∈ cube p, ∀ t ∈ Icc (0 : ℝ) 1,
      (1 - t) • c' x + t • bern n c' x ∈ V := fun c' hc' x hx t ht => by
    obtain ⟨c, hc, i, b, rfl⟩ := hbd c' hc'
    have := hseg c hc _ (insertNth_mem_cube i (ev_mem b) hx) t ht
    rw [← face_bern n hn c i b]
    exact this
  have hfaceb : ∀ c' ∈ (bdry Z).support, ∀ x ∈ cube p, ∀ t ∈ Icc (0 : ℝ) 1,
      R.π ((1 - t) • c' x + t • bern n c' x) ∈ 𝔇.D ∩ 𝔇.F s := fun c' hc' x hx t ht => by
    obtain ⟨j, ε, hε, hc1, hc2⟩ := inFace_bern (hf c' hc') n hn
    have hz : 𝔇.z ((1 - t) • c' x + t • bern n c' x) j = ε := by
      simp only [CubeDatum.z, Pi.add_apply, Pi.smul_apply, Complex.real_smul] at hc1 hc2 ⊢
      rw [hc1 x hx, hc2 x]; push_cast; ring
    have hV := hsegb c' hc' x hx t ht
    have hF := R.mem _ hV
    exact ⟨⟨hF.1, j, by rcases hε with rfl | rfl <;> simp [R.face _ hV j _ (by simp) hz]⟩, hF⟩
  -- continuity of the homotopy cubes
  have hcontH : ∀ {r : ℕ} (c : Cub r 𝔇.N), ContinuousOn c (cube r) →
      ContinuousOn (homCube (bern n) R.π c) (cube (r + 1)) := fun {r} c hc => by
    have h1 : Continuous fun v : Fin (r + 1) → ℝ => v 0 := continuous_apply 0
    have h2 : Continuous fun v : Fin (r + 1) → ℝ => Fin.tail v :=
      continuous_pi fun m => continuous_apply m.succ
    have hc2 : ContinuousOn (fun v : Fin (r + 1) → ℝ => c (Fin.tail v)) (cube (r + 1)) :=
      hc.comp h2.continuousOn fun v hv => tail_mem_cube hv
    have hb2 : Continuous fun v : Fin (r + 1) → ℝ => bern n c (Fin.tail v) :=
      (contDiff_bern n c).continuous.comp h2
    exact R.smooth.continuous.comp_continuousOn
      (((continuous_const.sub h1).continuousOn.smul hc2).add (h1.continuousOn.smul hb2.continuousOn))
  -- the homotopy `π Z ∼ π (bern Z)`
  have hH : HomC (𝔇.F s) (𝔇.D ∩ 𝔇.F s) (TrivChains.push R.π Z)
      (TrivChains.push R.π (bernC n Z)) := by
    refine ⟨homChain (bern n) R.π Z, homChain (bern n) R.π (bdry Z), ?_, ?_, ?_⟩
    · intro c' hc'
      obtain ⟨c, hc, rfl⟩ := mem_support_homChain hc'
      refine ⟨hcontH c (hZs c hc).1, fun v hv => R.mem _ ?_⟩
      exact hseg c hc _ (tail_mem_cube hv) _ (zero_mem_Icc_of_cube hv)
    · intro c' hc'
      obtain ⟨c, hc, rfl⟩ := mem_support_homChain hc'
      exact ⟨hcontH c (hbZ c hc).1, fun v hv =>
        hfaceb c hc _ (tail_mem_cube hv) _ (zero_mem_Icc_of_cube hv)⟩
    · rw [bdry_homChain (fun c => bern n c) (fun c i b => face_bern n hn c i b)]
      simp only [bernC]; abel
  -- `Z ∼ π Z`
  have hZV' : ∀ c ∈ Z.support, ∀ x ∈ cube (p + 1), c x ∈ V := fun c hc x hx =>
    hηV (self_subset_cthickening _ (himg c hc x hx))
  have hZ' : RelCycC (p + 1) Z (𝔇.F s ∩ V) ((𝔇.D ∩ 𝔇.F s) ∩ V) :=
    RelCycC.inter (S := 𝔇.F s) (T := 𝔇.D ∩ 𝔇.F s) ⟨hZs, hbZ⟩ hZV'
  have hP : HomC (𝔇.F s ∩ V) ((𝔇.D ∩ 𝔇.F s) ∩ V) (TrivChains.push R.π Z) Z :=
    homC_push_of_eqOn hZ' (inter_subset_inter_left _ inter_subset_right)
      fun y hy => R.id y hy.2 hy.1
  refine ⟨TrivChains.push R.π (bernC n Z), ?_, ?_, ?_,
    (hP.mono inter_subset_left inter_subset_left).symm.trans hH⟩
  · intro c' hc'
    obtain ⟨c₁, hc₁, rfl⟩ := mem_support_push hc'
    obtain ⟨c, hc, rfl⟩ := mem_support_opC hc₁
    refine ⟨R.smooth.comp (contDiff_bern n c), fun x hx => R.mem _ ?_⟩
    simpa using hseg c hc x hx 1 ⟨zero_le_one, le_rfl⟩
  · show SuppIn (bdry (TrivChains.push R.π (bernC n Z))) (𝔇.D ∩ 𝔇.F s)
    rw [← push_bdry, bdry_bernC n hn]
    intro c' hc'
    obtain ⟨c₁, hc₁, rfl⟩ := mem_support_push hc'
    obtain ⟨c, hc, rfl⟩ := mem_support_opC hc₁
    refine ⟨R.smooth.comp (contDiff_bern n c), fun x hx => ?_⟩
    simpa using hfaceb c hc x hx 1 ⟨zero_le_one, le_rfl⟩
  · show ∀ c' ∈ (bdry (TrivChains.push R.π (bernC n Z))).support, InFace 𝔇 c'
    rw [← push_bdry, bdry_bernC n hn]
    intro c' hc'
    obtain ⟨c₁, hc₁, rfl⟩ := mem_support_push hc'
    obtain ⟨c, hc, rfl⟩ := mem_support_opC hc₁
    obtain ⟨j, ε, hε, -, hc2⟩ := inFace_bern (hf c hc) n hn
    refine ⟨j, ε, hε, fun x hx => ?_⟩
    have hV := hsegb c hc x hx 1 ⟨zero_le_one, le_rfl⟩
    simp only [sub_self, zero_smul, one_smul, zero_add] at hV
    exact R.face _ hV j ε hε (hc2 x)

/-- **Smoothing in degree `0`.** -/
theorem smoothing_of_retr_zero {s : ℂ} {V : Set (Fin 𝔇.N → ℂ)} (R : FaceRetr 𝔇 s V)
    {Z : Chain 0 𝔇.N} (hZ : RelCycC 0 Z (𝔇.F s) (𝔇.D ∩ 𝔇.F s)) (hZV : chainImg Z ⊆ V) :
    ∃ W' : Chain 0 𝔇.N, SuppIn W' (𝔇.F s) ∧ RelCycle 0 W' (𝔇.D ∩ 𝔇.F s) ∧
      HomC (𝔇.F s) (𝔇.D ∩ 𝔇.F s) Z W' := by
  classical
  have hZs : SuppInC Z (𝔇.F s) := hZ
  obtain ⟨η, hη, hηV⟩ := (isCompact_chainImg hZs).exists_cthickening_subset_open R.isOpen hZV
  obtain ⟨n, hn, hclose⟩ := bern_close Z.support (fun c hc => (hZs c hc).1) (half_pos hη)
  have himg : ∀ c ∈ Z.support, ∀ x ∈ cube 0, c x ∈ chainImg Z :=
    fun c hc x hx => mem_chainImg hc hx
  have hseg : ∀ c ∈ Z.support, ∀ x ∈ cube 0, ∀ t ∈ Icc (0 : ℝ) 1,
      (1 - t) • c x + t • bern n c x ∈ V := fun c hc x hx t ht => by
    apply hηV
    refine mem_cthickening_of_dist_le _ (c x) _ _ (himg c hc x hx) ?_
    rw [dist_eq_norm, show (1 - t) • c x + t • bern n c x - c x = t • (bern n c x - c x) by
      simp only [sub_smul, one_smul, smul_sub]; abel, norm_smul, Real.norm_of_nonneg ht.1]
    nlinarith [hclose c hc x hx, ht.2, ht.1, norm_nonneg (bern n c x - c x)]
  have hcontH : ∀ (c : Cub 0 𝔇.N), ContinuousOn c (cube 0) →
      ContinuousOn (homCube (bern n) R.π c) (cube 1) := fun c hc => by
    have h1 : Continuous fun v : Fin 1 → ℝ => v 0 := continuous_apply 0
    have h2 : Continuous fun v : Fin 1 → ℝ => Fin.tail v :=
      continuous_pi fun m => continuous_apply m.succ
    have hc2 : ContinuousOn (fun v : Fin 1 → ℝ => c (Fin.tail v)) (cube 1) :=
      hc.comp h2.continuousOn fun v hv => tail_mem_cube hv
    have hb2 : Continuous fun v : Fin 1 → ℝ => bern n c (Fin.tail v) :=
      (contDiff_bern n c).continuous.comp h2
    exact R.smooth.continuous.comp_continuousOn
      (((continuous_const.sub h1).continuousOn.smul hc2).add (h1.continuousOn.smul hb2.continuousOn))
  have hH : HomC (𝔇.F s) (𝔇.D ∩ 𝔇.F s) (TrivChains.push R.π Z)
      (TrivChains.push R.π (bernC n Z)) := by
    refine ⟨homChain (bern n) R.π Z, 0, ?_, suppInC_zero _, ?_⟩
    · intro c' hc'
      obtain ⟨c, hc, rfl⟩ := mem_support_homChain hc'
      refine ⟨hcontH c (hZs c hc).1, fun v hv => R.mem _ ?_⟩
      exact hseg c hc _ (tail_mem_cube hv) _ (zero_mem_Icc_of_cube hv)
    · rw [bdry_homChain0]; simp only [bernC, add_zero]
  have hZV' : ∀ c ∈ Z.support, ∀ x ∈ cube 0, c x ∈ V := fun c hc x hx =>
    hηV (self_subset_cthickening _ (himg c hc x hx))
  have hZ' : RelCycC 0 Z (𝔇.F s ∩ V) ((𝔇.D ∩ 𝔇.F s) ∩ V) :=
    RelCycC.inter (S := 𝔇.F s) (T := 𝔇.D ∩ 𝔇.F s) hZ hZV'
  have hP : HomC (𝔇.F s ∩ V) ((𝔇.D ∩ 𝔇.F s) ∩ V) (TrivChains.push R.π Z) Z :=
    homC_push_of_eqOn hZ' (inter_subset_inter_left _ inter_subset_right)
      fun y hy => R.id y hy.2 hy.1
  refine ⟨TrivChains.push R.π (bernC n Z), ?_, trivial,
    (hP.mono inter_subset_left inter_subset_left).symm.trans hH⟩
  intro c' hc'
  obtain ⟨c₁, hc₁, rfl⟩ := mem_support_push hc'
  obtain ⟨c, hc, rfl⟩ := mem_support_opC hc₁
  refine ⟨R.smooth.comp (contDiff_bern n c), fun x hx => R.mem _ ?_⟩
  simpa using hseg c hc x hx 1 ⟨zero_le_one, le_rfl⟩

/-- **The smoothing theorem**, given a face-preserving retraction near the images. -/
theorem smoothing_of_retr {q : ℕ} {s : ℂ} {V : Set (Fin 𝔇.N → ℂ)} (R : FaceRetr 𝔇 s V)
    {Z : Chain q 𝔇.N} (hZ : RelCycC q Z (𝔇.F s) (𝔇.D ∩ 𝔇.F s)) (hZV : chainImg Z ⊆ V)
    (hf : BdryInFaces 𝔇 q Z) :
    ∃ W' : Chain q 𝔇.N, SuppIn W' (𝔇.F s) ∧ RelCycle q W' (𝔇.D ∩ 𝔇.F s) ∧
      HomC (𝔇.F s) (𝔇.D ∩ 𝔇.F s) Z W' := by
  cases q with
  | zero => exact smoothing_of_retr_zero R hZ hZV
  | succ p =>
    obtain ⟨W', h1, h2, -, h3⟩ := smoothing_of_retr_succ R hZ hZV hf
    exact ⟨W', h1, h2, h3⟩

variable (𝔇) in
/-- **Face-preserving retractions onto the fibres**: off a finite set of values, every compact
subset of `F_s` has a neighbourhood with a smooth face-preserving retraction onto `F_s`. -/
def FaceRetrHyp : Prop :=
  ∃ E : Set ℂ, E.Finite ∧ ∀ s ∉ E, ∀ K : Set (Fin 𝔇.N → ℂ), IsCompact K → K ⊆ 𝔇.F s →
    ∃ V : Set (Fin 𝔇.N → ℂ), K ⊆ V ∧ Nonempty (FaceRetr 𝔇 s V)

/-- **The smoothing clause of `ChainCompHyp`** from face-preserving retractions. -/
theorem smoothing_of_faceRetrHyp (h : FaceRetrHyp 𝔇) : ∃ E : Set ℂ, E.Finite ∧
    ∀ s ∉ E, ∀ Z : Chain 𝔇.q 𝔇.N, RelCycC 𝔇.q Z (𝔇.F s) (𝔇.D ∩ 𝔇.F s) →
      BdryInFaces 𝔇 𝔇.q Z → ∃ Z' : Chain 𝔇.q 𝔇.N, SuppIn Z' (𝔇.F s) ∧
        RelCycle 𝔇.q Z' (𝔇.D ∩ 𝔇.F s) ∧ HomC (𝔇.F s) (𝔇.D ∩ 𝔇.F s) Z Z' := by
  obtain ⟨E, hE, hR⟩ := h
  refine ⟨E, hE, fun s hs Z hZ hf => ?_⟩
  have hZs := hZ.supp
  obtain ⟨V, hKV, ⟨R⟩⟩ := hR s hs _ (isCompact_chainImg hZs) (by
    intro y hy
    simp only [chainImg, mem_iUnion] at hy
    obtain ⟨c, hc, x, hx, rfl⟩ := hy
    exact (hZs c hc).2 x hx)
  exact smoothing_of_retr R hZ hKV hf

/-- **`ChainCompHyp` from pairing, face-preserving retractions and triangulation.** -/
theorem chainCompHyp_of_faceRetr (E₁ : Set ℂ) (hE₁ : E₁.Finite)
    (hP : ∀ s ∉ E₁, ∀ Z Z' : Chain 𝔇.q 𝔇.N, RelCycC 𝔇.q Z (𝔇.F s) (𝔇.D ∩ 𝔇.F s) →
      (∀ c ∈ Z.support, SA Uℝ c) → SuppIn Z' (𝔇.F s) → RelCycle 𝔇.q Z' (𝔇.D ∩ 𝔇.F s) →
      HomC (𝔇.F s) (𝔇.D ∩ 𝔇.F s) Z Z' → perVc 𝔇 Z = fibPerC 𝔇 Z')
    (hR : FaceRetrHyp 𝔇)
    (hT : ∀ r : ℚ, 0 < r → (((r : ℝ) : ℂ))⁻¹ ∉ E₁ → ∀ Z' : Chain 𝔇.q 𝔇.N,
      SuppIn Z' (𝔇.F (((r : ℝ) : ℂ))⁻¹) → RelCycle 𝔇.q Z' (𝔇.D ∩ 𝔇.F (((r : ℝ) : ℂ))⁻¹) →
      ∃ Z : Chain 𝔇.q 𝔇.N, RelCycC 𝔇.q Z (𝔇.F (((r : ℝ) : ℂ))⁻¹)
          (𝔇.D ∩ 𝔇.F (((r : ℝ) : ℂ))⁻¹) ∧ (∀ c ∈ Z.support, SA ∅ c) ∧
        BdryInFaces 𝔇 𝔇.q Z ∧ HomC (𝔇.F (((r : ℝ) : ℂ))⁻¹) (𝔇.D ∩ 𝔇.F (((r : ℝ) : ℂ))⁻¹) Z Z') :
    ChainCompHyp 𝔇 := by
  obtain ⟨E₂, hE₂, hS⟩ := smoothing_of_faceRetrHyp hR
  refine ⟨E₁ ∪ E₂, hE₁.union hE₂, fun s hs => hP s fun h => hs (Or.inl h),
    fun s hs Z hZ _ hf => hS s (fun h => hs (Or.inr h)) Z hZ hf, fun r hr hrE => ?_⟩
  exact hT r hr fun h => hrE (Or.inl h)

end SemialgMoments.ArithVar.VarN.RayTop
