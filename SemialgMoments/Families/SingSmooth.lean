module

public import SemialgMoments.Families.Pinch

/-!
# Bernstein smoothing into a set with a face-preserving retraction

`smoothingP`: the smoothing theorem of `Smooth2` (`smoothing_of_retr`) for any `S ⊆ Y` with a
retraction `PRetr 𝔇 S V`: a continuous relative cycle of `(S, D ∩ S)` in `V` whose boundary cubes
lie in single faces is continuously homologous to a smooth one.
-/

@[expose] public section
noncomputable section

open Set Filter Topology Metric

namespace SemialgMoments.ArithVar.VarN.RayTop.Sing

open CubeDatum TrivChains SemialgMoments.Families.Bern
open OAI.NumberTheory.Transcendence.Geo OAI.NumberTheory.Transcendence.Geo.SA

variable {𝔇 : CubeDatum}

theorem smoothingP_succ {p : ℕ} {S V : Set (Fin 𝔇.N → ℂ)} (R : PRetr 𝔇 S V) (hSY : S ⊆ 𝔇.Y)
    {Z : Chain (p + 1) 𝔇.N} (hZ : RelCycC (p + 1) Z (S) (𝔇.D ∩ S))
    (hZV : chainImg Z ⊆ V) (hf : BdryInFaces 𝔇 (p + 1) Z) :
    ∃ W' : Chain (p + 1) 𝔇.N, SuppIn W' (S) ∧ RelCycle (p + 1) W' (𝔇.D ∩ S) ∧
      BdryInFaces 𝔇 (p + 1) W' ∧ HomC (S) (𝔇.D ∩ S) Z W' := by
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
      R.π ((1 - t) • c' x + t • bern n c' x) ∈ 𝔇.D ∩ S := fun c' hc' x hx t ht => by
    obtain ⟨j, ε, hε, hc1, hc2⟩ := inFace_bern (hf c' hc') n hn
    have hz : 𝔇.z ((1 - t) • c' x + t • bern n c' x) j = ε := by
      simp only [CubeDatum.z, Pi.add_apply, Pi.smul_apply, Complex.real_smul] at hc1 hc2 ⊢
      rw [hc1 x hx, hc2 x]; push_cast; ring
    have hV := hsegb c' hc' x hx t ht
    have hF := R.mem _ hV
    exact ⟨⟨hSY hF, j, by rcases hε with rfl | rfl <;> simp [R.face _ hV j _ (by simp) hz]⟩, hF⟩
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
  have hH : HomC (S) (𝔇.D ∩ S) (TrivChains.push R.π Z)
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
  have hZ' : RelCycC (p + 1) Z (S ∩ V) ((𝔇.D ∩ S) ∩ V) :=
    RelCycC.inter (S := S) (T := 𝔇.D ∩ S) ⟨hZs, hbZ⟩ hZV'
  have hP : HomC (S ∩ V) ((𝔇.D ∩ S) ∩ V) (TrivChains.push R.π Z) Z :=
    homC_push_of_eqOn hZ' (inter_subset_inter_left _ inter_subset_right)
      fun y hy => R.id y hy.2 hy.1
  refine ⟨TrivChains.push R.π (bernC n Z), ?_, ?_, ?_,
    (hP.mono inter_subset_left inter_subset_left).symm.trans hH⟩
  · intro c' hc'
    obtain ⟨c₁, hc₁, rfl⟩ := mem_support_push hc'
    obtain ⟨c, hc, rfl⟩ := mem_support_opC hc₁
    refine ⟨R.smooth.comp (contDiff_bern n c), fun x hx => R.mem _ ?_⟩
    simpa using hseg c hc x hx 1 ⟨zero_le_one, le_rfl⟩
  · show SuppIn (bdry (TrivChains.push R.π (bernC n Z))) (𝔇.D ∩ S)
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
theorem smoothingP_zero {S V : Set (Fin 𝔇.N → ℂ)} (R : PRetr 𝔇 S V) (hSY : S ⊆ 𝔇.Y)
    {Z : Chain 0 𝔇.N} (hZ : RelCycC 0 Z (S) (𝔇.D ∩ S)) (hZV : chainImg Z ⊆ V) :
    ∃ W' : Chain 0 𝔇.N, SuppIn W' (S) ∧ RelCycle 0 W' (𝔇.D ∩ S) ∧
      HomC (S) (𝔇.D ∩ S) Z W' := by
  classical
  have hZs : SuppInC Z (S) := hZ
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
  have hH : HomC (S) (𝔇.D ∩ S) (TrivChains.push R.π Z)
      (TrivChains.push R.π (bernC n Z)) := by
    refine ⟨homChain (bern n) R.π Z, 0, ?_, suppInC_zero _, ?_⟩
    · intro c' hc'
      obtain ⟨c, hc, rfl⟩ := mem_support_homChain hc'
      refine ⟨hcontH c (hZs c hc).1, fun v hv => R.mem _ ?_⟩
      exact hseg c hc _ (tail_mem_cube hv) _ (zero_mem_Icc_of_cube hv)
    · rw [bdry_homChain0]; simp only [bernC, add_zero]
  have hZV' : ∀ c ∈ Z.support, ∀ x ∈ cube 0, c x ∈ V := fun c hc x hx =>
    hηV (self_subset_cthickening _ (himg c hc x hx))
  have hZ' : RelCycC 0 Z (S ∩ V) ((𝔇.D ∩ S) ∩ V) :=
    RelCycC.inter (S := S) (T := 𝔇.D ∩ S) hZ hZV'
  have hP : HomC (S ∩ V) ((𝔇.D ∩ S) ∩ V) (TrivChains.push R.π Z) Z :=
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
theorem smoothingP {q : ℕ} {S V : Set (Fin 𝔇.N → ℂ)} (R : PRetr 𝔇 S V) (hSY : S ⊆ 𝔇.Y)
    {Z : Chain q 𝔇.N} (hZ : RelCycC q Z (S) (𝔇.D ∩ S)) (hZV : chainImg Z ⊆ V)
    (hf : BdryInFaces 𝔇 q Z) :
    ∃ W' : Chain q 𝔇.N, SuppIn W' (S) ∧ RelCycle q W' (𝔇.D ∩ S) ∧
      HomC (S) (𝔇.D ∩ S) Z W' := by
  cases q with
  | zero => exact smoothingP_zero R hSY hZ hZV
  | succ p =>
    obtain ⟨W', h1, h2, -, h3⟩ := smoothingP_succ R hSY hZ hZV hf
    exact ⟨W', h1, h2, h3⟩

end SemialgMoments.ArithVar.VarN.RayTop.Sing
