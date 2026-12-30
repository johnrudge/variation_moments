module

public import SemialgMoments.Families.FormRay

/-!
# Transport along a ray, general degree: one continuous cycle for the whole ray

**`homCS_along_ray`**: let `T` be a Hardt trivialisation over a ray `t ↦ sr t`, `Z` a continuous
face-adapted relative cycle of `F_{sr rs}` and `κ` a transported family of classes over
`(0, b')`, with `Z` homologous to (every representative of) `κ rs`. Then for every `r ∈ (0, b')`
the Hardt image `T_{rs → r}(Z)` is homologous to every representative of `κ r`.

Proof: the set of `r` where this holds is open and closed in `(0, b')`. Near `r₀`,
`T_{rs → r}(Z) ~ φ_{sr r}(T_{rs → r₀}(Z))` (`shift_step`), the transported family is pushed by a
second trivialisation, which gives homologous cycles (`homCF_twoIso`), and push-forwards can be
inverted (`homCF_pullG`).
-/

@[expose] public section
noncomputable section

open Set Filter Topology Metric

namespace SemialgMoments.ArithVar.VarN

namespace FormTransport

open FormStokes FormPair RayTop TrivChains TrivHyp CubeDatum

variable {𝔇 : CubeDatum} {q : ℕ} {kp : Set ℝ} {sr : ℝ → ℂ} {b : ℝ}

theorem HomCS.transF {S T : Set (Fin 𝔇.N → ℂ)} {A B C : Chain q 𝔇.N} (h : HomCS 𝔇 S T A B)
    (h' : HomCF 𝔇 S T B C) : HomCS 𝔇 S T A C := by
  obtain ⟨k, h⟩ := h
  exact ⟨k, h.trans (h'.Sd_iter k)⟩

theorem relCycC_of_CRelF {s : ℂ} {Z : Chain q 𝔇.N} (h : Z ∈ CRelF 𝔇 q s) :
    RelCycC q Z (𝔇.F s) (𝔇.D ∩ 𝔇.F s) := by
  cases q with
  | zero => exact suppInC_of_suppIn h.1
  | succ p => exact ⟨suppInC_of_suppIn h.1, suppInC_of_suppIn h.2⟩

theorem Sd_iter_mem_CRelF {s : ℂ} (k : ℕ) {Z : Chain q 𝔇.N} (h : Z ∈ CRelF 𝔇 q s) :
    Sd^[k] Z ∈ CRelF 𝔇 q s := ⟨suppIn_Sd_iter k h.1, relCycle_Sd_iter k h.2⟩

/-- The statement along the ray. -/
def RayRel (H : HardtRay 𝔇 kp sr b) (rs : ℝ) (Z : Chain q 𝔇.N) (κ : ∀ r, LamF 𝔇 q (sr r))
    (r : ℝ) : Prop :=
  ∀ Z' (h : Z' ∈ CRelF 𝔇 q (sr r)), κ r = clsF Z' h →
    HomCS 𝔇 (𝔇.F (sr r)) (𝔇.D ∩ 𝔇.F (sr r)) (TrivChains.push (H.T rs r) Z) Z'

theorem rayRel_of_one {H : HardtRay 𝔇 kp sr b} {rs r : ℝ} {Z : Chain q 𝔇.N}
    {κ : ∀ r, LamF 𝔇 q (sr r)} {Z₀ : Chain q 𝔇.N} {h₀ : Z₀ ∈ CRelF 𝔇 q (sr r)}
    (hκ : κ r = clsF Z₀ h₀)
    (h : HomCS 𝔇 (𝔇.F (sr r)) (𝔇.D ∩ 𝔇.F (sr r)) (TrivChains.push (H.T rs r) Z) Z₀) :
    RayRel H rs Z κ r := fun Z' h' hκ' =>
  HomCS.transF h (homCF_of_clsF_eq (hκ.symm.trans hκ'))

/-- The local data at `r₀` used in both directions of the clopen argument. -/
theorem local_data (H : HardtRay 𝔇 kp sr b) {b' : ℝ} {κ : ∀ r, LamF 𝔇 q (sr r)}
    (hκ : IsTransportF 𝔇 sr (Ioo 0 b') κ) {r₀ : ℝ} (hr₀ : r₀ ∈ Ioo 0 b')
    (hL : ∃ ρ > 0, LTF 𝔇 (sr r₀) ρ) :
    ∃ ρ > 0, LTF 𝔇 (sr r₀) ρ ∧ ∃ (Kt : Set (Fin 𝔇.N → ℂ)) (It : Iso 𝔇 (sr r₀) ρ Kt),
      IsoFace It ∧ ∃ Z₀ : Chain q 𝔇.N, ∃ h₀ : Z₀ ∈ CRelF 𝔇 q (sr r₀), κ r₀ = clsF Z₀ h₀ ∧
        chainImg Z₀ = Kt ∧ IsCompact Kt ∧
        IsCompact ((fun p : ℂ × (Fin 𝔇.N → ℂ) => It.φ p.1 p.2) ''
          (closedBall (sr r₀) (ρ / 2) ×ˢ Kt)) ∧
        ((fun p : ℂ × (Fin 𝔇.N → ℂ) => It.φ p.1 p.2) ''
          (closedBall (sr r₀) (ρ / 2) ×ˢ Kt)) ⊆ 𝔇.Y ∧
        ∀ᶠ r in 𝓝 r₀, r ∈ Ioo 0 b' ∧
          ∃ h : TrivChains.push (It.φ (sr r)) Z₀ ∈ CRelF 𝔇 q (sr r), κ r = clsF _ h := by
  obtain ⟨ρL, hρL, hLT⟩ := hL
  obtain ⟨ρt, hρt, K, I, hIf, Z₀, h₀, hZ₀K, hκ₀, hev⟩ := hκ r₀ hr₀
  set ρ := min ρL ρt with hρdef
  have hρ : 0 < ρ := lt_min hρL hρt
  have hZK : chainImg Z₀ ⊆ K := by
    intro y hy
    simp only [chainImg, mem_iUnion] at hy
    obtain ⟨c, hc, x, hx, rfl⟩ := hy
    exact hZ₀K c hc x hx
  set It := (I.shrink (min_le_right ρL ρt)).restrict hZK with hItdef
  have hItf : IsoFace It := isoFace_restrict (isoFace_shrink hIf _) hZK
  have hKc : IsCompact (chainImg Z₀) := isCompact_chainImg (suppInC_of_suppIn h₀.1)
  have himc : IsCompact ((fun p : ℂ × (Fin 𝔇.N → ℂ) => It.φ p.1 p.2) ''
      (closedBall (sr r₀) (ρ / 2) ×ˢ chainImg Z₀)) :=
    ((isCompact_closedBall _ _).prod hKc).image It.smooth.continuous
  have himY : ((fun p : ℂ × (Fin 𝔇.N → ℂ) => It.φ p.1 p.2) ''
      (closedBall (sr r₀) (ρ / 2) ×ˢ chainImg Z₀)) ⊆ 𝔇.Y := by
    rintro _ ⟨⟨a, y⟩, ⟨ha, hy⟩, rfl⟩
    refine It.memY a ?_ y hy
    rw [mem_ball]; rw [mem_closedBall] at ha; linarith
  refine ⟨ρ, hρ, hLT.mono (min_le_left _ _), chainImg Z₀, It, hItf, Z₀, h₀, hκ₀, rfl, hKc, himc,
    himY, ?_⟩
  filter_upwards [hev, Ioo_mem_nhds hr₀.1 hr₀.2] with r hr hrJ
  obtain ⟨-, h, hκr⟩ := hr hrJ
  exact ⟨hrJ, h, hκr⟩

/-- **One continuous cycle along the whole ray.** -/
theorem homCS_along_ray (H : HardtRay 𝔇 kp sr b) (hsr : ContinuousOn sr (Ioo 0 b)) {b' : ℝ}
    (hb'b : b' ≤ b) (hL : ∀ r ∈ Ioo 0 b', ∃ ρ > 0, LTF 𝔇 (sr r) ρ) {rs : ℝ}
    (hrs : rs ∈ Ioo 0 b') {Z : Chain q 𝔇.N}
    (hZ : RelCycC q Z (𝔇.F (sr rs)) (𝔇.D ∩ 𝔇.F (sr rs))) (hZf : BdryInFaces 𝔇 q Z)
    {κ : ∀ r, LamF 𝔇 q (sr r)} (hκ : IsTransportF 𝔇 sr (Ioo 0 b') κ)
    (hbase : ∀ Z' (h : Z' ∈ CRelF 𝔇 q (sr rs)), κ rs = clsF Z' h →
      HomCS 𝔇 (𝔇.F (sr rs)) (𝔇.D ∩ 𝔇.F (sr rs)) Z Z') :
    ∀ r ∈ Ioo 0 b', RayRel H rs Z κ r := by
  classical
  have hsub : ∀ r ∈ Ioo 0 b', r ∈ Ioo 0 b := fun r hr => ⟨hr.1, hr.2.trans_le hb'b⟩
  have hrsb := hsub rs hrs
  set A : ℝ → Chain q 𝔇.N := fun r => TrivChains.push (H.T rs r) Z with hA
  have hArel : ∀ r ∈ Ioo 0 b', RelCycC q (A r) (𝔇.F (sr r)) (𝔇.D ∩ 𝔇.F (sr r)) := fun r hr =>
    H.relCycC hrsb (hsub r hr) hZ
  have hAg : ∀ r ∈ Ioo 0 b', BdryGood 𝔇 q (A r) := fun r hr =>
    bdryGood_of_inFaces (H.bdryInFaces hrsb (hsub r hr) hZ hZf)
  -- openness of both sets
  have hopen : ∀ r₀ ∈ Ioo 0 b', RayRel H rs Z κ r₀ →
      ∀ᶠ r in 𝓝 r₀, r ∈ Ioo 0 b' ∧ RayRel H rs Z κ r := by
    intro r₀ hr₀ hP
    obtain ⟨ρ, hρ, hLT, Kt, It, hItf, Z₀, h₀, hκ₀, hKt, hKtc, himc, himY, hev⟩ :=
      local_data H hκ hr₀ (hL r₀ hr₀)
    obtain ⟨k, e, d, he, hd, hg, hed⟩ := hP Z₀ h₀ hκ₀
    set K₁ := (fun p : ℂ × (Fin 𝔇.N → ℂ) => It.φ p.1 p.2) ''
      (closedBall (sr r₀) (ρ / 2) ×ˢ Kt) ∪ chainImg e ∪ chainImg d with hK₁
    have hK₁c : IsCompact K₁ := (himc.union (isCompact_chainImg he)).union (isCompact_chainImg hd)
    have hK₁Y : K₁ ⊆ 𝔇.Y := by
      rintro y ((hy | hy) | hy)
      · exact himY hy
      · exact (chainImg_sub he hy).1
      · exact (chainImg_sub hd hy).2.1
    obtain ⟨K, hKc, hKY, hK₁K, hAK, I, hIf, δ, hδ, hstep⟩ :=
      shift_step H hsr hrsb (hsub r₀ hr₀) hZ hZf hρ hLT hK₁c hK₁Y
    have hsrc : ContinuousAt sr r₀ := hsr.continuousAt (Ioo_mem_nhds (hsub r₀ hr₀).1
      (hsub r₀ hr₀).2)
    have hball2 : ∀ᶠ r in 𝓝 r₀, sr r ∈ ball (sr r₀) (ρ / 2) :=
      hsrc.eventually (ball_mem_nhds _ (half_pos hρ))
    have hδn : ∀ᶠ r in 𝓝 r₀, |r - r₀| < δ := by
      filter_upwards [Metric.ball_mem_nhds r₀ hδ] with r hr
      rwa [mem_ball, Real.dist_eq] at hr
    filter_upwards [hev, hball2, hδn] with r ⟨hrJ, hCr, hκr⟩ hr2 hrδ
    refine ⟨hrJ, ?_⟩
    obtain ⟨-, hab, h1⟩ := hstep r hrδ
    -- the homology at `r₀`, inside `K`
    have h2 : HomCF 𝔇 (𝔇.F (sr r₀) ∩ K) (𝔇.D ∩ 𝔇.F (sr r₀) ∩ K) (A r₀) (Sd^[k] Z₀) :=
      ⟨e, d, suppInC_inter_img he fun c hc x hx =>
          hK₁K (Or.inl (Or.inr (mem_chainImg hc hx))),
        suppInC_inter_img hd fun c hc x hx => hK₁K (Or.inr (mem_chainImg hc hx)), hg, hed⟩
    have h3 := homCF_iso_pushF I hIf hρ hab h2
    rw [push_Sd_iter] at h3
    have hseg : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ Kt, It.φ (seg (sr r₀) (sr r) t) y ∈ K := by
      intro t ht y hy
      refine hK₁K (Or.inl (Or.inl ⟨(seg (sr r₀) (sr r) t, y), ⟨?_, hy⟩, rfl⟩))
      exact ball_subset_closedBall (seg_mem_ball hr2 ht)
    have h4 := homCF_twoIso I It hρ hab hseg h₀ fun c hc x hx => hKt ▸ mem_chainImg hc hx
    intro Z' h' hκ'
    have h5 : HomCF 𝔇 (𝔇.F (sr r)) (𝔇.D ∩ 𝔇.F (sr r))
        (TrivChains.push (It.φ (sr r)) Z₀) Z' := homCF_of_clsF_eq (hκr.symm.trans hκ')
    exact ⟨k, h1.symm.trans (h3.trans ((h4.trans h5).Sd_iter k))⟩
  have hclosed : ∀ r₀ ∈ Ioo 0 b', ¬ RayRel H rs Z κ r₀ →
      ∀ᶠ r in 𝓝 r₀, r ∈ Ioo 0 b' ∧ ¬ RayRel H rs Z κ r := by
    intro r₀ hr₀ hP
    obtain ⟨ρ, hρ, hLT, Kt, It, hItf, Z₀, h₀, hκ₀, hKt, hKtc, himc, himY, hev⟩ :=
      local_data H hκ hr₀ (hL r₀ hr₀)
    set K₁ := (fun p : ℂ × (Fin 𝔇.N → ℂ) => It.φ p.1 p.2) ''
      (closedBall (sr r₀) (ρ / 2) ×ˢ Kt) ∪ Kt with hK₁
    have hK₁c : IsCompact K₁ := himc.union hKtc
    have hK₁Y : K₁ ⊆ 𝔇.Y := by
      rintro y (hy | hy)
      · exact himY hy
      · rw [← hKt] at hy; exact (chainImg_sub (suppInC_of_suppIn h₀.1) hy).1
    obtain ⟨K, hKc, hKY, hK₁K, hAK, I, hIf, δ, hδ, hstep⟩ :=
      shift_step H hsr hrsb (hsub r₀ hr₀) hZ hZf hρ hLT hK₁c hK₁Y
    have hsrc : ContinuousAt sr r₀ := hsr.continuousAt (Ioo_mem_nhds (hsub r₀ hr₀).1
      (hsub r₀ hr₀).2)
    have hball2 : ∀ᶠ r in 𝓝 r₀, sr r ∈ ball (sr r₀) (ρ / 2) :=
      hsrc.eventually (ball_mem_nhds _ (half_pos hρ))
    have hδn : ∀ᶠ r in 𝓝 r₀, |r - r₀| < δ := by
      filter_upwards [Metric.ball_mem_nhds r₀ hδ] with r hr
      rwa [mem_ball, Real.dist_eq] at hr
    filter_upwards [hev, hball2, hδn] with r ⟨hrJ, hCr, hκr⟩ hr2 hrδ
    refine ⟨hrJ, fun hPr => hP ?_⟩
    obtain ⟨-, hab, h1⟩ := hstep r hrδ
    obtain ⟨k, hk⟩ := hPr _ hCr hκr
    have hseg : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ Kt, It.φ (seg (sr r₀) (sr r) t) y ∈ K := by
      intro t ht y hy
      refine hK₁K (Or.inl ⟨(seg (sr r₀) (sr r) t, y), ⟨?_, hy⟩, rfl⟩)
      exact ball_subset_closedBall (seg_mem_ball hr2 ht)
    have h4 := homCF_twoIso I It hρ hab hseg h₀ fun c hc x hx => hKt ▸ mem_chainImg hc hx
    have h6 : HomCF 𝔇 (𝔇.F (sr r)) (𝔇.D ∩ 𝔇.F (sr r))
        (TrivChains.push (I.φ (sr r)) (A r₀))
        (TrivChains.push (I.φ (sr r)) (Sd^[k] Z₀)) := by
      rw [push_Sd_iter]
      exact h1.trans (hk.trans (h4.Sd_iter k).symm)
    obtain ⟨e, d, he, hd, hg, hed⟩ := h6
    have hZ₀K : ∀ c ∈ Z₀.support, ∀ x ∈ cube q, c x ∈ K := fun c hc x hx =>
      hK₁K (Or.inr (hKt ▸ mem_chainImg hc hx))
    set KJ := (fun p : ℂ × (Fin 𝔇.N → ℂ) => I.φ p.1 p.2) ''
      (closedBall (sr r₀) (ρ / 2) ×ˢ K) ∪ chainImg e ∪ chainImg d with hKJ
    have hKJc : IsCompact KJ :=
      ((((isCompact_closedBall _ _).prod hKc).image I.smooth.continuous).union
        (isCompact_chainImg he)).union (isCompact_chainImg hd)
    have hKJY : KJ ⊆ 𝔇.Y := by
      rintro y ((⟨⟨a, y'⟩, ⟨ha, hy'⟩, rfl⟩ | hy) | hy)
      · refine I.memY a ?_ y' hy'
        rw [mem_ball]; rw [mem_closedBall] at ha; linarith
      · exact (chainImg_sub he hy).1
      · exact (chainImg_sub hd hy).2.1
    obtain ⟨Jt, hJf⟩ := hLT KJ hKJc hKJY
    have hpull := homCF_pullG I Jt hIf hJf hρ hab
      (fun t ht y hy => Or.inl (Or.inl ⟨(seg (sr r₀) (sr r) t, y),
        ⟨ball_subset_closedBall (seg_mem_ball hr2 ht), hy⟩, rfl⟩))
      (hArel r₀ hr₀) (hAg r₀ hr₀) hAK
      (relCycC_of_CRelF (Sd_iter_mem_CRelF k h₀)) (bdryGood_of_smooth (suppIn_Sd_iter k h₀.1))
      (fun c hc x hx => by
        obtain ⟨c₀, hc₀, j, hj, rfl⟩ := mem_support_Sd_iter k hc
        exact hZ₀K c₀ hc₀ _ (cell_mem_cube hj hx))
      ⟨e, d, suppInC_inter_img he fun c hc x hx => Or.inl (Or.inr (mem_chainImg hc hx)),
        suppInC_inter_img hd fun c hc x hx => Or.inr (mem_chainImg hc hx), hg, hed⟩
    exact rayRel_of_one hκ₀ ⟨k, hpull⟩
  -- connectedness
  set U := {r | r ∈ Ioo 0 b' ∧ RayRel H rs Z κ r} with hU
  set V := {r | r ∈ Ioo 0 b' ∧ ¬ RayRel H rs Z κ r} with hV
  have hUo : IsOpen U := isOpen_iff_mem_nhds.2 fun r₀ hr₀ => hopen r₀ hr₀.1 hr₀.2
  have hVo : IsOpen V := isOpen_iff_mem_nhds.2 fun r₀ hr₀ => hclosed r₀ hr₀.1 hr₀.2
  have hUV : Disjoint U V := Set.disjoint_left.2 fun r hu hv => hv.2 hu.2
  have hcover : Ioo 0 b' ⊆ U ∪ V := fun r hr => by
    by_cases h : RayRel H rs Z κ r
    · exact Or.inl ⟨hr, h⟩
    · exact Or.inr ⟨hr, h⟩
  have hrsU : rs ∈ U := by
    refine ⟨hrs, fun Z' h' hκ' => ?_⟩
    exact (homCF_push_of_eqOn hZ hZf inter_subset_right fun y hy =>
      H.id rs hrsb y hy).transS (hbase Z' h' hκ')
  have := isPreconnected_Ioo.subset_left_of_subset_union hUo hVo hUV hcover ⟨rs, hrs, hrsU⟩
  exact fun r hr => (this hr).2

end FormTransport

end SemialgMoments.ArithVar.VarN
