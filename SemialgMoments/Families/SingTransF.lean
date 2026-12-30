module

public import SemialgMoments.Families.SingPerF
public import SemialgMoments.Families.FormFinal

/-!
# Transported families of singular classes of the fibre pair

* `IsTransportFS`: near each parameter, the classes `η_r ∈ H_q(F_{s(r)}, F_{s(r)} ∩ D; ℤ)`
  (singular homology) are the images `[Ψ_{s(r)}(c)]` of one compact representative `c` under a
  local trivialisation `Ψ` of `(Y, D, F_s)` (Section `trivial` of the manuscript);
* `relS_twoIso`, `relS_pull`: two local trivialisations induce the same map, and a local
  trivialisation is injective on classes (it is a homotopy equivalence of pairs);
* `clsS_along_ray`: the Hardt images of one semialgebraic cycle represent the transported family
  along the whole ray.
-/

@[expose] public section
noncomputable section

open Set Filter Topology Metric MeasureTheory

namespace SemialgMoments.ArithVar.VarN.RayTop.Sing

open CubeDatum TrivChains TrivHyp CubHom FormStokes FormPair FormTransport

variable {𝔇 : CubeDatum} {q : ℕ}

variable (𝔇) in
/-- **A transported family of singular classes of the fibre pair** along `r ↦ s(r)`, `r ∈ J`:
near each `r₀` the classes `η_r` are the images `[Ψ_{s(r)}(c)]` of one compact representative
`c` of `η_{r₀}` under a local trivialisation `Ψ` of `(Y, D, F_s)` near `s(r₀)`. -/
def IsTransportFS (sr : ℝ → ℂ) (J : Set ℝ) (η : ∀ r, Hs (𝔇.F (sr r)) 𝔇.D q) : Prop :=
  ∀ r₀ ∈ J, ∃ ρ > 0, ∃ K : Set (Fin 𝔇.N → ℂ), ∃ I : Iso 𝔇 (sr r₀) ρ K,
    ∃ Z₀ : Chain q 𝔇.N, ∃ h₀ : RelD 𝔇 q Z₀ (𝔇.F (sr r₀)),
      (∀ c ∈ Z₀.support, ∀ x ∈ cube q, c x ∈ K) ∧ η r₀ = clsS 𝔇.D _ (ΦS_relD h₀) ∧
      ∀ᶠ r in 𝓝 r₀, r ∈ J → sr r ∈ ball (sr r₀) ρ ∧
        ∃ h : RelD 𝔇 q (TrivChains.push (I.φ (sr r)) Z₀) (𝔇.F (sr r)),
          η r = clsS 𝔇.D _ (ΦS_relD h)

theorem IsTransportFS.mono {sr : ℝ → ℂ} {J J' : Set ℝ} {η : ∀ r, Hs (𝔇.F (sr r)) 𝔇.D q}
    (h : IsTransportFS 𝔇 sr J η) (hJ : J' ⊆ J) : IsTransportFS 𝔇 sr J' η := by
  intro r₀ hr₀
  obtain ⟨ρ, hρ, K, I, Z₀, h₀, hK, hη, hev⟩ := h r₀ (hJ hr₀)
  exact ⟨ρ, hρ, K, I, Z₀, h₀, hK, hη, hev.mono fun r hr hr' => hr (hJ hr')⟩

/-! ## Local trivialisations on classes -/

variable {s₀ : ℂ} {ρ : ℝ}

theorem iso_F {K : Set (Fin 𝔇.N → ℂ)} (I : Iso 𝔇 s₀ ρ K) (hρ : 0 < ρ) {u v w : ℂ}
    (hu : u ∈ ball s₀ ρ) (hv : v ∈ ball s₀ ρ) (hw : v + (u - s₀) = w) {y : Fin 𝔇.N → ℂ}
    (hyK : y ∈ K) (hy : y ∈ 𝔇.F v) : I.φ u y ∈ 𝔇.F w :=
  hw ▸ iso_mapsF I hρ hu hv hyK hy

theorem continuous_iso {K : Set (Fin 𝔇.N → ℂ)} (I : Iso 𝔇 s₀ ρ K) (u : ℂ) :
    Continuous (I.φ u) :=
  I.smooth.continuous.comp (continuous_const.prodMk continuous_id)

theorem iso_mapsF0 {K : Set (Fin 𝔇.N → ℂ)} (I : Iso 𝔇 s₀ ρ K) (hρ : 0 < ρ) {u : ℂ}
    (hu : u ∈ ball s₀ ρ) : ∀ y ∈ 𝔇.F s₀ ∩ K, I.φ u y ∈ 𝔇.F u := fun y hy =>
  iso_F I hρ hu (mem_ball_self hρ) (by ring) hy.2 hy.1

theorem iso_mapsD0 {K : Set (Fin 𝔇.N → ℂ)} (I : Iso 𝔇 s₀ ρ K) (hρ : 0 < ρ) {u : ℂ}
    (hu : u ∈ ball s₀ ρ) : ∀ y ∈ 𝔇.D ∩ (𝔇.F s₀ ∩ K), I.φ u y ∈ 𝔇.D ∩ 𝔇.F u := fun y hy =>
  ⟨I.memD u hu y hy.2.2 hy.1, iso_mapsF0 I hρ hu y hy.2⟩

theorem relD_isoPush {K : Set (Fin 𝔇.N → ℂ)} (I : Iso 𝔇 s₀ ρ K) (hρ : 0 < ρ) {u : ℂ}
    (hu : u ∈ ball s₀ ρ) {X : Chain q 𝔇.N} (hX : RelD 𝔇 q X (𝔇.F s₀ ∩ K)) :
    RelD 𝔇 q (TrivChains.push (I.φ u) X) (𝔇.F u) :=
  relD_push hX (continuous_iso I u).continuousOn (iso_mapsF0 I hρ hu) (iso_mapsD0 I hρ hu)

theorem relS_isoPush {K : Set (Fin 𝔇.N → ℂ)} (I : Iso 𝔇 s₀ ρ K) (hρ : 0 < ρ) {u : ℂ}
    (hu : u ∈ ball s₀ ρ) {X Y : Chain q 𝔇.N} (hX : SuppInC X (𝔇.F s₀ ∩ K))
    (hY : SuppInC Y (𝔇.F s₀ ∩ K)) (h : RelS (𝔇.F s₀ ∩ K) X Y) :
    RelS (𝔇.F u) (TrivChains.push (I.φ u) X) (TrivChains.push (I.φ u) Y) :=
  relS_push hX hY h (continuous_iso I u).continuousOn (iso_mapsF0 I hρ hu) (iso_mapsD0 I hρ hu)

/-- **Two local trivialisations induce the same map on classes.** -/
theorem relS_twoIso {K K' : Set (Fin 𝔇.N → ℂ)} (I : Iso 𝔇 s₀ ρ K) (I' : Iso 𝔇 s₀ ρ K')
    (hρ : 0 < ρ) {a : ℂ} (ha : a ∈ ball s₀ ρ)
    (hK : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ K', I'.φ (seg s₀ a t) y ∈ K)
    {X : Chain q 𝔇.N} (hX : RelD 𝔇 q X (𝔇.F s₀ ∩ K')) :
    RelS (𝔇.F a) (TrivChains.push (I.φ a) X) (TrivChains.push (I'.φ a) X) := by
  set H : ℝ → (Fin 𝔇.N → ℂ) → (Fin 𝔇.N → ℂ) :=
    fun t y => I.φ (seg s₀ a (1 - t)) (I'.φ (seg s₀ a t) y) with hH
  have h0 : H 0 = I.φ a := by funext y; simp [hH, seg, I'.init]
  have h1 : H 1 = I'.φ a := by funext y; simp [hH, seg, I.init]
  have hcont : Continuous fun p : ℝ × (Fin 𝔇.N → ℂ) => H p.1 p.2 := by
    have hs := (contDiff_seg s₀ a).continuous
    exact I.smooth.continuous.comp ((hs.comp (continuous_const.sub continuous_fst)).prodMk
      (I'.smooth.continuous.comp ((hs.comp continuous_fst).prodMk continuous_snd)))
  have hseg1 : ∀ t ∈ Icc (0 : ℝ) 1, seg s₀ a (1 - t) ∈ ball s₀ ρ := fun t ht =>
    seg_mem_ball ha ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hsum : ∀ t : ℝ, seg s₀ a t + (seg s₀ a (1 - t) - s₀) = a := fun t => by
    simp only [seg]; push_cast; ring
  have hF : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ 𝔇.F s₀ ∩ K', H t y ∈ 𝔇.F a := fun t ht y hy =>
    iso_F I hρ (hseg1 t ht) (seg_mem_ball ha ht) (hsum t) (hK t ht y hy.2)
      (iso_F I' hρ (seg_mem_ball ha ht) (mem_ball_self hρ) (by ring) hy.2 hy.1)
  have := relS_htpy hX hcont.continuousOn hF fun t ht y hy =>
    ⟨I.memD _ (hseg1 t ht) _ (hK t ht y hy.2.2) (I'.memD _ (seg_mem_ball ha ht) y hy.2.2 hy.1),
      hF t ht y hy.2⟩
  rwa [h0, h1] at this

/-- **A local trivialisation is injective on classes**: a class equality after pushing forward
to a nearby fibre pulls back. -/
theorem relS_pull {K : Set (Fin 𝔇.N → ℂ)} (hKc : IsCompact K) (hKY : K ⊆ 𝔇.Y)
    (I : Iso 𝔇 s₀ ρ K) (hρ : 0 < ρ) (hLT : LTF 𝔇 s₀ ρ) {a : ℂ} (ha : a ∈ ball s₀ (ρ / 2))
    {X Y : Chain q 𝔇.N} (hX : RelD 𝔇 q X (𝔇.F s₀ ∩ K)) (hY : RelD 𝔇 q Y (𝔇.F s₀ ∩ K))
    (h : RelS (𝔇.F a) (TrivChains.push (I.φ a) X) (TrivChains.push (I.φ a) Y)) :
    RelS (𝔇.F s₀) X Y := by
  have haρ : a ∈ ball s₀ ρ := ball_subset_ball (by linarith) ha
  have hXa := (relD_isoPush I hρ haρ hX).supp
  have hYa := (relD_isoPush I hρ haρ hY).supp
  obtain ⟨K₃, hK₃c, hK₃F, hXK₃, hYK₃, h₃⟩ := relS_local hXa hYa h
  set KJ := (fun p : ℂ × (Fin 𝔇.N → ℂ) => I.φ p.1 p.2) '' (closedBall s₀ (ρ / 2) ×ˢ K) ∪ K₃
    with hKJ
  have hcb : closedBall s₀ (ρ / 2) ⊆ ball s₀ ρ := closedBall_subset_ball (by linarith)
  have hKJc : IsCompact KJ :=
    (((isCompact_closedBall _ _).prod hKc).image I.smooth.continuous).union hK₃c
  have hKJY : KJ ⊆ 𝔇.Y := by
    rintro y (⟨⟨u, y'⟩, ⟨hu, hy'⟩, rfl⟩ | hy)
    · exact I.memY u (hcb hu) y' hy'
    · exact (hK₃F hy).1
  obtain ⟨Jt, -⟩ := hLT KJ hKJc hKJY
  set b₀ : ℂ := 2 * s₀ - a with hb₀
  have hb₀2 : b₀ ∈ ball s₀ (ρ / 2) := by
    rw [mem_ball, dist_eq_norm, hb₀, show 2 * s₀ - a - s₀ = -(a - s₀) by ring, norm_neg,
      ← dist_eq_norm]
    exact ha
  have hb₀ρ : b₀ ∈ ball s₀ ρ := ball_subset_ball (by linarith) hb₀2
  have hS3 : ∀ {Z : Chain q 𝔇.N}, SuppInC Z (𝔇.F a) → chainImg Z ⊆ K₃ →
      SuppInC Z (𝔇.F a ∩ K₃) := fun hZ hZK c hc =>
    ⟨(hZ c hc).1, fun x hx => ⟨(hZ c hc).2 x hx, hZK (mem_chainImg hc hx)⟩⟩
  have hw : a + (b₀ - s₀) = s₀ := by rw [hb₀]; ring
  have hback := relS_push (S' := 𝔇.F s₀) (hS3 hXa hXK₃) (hS3 hYa hYK₃) h₃
    (continuous_iso Jt b₀).continuousOn
    (fun y hy => iso_F Jt hρ hb₀ρ haρ hw (Or.inr hy.2) hy.1)
    (fun y hy => ⟨Jt.memD _ hb₀ρ _ (Or.inr hy.2.2) hy.1,
      iso_F Jt hρ hb₀ρ haρ hw (Or.inr hy.2.2) hy.2.1⟩)
  rw [push_comp, push_comp] at hback
  set G : ℝ → (Fin 𝔇.N → ℂ) → (Fin 𝔇.N → ℂ) :=
    fun t y => Jt.φ (seg s₀ b₀ t) (I.φ (seg s₀ a t) y) with hG
  have hG0 : G 0 = id := by funext y; simp [hG, seg, I.init, Jt.init]
  have hG1 : G 1 = Jt.φ b₀ ∘ I.φ a := by funext y; simp [hG, seg]
  have hGc : Continuous fun p : ℝ × (Fin 𝔇.N → ℂ) => G p.1 p.2 :=
    Jt.smooth.continuous.comp (((contDiff_seg s₀ b₀).continuous.comp continuous_fst).prodMk
      (I.smooth.continuous.comp (((contDiff_seg s₀ a).continuous.comp continuous_fst).prodMk
        continuous_snd)))
  have hsegc : ∀ t ∈ Icc (0 : ℝ) 1, seg s₀ a t ∈ closedBall s₀ (ρ / 2) := fun t ht =>
    ball_subset_closedBall (seg_mem_ball ha ht)
  have hsum : ∀ t : ℝ, seg s₀ a t + (seg s₀ b₀ t - s₀) = s₀ := fun t => by
    simp only [seg, hb₀]; ring
  have hGF : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ 𝔇.F s₀ ∩ K, G t y ∈ 𝔇.F s₀ := fun t ht y hy =>
    iso_F Jt hρ (seg_mem_ball hb₀ρ ht) (hcb (hsegc t ht)) (hsum t)
      (Or.inl ⟨(seg s₀ a t, y), ⟨hsegc t ht, hy.2⟩, rfl⟩)
      (iso_F I hρ (hcb (hsegc t ht)) (mem_ball_self hρ) (by ring) hy.2 hy.1)
  have hGD : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ 𝔇.D ∩ (𝔇.F s₀ ∩ K), G t y ∈ 𝔇.D ∩ 𝔇.F s₀ :=
    fun t ht y hy => ⟨Jt.memD _ (seg_mem_ball hb₀ρ ht) _
      (Or.inl ⟨(seg s₀ a t, y), ⟨hsegc t ht, hy.2.2⟩, rfl⟩)
      (I.memD _ (hcb (hsegc t ht)) _ hy.2.2 hy.1), hGF t ht y hy.2⟩
  have hXG := relS_htpy hX hGc.continuousOn hGF hGD
  have hYG := relS_htpy hY hGc.continuousOn hGF hGD
  rw [hG0, hG1, push_id] at hXG hYG
  exact hXG.trans (hback.trans hYG.symm)

/-! ## Along the ray -/

variable {kp : Set ℝ} {sr : ℝ → ℂ} {b : ℝ}

/-- The local data at `r₀` used in both directions of the clopen argument. -/
theorem ray_setup (H : HardtRay 𝔇 kp sr b) (hsr : ContinuousOn sr (Ioo 0 b)) {b' : ℝ}
    (hb'b : b' ≤ b) (hL : ∀ r ∈ Ioo 0 b', ∃ ρ > 0, LTF 𝔇 (sr r) ρ) {rs : ℝ}
    (hrs : rs ∈ Ioo 0 b') {Z : Chain q 𝔇.N}
    (hZ : RelCycC q Z (𝔇.F (sr rs)) (𝔇.D ∩ 𝔇.F (sr rs))) (hZf : BdryInFaces 𝔇 q Z)
    {η : ∀ r, Hs (𝔇.F (sr r)) 𝔇.D q} (hη : IsTransportFS 𝔇 sr (Ioo 0 b') η)
    {r₀ : ℝ} (hr₀ : r₀ ∈ Ioo 0 b') :
    ∃ Z₁ : Chain q 𝔇.N, ∃ h₁ : RelCycC q Z₁ (𝔇.F (sr r₀)) (𝔇.D ∩ 𝔇.F (sr r₀)),
      η r₀ = clsS 𝔇.D _ (ΦS_relD (relD_of_relCycC h₁)) ∧
      ∀ K₂ : Set (Fin 𝔇.N → ℂ), IsCompact K₂ → K₂ ⊆ 𝔇.Y →
      ∃ ρ > 0, LTF 𝔇 (sr r₀) ρ ∧ ∃ K : Set (Fin 𝔇.N → ℂ), IsCompact K ∧ K ⊆ 𝔇.Y ∧ K₂ ⊆ K ∧
        (∀ c ∈ (TrivChains.push (H.T rs r₀) Z).support, ∀ x ∈ cube q, c x ∈ K) ∧
        (∀ c ∈ Z₁.support, ∀ x ∈ cube q, c x ∈ K) ∧ ∃ I : Iso 𝔇 (sr r₀) ρ K,
        ∀ᶠ r in 𝓝 r₀, r ∈ Ioo 0 b' ∧ sr r ∈ ball (sr r₀) (ρ / 2) ∧
          RelS (𝔇.F (sr r)) (TrivChains.push (H.T rs r) Z)
            (TrivChains.push (I.φ (sr r)) (TrivChains.push (H.T rs r₀) Z)) ∧
          ∃ h : RelD 𝔇 q (TrivChains.push (I.φ (sr r)) Z₁) (𝔇.F (sr r)),
            η r = clsS 𝔇.D _ (ΦS_relD h) := by
  classical
  have hsub : ∀ r ∈ Ioo 0 b', r ∈ Ioo 0 b := fun r hr => ⟨hr.1, hr.2.trans_le hb'b⟩
  obtain ⟨ρt, hρt, Kt, It, Z₀, h₀, hZ₀K, hη₀, hev⟩ := hη r₀ hr₀
  obtain ⟨ρL, hρL, hLT⟩ := hL r₀ hr₀
  have hZ₁ : RelCycC q (J Z₀) (𝔇.F (sr r₀)) (𝔇.D ∩ 𝔇.F (sr r₀)) := relCycC_J h₀
  refine ⟨J Z₀, hZ₁, ?_, fun K₂ hK₂c hK₂Y => ?_⟩
  · rw [hη₀]
    exact (relS_clsS_iff _ _).2 (relS_J h₀.supp).symm
  set ρ := min ρL ρt with hρdef
  have hρ : 0 < ρ := lt_min hρL hρt
  have hZ₁s : SuppInC (J Z₀) (𝔇.F (sr r₀)) := hZ₁.supp
  have hZ₁Kt : chainImg (J Z₀) ⊆ Kt := by
    intro y hy
    simp only [chainImg, mem_iUnion] at hy
    obtain ⟨c', hc', x, hx, rfl⟩ := hy
    obtain ⟨c, hc, A, rfl⟩ := mem_support_J hc'
    exact hZ₀K c hc _ (prA_mem_cube A hx)
  set It' := (It.shrink (min_le_right ρL ρt)).restrict hZ₁Kt with hIt'
  have hKc1 : IsCompact (chainImg (J Z₀)) := isCompact_chainImg hZ₁s
  set Im := (fun p : ℂ × (Fin 𝔇.N → ℂ) => It'.φ p.1 p.2) ''
    (closedBall (sr r₀) (ρ / 2) ×ˢ chainImg (J Z₀)) with hIm
  have hcb : closedBall (sr r₀) (ρ / 2) ⊆ ball (sr r₀) ρ := closedBall_subset_ball (by linarith)
  have hImc : IsCompact Im := ((isCompact_closedBall _ _).prod hKc1).image It'.smooth.continuous
  have hImY : Im ⊆ 𝔇.Y := by
    rintro _ ⟨⟨u, y⟩, ⟨hu, hy⟩, rfl⟩
    exact It'.memY u (hcb hu) y hy
  set K₁ := Im ∪ chainImg (J Z₀) ∪ K₂ with hK₁
  have hK₁c : IsCompact K₁ := (hImc.union hKc1).union hK₂c
  have hK₁Y : K₁ ⊆ 𝔇.Y :=
    union_subset (union_subset hImY fun y hy => (chainImg_sub hZ₁s hy).1) hK₂Y
  obtain ⟨K, hKc, hKY, hK₁K, hAK, I, -, δ, hδ, hstep⟩ :=
    shift_step H hsr (hsub rs hrs) (hsub r₀ hr₀) hZ hZf hρ (hLT.mono (min_le_left _ _)) hK₁c hK₁Y
  have hZ₁K : ∀ c ∈ (J Z₀).support, ∀ x ∈ cube q, c x ∈ K := fun c hc x hx =>
    hK₁K (Or.inl (Or.inr (mem_chainImg hc hx)))
  refine ⟨ρ, hρ, hLT.mono (min_le_left _ _), K, hKc, hKY, fun y hy => hK₁K (Or.inr hy), hAK,
    hZ₁K, I, ?_⟩
  have hsrc : ContinuousAt sr r₀ :=
    hsr.continuousAt (Ioo_mem_nhds (hsub r₀ hr₀).1 (hsub r₀ hr₀).2)
  have hball2 : ∀ᶠ r in 𝓝 r₀, sr r ∈ ball (sr r₀) (ρ / 2) :=
    hsrc.eventually (ball_mem_nhds _ (half_pos hρ))
  have hδn : ∀ᶠ r in 𝓝 r₀, |r - r₀| < δ := by
    filter_upwards [Metric.ball_mem_nhds r₀ hδ] with r hr
    rwa [mem_ball, Real.dist_eq] at hr
  filter_upwards [hev, hball2, hδn, Ioo_mem_nhds hr₀.1 hr₀.2] with r hr hr2 hrδ hrJ
  obtain ⟨-, hab, h1⟩ := hstep r hrδ
  obtain ⟨-, hRt, hηr⟩ := hr hrJ
  have hrel1 : RelD 𝔇 q (J Z₀) (𝔇.F (sr r₀) ∩ K) :=
    relD_of_relCycC' (relCycC_inter hZ₁ hZ₁K) subset_rfl
  refine ⟨hrJ, hr2, (relS_of_homC h1.toHomC).symm, relD_isoPush I hρ hab hrel1, ?_⟩
  rw [hηr]
  refine (relS_clsS_iff _ _).2 ?_
  have e1 : RelS (𝔇.F (sr r)) (TrivChains.push (It.φ (sr r)) Z₀)
      (TrivChains.push (It'.φ (sr r)) (J Z₀)) := by
    have := (relS_J hRt.supp).symm
    rw [← push_J] at this
    exact this
  have hseg : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ chainImg (J Z₀),
      It'.φ (seg (sr r₀) (sr r) t) y ∈ K := fun t ht y hy =>
    hK₁K (Or.inl (Or.inl ⟨(seg (sr r₀) (sr r) t, y),
      ⟨ball_subset_closedBall (seg_mem_ball hr2 ht), hy⟩, rfl⟩))
  have e2 := relS_twoIso I It' hρ hab hseg
    (relD_of_relCycC' (relCycC_inter hZ₁ fun c hc x hx => mem_chainImg hc hx) subset_rfl)
  exact e1.trans e2.symm

/-- **One continuous cycle along the whole ray**: if the class `η_{rs}` is represented by `Z`,
then `η_r` is represented by the Hardt image of `Z`, for every `r` on the ray. -/
theorem clsS_along_ray (H : HardtRay 𝔇 kp sr b) (hsr : ContinuousOn sr (Ioo 0 b)) {b' : ℝ}
    (hb'b : b' ≤ b) (hL : ∀ r ∈ Ioo 0 b', ∃ ρ > 0, LTF 𝔇 (sr r) ρ) {rs : ℝ}
    (hrs : rs ∈ Ioo 0 b') {Z : Chain q 𝔇.N}
    (hZ : RelCycC q Z (𝔇.F (sr rs)) (𝔇.D ∩ 𝔇.F (sr rs))) (hZf : BdryInFaces 𝔇 q Z)
    {η : ∀ r, Hs (𝔇.F (sr r)) 𝔇.D q} (hη : IsTransportFS 𝔇 sr (Ioo 0 b') η)
    (hbase : η rs = clsS 𝔇.D _ (ΦS_relD (relD_of_relCycC hZ))) :
    ∀ r ∈ Ioo 0 b', ∃ h : RelD 𝔇 q (TrivChains.push (H.T rs r) Z) (𝔇.F (sr r)),
      η r = clsS 𝔇.D _ (ΦS_relD h) := by
  classical
  have hsub : ∀ r ∈ Ioo 0 b', r ∈ Ioo 0 b := fun r hr => ⟨hr.1, hr.2.trans_le hb'b⟩
  have hrsb := hsub rs hrs
  set A : ℝ → Chain q 𝔇.N := fun r => TrivChains.push (H.T rs r) Z with hA
  have hAr : ∀ r ∈ Ioo 0 b', RelCycC q (A r) (𝔇.F (sr r)) (𝔇.D ∩ 𝔇.F (sr r)) := fun r hr =>
    H.relCycC hrsb (hsub r hr) hZ
  set P : ℝ → Prop := fun r => ∃ h : RelD 𝔇 q (A r) (𝔇.F (sr r)),
    η r = clsS 𝔇.D _ (ΦS_relD h) with hP
  have hopen : ∀ r₀ ∈ Ioo 0 b', P r₀ → ∀ᶠ r in 𝓝 r₀, r ∈ Ioo 0 b' ∧ P r := by
    intro r₀ hr₀ hP₀
    obtain ⟨Z₁, h₁, hη₁, hset⟩ := ray_setup H hsr hb'b hL hrs hZ hZf hη hr₀
    obtain ⟨hR₀, hη₀A⟩ := hP₀
    have hrel : RelS (𝔇.F (sr r₀)) (A r₀) Z₁ := (relS_clsS_iff _ _).1 (hη₀A.symm.trans hη₁)
    obtain ⟨K₂, hK₂c, hK₂F, hAK₂, hZK₂, h₂⟩ := relS_local hR₀.supp h₁.supp hrel
    obtain ⟨ρ, hρ, -, K, -, -, hK₂K, hAK, hZ₁K, I, hev⟩ :=
      hset K₂ hK₂c fun y hy => (hK₂F hy).1
    filter_upwards [hev] with r ⟨hrJ, hr2, h1, _, hηr⟩
    refine ⟨hrJ, relD_of_relCycC (hAr r hrJ), ?_⟩
    rw [hηr]
    refine (relS_clsS_iff _ _).2 ?_
    have hab : sr r ∈ ball (sr r₀) ρ := ball_subset_ball (by linarith) hr2
    have hS : ∀ {X : Chain q 𝔇.N} {T : Set (Fin 𝔇.N → ℂ)}, SuppInC X (𝔇.F (sr r₀)) →
        (∀ c ∈ X.support, ∀ x ∈ cube q, c x ∈ T) → SuppInC X (𝔇.F (sr r₀) ∩ T) :=
      fun hX hXT c hc => ⟨(hX c hc).1, fun x hx => ⟨(hX c hc).2 x hx, hXT c hc x hx⟩⟩
    have h₂K := relS_mono (hS hR₀.supp fun c hc x hx => hAK₂ (mem_chainImg hc hx))
      (hS h₁.supp fun c hc x hx => hZK₂ (mem_chainImg hc hx)) h₂
      (inter_subset_inter_right _ hK₂K)
    have h2 := relS_isoPush I hρ hab (hS hR₀.supp hAK) (hS h₁.supp hZ₁K) h₂K
    exact (h1.trans h2).symm
  have hclosed : ∀ r₀ ∈ Ioo 0 b', ¬ P r₀ → ∀ᶠ r in 𝓝 r₀, r ∈ Ioo 0 b' ∧ ¬ P r := by
    intro r₀ hr₀ hP₀
    obtain ⟨Z₁, h₁, hη₁, hset⟩ := ray_setup H hsr hb'b hL hrs hZ hZf hη hr₀
    obtain ⟨ρ, hρ, hLT, K, hKc, hKY, -, hAK, hZ₁K, I, hev⟩ :=
      hset ∅ isCompact_empty (empty_subset _)
    filter_upwards [hev] with r ⟨hrJ, hr2, h1, _, hηr⟩
    refine ⟨hrJ, fun ⟨_, hηA⟩ => hP₀ ⟨relD_of_relCycC (hAr r₀ hr₀), ?_⟩⟩
    have e : RelS (𝔇.F (sr r)) (A r) (TrivChains.push (I.φ (sr r)) Z₁) :=
      (relS_clsS_iff _ _).1 (hηA.symm.trans hηr)
    have e3 := relS_pull hKc hKY I hρ hLT hr2
      (relD_of_relCycC' (relCycC_inter (hAr r₀ hr₀) hAK) subset_rfl)
      (relD_of_relCycC' (relCycC_inter h₁ hZ₁K) subset_rfl) (h1.symm.trans e)
    rw [hη₁]
    exact (relS_clsS_iff _ _).2 e3.symm
  have hrsU : P rs := by
    refine ⟨relD_of_relCycC (hAr rs hrs), ?_⟩
    have e : ΦS (𝔇.F (sr rs)) (A rs) = ΦS (𝔇.F (sr rs)) Z :=
      ΦS_push_of_eqOn (allGoodS_of_suppInC hZ.supp) fun y hy => H.id rs hrsb y hy
    rw [hbase]
    refine (relS_clsS_iff _ _).2 ?_
    rw [RelS, e, sub_self]
    exact Submodule.zero_mem _
  set U := {r | r ∈ Ioo 0 b' ∧ P r} with hU
  set V := {r | r ∈ Ioo 0 b' ∧ ¬ P r} with hV
  have hUo : IsOpen U := isOpen_iff_mem_nhds.2 fun r₀ hr₀ => hopen r₀ hr₀.1 hr₀.2
  have hVo : IsOpen V := isOpen_iff_mem_nhds.2 fun r₀ hr₀ => hclosed r₀ hr₀.1 hr₀.2
  have hUV : Disjoint U V := Set.disjoint_left.2 fun r hu hv => hv.2 hu.2
  have hcover : Ioo 0 b' ⊆ U ∪ V := fun r hr => by
    by_cases h : P r
    · exact Or.inl ⟨hr, h⟩
    · exact Or.inr ⟨hr, h⟩
  have := isPreconnected_Ioo.subset_left_of_subset_union hUo hVo hUV hcover ⟨rs, hrs, hrs, hrsU⟩
  exact fun r hr => (this hr).2

end SemialgMoments.ArithVar.VarN.RayTop.Sing
