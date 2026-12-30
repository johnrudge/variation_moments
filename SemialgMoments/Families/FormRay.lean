module

public import SemialgMoments.Families.FormTransport

/-!
# Transport along a ray, general degree: homotopies, the Hardt shift, the clopen argument

* `BdryGood`: every boundary cube lies in one face or is smooth (true for face-adapted chains and
  for smooth chains); `homCF_homotopy_good` is homotopy invariance for such chains and smooth
  face-preserving homotopies.
* `homCF_isoCompG`, `homCF_pullG`: the isotopy toolkit of `FormTransport` for such chains.
* `homCF_shiftF`: a continuous family `G_t` of maps of pairs over a ray `t ↦ sr t` is compatible
  with a local trivialisation (general degree, general ray).
-/

@[expose] public section
noncomputable section

open Set Filter Topology Metric

namespace SemialgMoments.ArithVar.VarN

namespace FormTransport

open FormStokes FormPair RayTop TrivChains TrivHyp CubeDatum

variable {𝔇 : CubeDatum} {q : ℕ}

variable (𝔇) in
/-- Every boundary cube lies in one face or agrees on the cube with a smooth map. -/
def BdryGood : (q : ℕ) → Chain q 𝔇.N → Prop
  | 0, _ => True
  | _ + 1, Z => AllGood 𝔇 (bdry Z)

theorem bdryGood_of_inFaces {Z : Chain q 𝔇.N} (h : BdryInFaces 𝔇 q Z) : BdryGood 𝔇 q Z := by
  cases q with
  | zero => trivial
  | succ p => exact fun c hc => Or.inl (h c hc)

theorem bdryGood_of_smooth {Z : Chain q 𝔇.N} {S : Set (Fin 𝔇.N → ℂ)} (h : SuppIn Z S) :
    BdryGood 𝔇 q Z := by
  cases q with
  | zero => trivial
  | succ p =>
    intro c' hc'
    obtain ⟨c, hc, i, b, rfl⟩ := mem_support_bdry hc'
    refine Or.inr ⟨face i (ev b) c, ?_, fun _ _ => rfl⟩
    exact TrivChains.contDiff_face (h c hc).1 i (ev b)

theorem allGood_prism_good {Z : Chain q 𝔇.N} {T : Set (Fin 𝔇.N → ℂ)} (hZ : AllGood 𝔇 Z)
    (hZT : ∀ c ∈ Z.support, ∀ x ∈ cube q, c x ∈ T)
    {H : ℝ → (Fin 𝔇.N → ℂ) → (Fin 𝔇.N → ℂ)}
    (hHs : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin 𝔇.N → ℂ) => H p.1 p.2))
    (hH : ∀ t ∈ Icc (0 : ℝ) 1, FacePres 𝔇 (H t) T) :
    AllGood 𝔇 (prism H Z) := by
  intro c' hc'
  obtain ⟨c, hc, rfl⟩ := mem_support_prism hc'
  rcases hZ c hc with ⟨j, ε, hε, hj⟩ | ⟨c₁, hc₁, hceq⟩
  · refine Or.inl ⟨j, ε, hε, fun v hv => ?_⟩
    exact hH _ (zero_mem_Icc_of_cube hv) _ (hZT c hc _ (TrivChains.tail_mem_cube hv)) j ε hε
      (hj _ (TrivChains.tail_mem_cube hv))
  · refine Or.inr ⟨prismCube H c₁, TrivChains.contDiff_prismCube hHs hc₁, fun v hv => ?_⟩
    show H (v 0) (c (Fin.tail v)) = H (v 0) (c₁ (Fin.tail v))
    rw [hceq (TrivChains.tail_mem_cube hv)]

/-- **Homotopy invariance** for chains with good boundary and smooth face-preserving
homotopies. -/
theorem homCF_homotopy_good {Z : Chain q 𝔇.N} {S T S' T' : Set (Fin 𝔇.N → ℂ)}
    (hZ : RelCycC q Z S T) (hZg : BdryGood 𝔇 q Z) (hTS : T ⊆ S)
    {H : ℝ → (Fin 𝔇.N → ℂ) → (Fin 𝔇.N → ℂ)}
    (hHs : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin 𝔇.N → ℂ) => H p.1 p.2))
    (hHS : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ S, H t y ∈ S')
    (hHT : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ T, H t y ∈ T')
    (hHF : ∀ t ∈ Icc (0 : ℝ) 1, FacePres 𝔇 (H t) T) :
    HomCF 𝔇 S' T' (TrivChains.push (H 0) Z) (TrivChains.push (H 1) Z) := by
  have hH := hHs.continuous.continuousOn (s := Icc (0 : ℝ) 1 ×ˢ S)
  cases q with
  | zero =>
    refine ⟨prism H Z, 0, suppInC_prism hZ hH hHS, suppInC_zero _, allGood_zero, ?_⟩
    rw [bdry_prism0, add_zero]
  | succ q =>
    refine ⟨prism H Z, prism H (bdry Z), suppInC_prism hZ.1 hH hHS,
      suppInC_prism hZ.2 (hH.mono (prod_mono subset_rfl hTS)) hHT,
      allGood_prism_good hZg (fun c hc => (hZ.2 c hc).2) hHs hHF, ?_⟩
    rw [bdry_prism]; abel

variable {s₀ : ℂ} {ρ : ℝ}

/-- `homCF_isoComp` for chains with good boundary. -/
theorem homCF_isoCompG {K₁ K₂ : Set (Fin 𝔇.N → ℂ)} (I₁ : Iso 𝔇 s₀ ρ K₁) (I₂ : Iso 𝔇 s₀ ρ K₂)
    (hI₁ : IsoFace I₁) (hI₂ : IsoFace I₂)
    (hρ : 0 < ρ) {α β : ℝ → ℂ} (hα : ContDiff ℝ (⊤ : ℕ∞) α) (hβ : ContDiff ℝ (⊤ : ℕ∞) β)
    (hαb : ∀ t ∈ Icc (0 : ℝ) 1, α t ∈ ball s₀ ρ) (hβb : ∀ t ∈ Icc (0 : ℝ) 1, β t ∈ ball s₀ ρ)
    {s' : ℂ} (hs' : ∀ t ∈ Icc (0 : ℝ) 1, β t + (α t - s₀) = s')
    (hK : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ K₂, I₂.φ (β t) y ∈ K₁)
    {X : Chain q 𝔇.N} (hX : RelCycC q X (𝔇.F s₀) (𝔇.D ∩ 𝔇.F s₀)) (hXg : BdryGood 𝔇 q X)
    (hXK : ∀ c ∈ X.support, ∀ x ∈ cube q, c x ∈ K₂) :
    HomCF 𝔇 (𝔇.F s') (𝔇.D ∩ 𝔇.F s')
      (TrivChains.push (fun y => I₁.φ (α 0) (I₂.φ (β 0) y)) X)
      (TrivChains.push (fun y => I₁.φ (α 1) (I₂.φ (β 1) y)) X) := by
  set H : ℝ → (Fin 𝔇.N → ℂ) → (Fin 𝔇.N → ℂ) := fun t y => I₁.φ (α t) (I₂.φ (β t) y) with hH
  have hHs : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin 𝔇.N → ℂ) => H p.1 p.2) := by
    have h2 : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin 𝔇.N → ℂ) => I₂.φ (β p.1) p.2) :=
      I₂.smooth.comp ((hβ.comp contDiff_fst).prodMk contDiff_snd)
    exact I₁.smooth.comp ((hα.comp contDiff_fst).prodMk h2)
  have hmapF : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ 𝔇.F s₀ ∩ K₂, H t y ∈ 𝔇.F s' := fun t ht y hy => by
    have h1 := iso_mapsF I₂ hρ (hβb t ht) (mem_ball_self hρ) hy.2 hy.1
    rw [add_sub_cancel] at h1
    have h2 := iso_mapsF I₁ hρ (hαb t ht) (hβb t ht) (hK t ht y hy.2) h1
    rwa [hs' t ht] at h2
  have hmapD : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ 𝔇.D ∩ 𝔇.F s₀ ∩ K₂, H t y ∈ 𝔇.D ∩ 𝔇.F s' :=
    fun t ht y hy => ⟨I₁.memD _ (hαb t ht) _ (hK t ht y hy.2)
      (I₂.memD _ (hβb t ht) y hy.2 hy.1.1), hmapF t ht y ⟨hy.1.2, hy.2⟩⟩
  have hface : ∀ t ∈ Icc (0 : ℝ) 1, FacePres 𝔇 (H t) (𝔇.D ∩ 𝔇.F s₀ ∩ K₂) :=
    fun t ht y hy j ε hε hj => hI₁ _ (hαb t ht) _ (hK t ht y hy.2) j ε hε
      (hI₂ _ (hβb t ht) y hy.2 j ε hε hj)
  have hX' : RelCycC q X (𝔇.F s₀ ∩ K₂) (𝔇.D ∩ 𝔇.F s₀ ∩ K₂) := by
    have := hX.inter hXK
    rw [inter_assoc] at this ⊢ <;> assumption
  exact homCF_homotopy_good hX' hXg (fun y hy => ⟨hy.1.2, hy.2⟩) hHs hmapF hmapD hface

/-- `homCF_pull` for chains with good boundary. -/
theorem homCF_pullG {K K₁ : Set (Fin 𝔇.N → ℂ)} (I : Iso 𝔇 s₀ ρ K) (J : Iso 𝔇 s₀ ρ K₁)
    (hIf : IsoFace I) (hJf : IsoFace J) (hρ : 0 < ρ) {a : ℂ} (ha : a ∈ ball s₀ ρ)
    (hK : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ K, I.φ (seg s₀ a t) y ∈ K₁)
    {X Y : Chain q 𝔇.N}
    (hX : RelCycC q X (𝔇.F s₀) (𝔇.D ∩ 𝔇.F s₀)) (hXg : BdryGood 𝔇 q X)
    (hXK : ∀ c ∈ X.support, ∀ x ∈ cube q, c x ∈ K)
    (hY : RelCycC q Y (𝔇.F s₀) (𝔇.D ∩ 𝔇.F s₀)) (hYg : BdryGood 𝔇 q Y)
    (hYK : ∀ c ∈ Y.support, ∀ x ∈ cube q, c x ∈ K)
    (h : HomCF 𝔇 (𝔇.F a ∩ K₁) (𝔇.D ∩ 𝔇.F a ∩ K₁) (TrivChains.push (I.φ a) X)
      (TrivChains.push (I.φ a) Y)) :
    HomCF 𝔇 (𝔇.F s₀) (𝔇.D ∩ 𝔇.F s₀) X Y := by
  set a' : ℂ := s₀ - (a - s₀) with ha'
  have ha'b : a' ∈ ball s₀ ρ := by
    rw [mem_ball, dist_eq_norm, ha', show s₀ - (a - s₀) - s₀ = -(a - s₀) by ring, norm_neg,
      ← dist_eq_norm]
    exact ha
  have hFa : ∀ y ∈ 𝔇.F a ∩ K₁, J.φ a' y ∈ 𝔇.F s₀ := fun y hy => by
    have := iso_mapsF J hρ ha'b ha hy.2 hy.1
    rwa [show a + (a' - s₀) = s₀ by rw [ha']; ring] at this
  have h2 := h.push (S' := 𝔇.F s₀) (T' := 𝔇.D ∩ 𝔇.F s₀) (contDiff_slice J.smooth a')
    (fun y hy => ⟨hy.1.2, hy.2⟩) hFa
    (fun y hy => ⟨J.memD _ ha'b y hy.2 hy.1.1, hFa y ⟨hy.1.2, hy.2⟩⟩) fun y hy => hJf _ ha'b y hy.2
  rw [push_comp, push_comp] at h2
  have hH : ∀ {Z : Chain q 𝔇.N}, RelCycC q Z (𝔇.F s₀) (𝔇.D ∩ 𝔇.F s₀) → BdryGood 𝔇 q Z →
      (∀ c ∈ Z.support, ∀ x ∈ cube q, c x ∈ K) →
      HomCF 𝔇 (𝔇.F s₀) (𝔇.D ∩ 𝔇.F s₀) Z (TrivChains.push (J.φ a' ∘ I.φ a) Z) := by
    intro Z hZ hZg hZK
    have h := homCF_isoCompG J I hJf hIf hρ (α := seg s₀ a') (β := seg s₀ a) (contDiff_seg s₀ a')
      (contDiff_seg s₀ a) (fun t ht => seg_mem_ball ha'b ht) (fun t ht => seg_mem_ball ha ht)
      (s' := s₀) (fun t _ => by simp only [seg, ha']; ring) hK hZ hZg hZK
    have e0 : (fun y => J.φ (seg s₀ a' 0) (I.φ (seg s₀ a 0) y)) = id := by
      funext y; simp [seg, I.init, J.init]
    have e1 : (fun y => J.φ (seg s₀ a' 1) (I.φ (seg s₀ a 1) y)) = J.φ a' ∘ I.φ a := by
      funext y; simp [seg]
    rw [e0, e1, push_id] at h
    exact h
  exact (hH hX hXg hXK).trans (h2.trans (hH hY hYg hYK).symm)

/-- **Compatibility of a continuous family of maps over a ray with a local trivialisation**, in
any degree and along any continuous ray `sr`. -/
theorem homCF_shiftF {K : Set (Fin 𝔇.N → ℂ)} (I : Iso 𝔇 s₀ ρ K)
    (hIf : IsoFace I) (hρ : 0 < ρ) {sr : ℝ → ℂ}
    {G : ℝ → (Fin 𝔇.N → ℂ) → (Fin 𝔇.N → ℂ)} {S₀ : Set (Fin 𝔇.N → ℂ)} {Z : Chain q 𝔇.N}
    (hZ : RelCycC q Z S₀ (𝔇.D ∩ S₀)) (hZf : BdryInFaces 𝔇 q Z) {a b r₀ r : ℝ}
    (hr₀ : r₀ ∈ Icc a b) (hr : r ∈ Icc a b)
    (hs₀ : s₀ = sr r₀) (hsr : ContinuousOn sr (Icc a b))
    (hGc : ContinuousOn (fun p : ℝ × (Fin 𝔇.N → ℂ) => G p.1 p.2) (Icc a b ×ˢ S₀))
    (hGF : ∀ t ∈ Icc a b, ∀ y ∈ S₀, G t y ∈ 𝔇.F (sr t) ∧ G t y ∈ K)
    (hGD : ∀ t ∈ Icc a b, ∀ y ∈ 𝔇.D ∩ S₀, G t y ∈ 𝔇.D)
    (hGf : ∀ t ∈ Icc a b, FacePres 𝔇 (G t) (𝔇.D ∩ S₀))
    (hball : ∀ t ∈ Icc a b, sr t ∈ ball s₀ ρ ∧ sr r - sr t + s₀ ∈ ball s₀ ρ) :
    HomCF 𝔇 (𝔇.F (sr r)) (𝔇.D ∩ 𝔇.F (sr r))
      (TrivChains.push (I.φ (sr r)) (TrivChains.push (G r₀) Z))
      (TrivChains.push (G r) Z) := by
  set tt : ℝ → ℝ := fun τ => r₀ + τ * (r - r₀) with htt
  have htt_mem : ∀ τ ∈ Icc (0 : ℝ) 1, tt τ ∈ Icc a b := fun τ hτ => by
    have h1 := hτ.1; have h2 := hτ.2
    constructor
    · rcases le_total r₀ r with h | h <;> nlinarith [hr₀.1, hr.1]
    · rcases le_total r₀ r with h | h <;> nlinarith [hr₀.2, hr.2]
  set H : ℝ → (Fin 𝔇.N → ℂ) → (Fin 𝔇.N → ℂ) :=
    fun τ y => I.φ (sr r - sr (tt τ) + s₀) (G (tt τ) y) with hH
  have hcont : ContinuousOn (fun p : ℝ × (Fin 𝔇.N → ℂ) => H p.1 p.2) (Icc (0 : ℝ) 1 ×ˢ S₀) := by
    have hφ : Continuous fun p : ℂ × (Fin 𝔇.N → ℂ) => I.φ p.1 p.2 := I.smooth.continuous
    have htc : Continuous tt := continuous_const.add (continuous_id.mul continuous_const)
    have hs : ContinuousOn (fun p : ℝ × (Fin 𝔇.N → ℂ) => sr (tt p.1)) (Icc (0 : ℝ) 1 ×ˢ S₀) :=
      hsr.comp (htc.comp continuous_fst).continuousOn fun p hp => htt_mem _ hp.1
    have hG : ContinuousOn (fun p : ℝ × (Fin 𝔇.N → ℂ) => G (tt p.1) p.2) (Icc (0 : ℝ) 1 ×ˢ S₀) :=
      hGc.comp ((htc.comp continuous_fst).prodMk continuous_snd).continuousOn
        fun p hp => ⟨htt_mem _ hp.1, hp.2⟩
    exact hφ.comp_continuousOn ((continuousOn_const.sub hs).add continuousOn_const |>.prodMk hG)
  have hmapF : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ y ∈ S₀, H τ y ∈ 𝔇.F (sr r) := fun τ hτ y hy => by
    obtain ⟨hF, hK⟩ := hGF _ (htt_mem τ hτ) y hy
    obtain ⟨hb1, hb2⟩ := hball _ (htt_mem τ hτ)
    have := iso_mapsF I hρ hb2 hb1 hK hF
    rwa [show sr (tt τ) + (sr r - sr (tt τ) + s₀ - s₀) = sr r by ring] at this
  have hmapD : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ y ∈ 𝔇.D ∩ S₀, H τ y ∈ 𝔇.D ∩ 𝔇.F (sr r) :=
    fun τ hτ y hy => ⟨I.memD _ (hball _ (htt_mem τ hτ)).2 _ (hGF _ (htt_mem τ hτ) y hy.2).2
      (hGD _ (htt_mem τ hτ) y hy), hmapF τ hτ y hy.2⟩
  have hface : ∀ τ ∈ Icc (0 : ℝ) 1, FacePres 𝔇 (H τ) (𝔇.D ∩ S₀) := fun τ hτ y hy j ε hε hj =>
    hIf _ (hball _ (htt_mem τ hτ)).2 _ (hGF _ (htt_mem τ hτ) y hy.2).2 j ε hε
      (hGf _ (htt_mem τ hτ) y hy j ε hε hj)
  have hh : HomCF 𝔇 (𝔇.F (sr r)) (𝔇.D ∩ 𝔇.F (sr r)) (TrivChains.push (H 0) Z)
      (TrivChains.push (H 1) Z) :=
    homCF_homotopy' hZ hZf inter_subset_right hcont hmapF hmapD hface
  have h0 : H 0 = I.φ (sr r) ∘ G r₀ := by
    funext y; simp only [hH, htt, zero_mul, add_zero, Function.comp_apply]
    rw [← hs₀, sub_add_cancel]
  have h1 : H 1 = G r := by
    funext y; simp only [hH, htt, one_mul, add_sub_cancel, sub_self, zero_add, I.init, id]
  rw [h0, h1, ← push_comp] at hh
  exact hh

/-! ## Shrinking and restricting trivialisations -/

/-- A trivialisation on a smaller ball. -/
def _root_.SemialgMoments.ArithVar.VarN.TrivHyp.Iso.shrink {K : Set (Fin 𝔇.N → ℂ)}
    (I : Iso 𝔇 s₀ ρ K) {ρ' : ℝ} (h : ρ' ≤ ρ) : Iso 𝔇 s₀ ρ' K where
  φ := I.φ
  smooth := I.smooth
  init := I.init
  memY a ha := I.memY a (ball_subset_ball h ha)
  memD a ha := I.memD a (ball_subset_ball h ha)
  fib a ha y hy u hu := I.fib a (ball_subset_ball h ha) y hy u (ball_subset_ball h hu)

/-- A trivialisation on a smaller compact set. -/
def _root_.SemialgMoments.ArithVar.VarN.TrivHyp.Iso.restrict {K : Set (Fin 𝔇.N → ℂ)}
    (I : Iso 𝔇 s₀ ρ K) {K' : Set (Fin 𝔇.N → ℂ)} (h : K' ⊆ K) : Iso 𝔇 s₀ ρ K' where
  φ := I.φ
  smooth := I.smooth
  init := I.init
  memY a ha y hy := I.memY a ha y (h hy)
  memD a ha y hy := I.memD a ha y (h hy)
  fib a ha y hy := I.fib a ha y (h hy)

theorem isoFace_shrink {K : Set (Fin 𝔇.N → ℂ)} {I : Iso 𝔇 s₀ ρ K} (hI : IsoFace I) {ρ' : ℝ}
    (h : ρ' ≤ ρ) : IsoFace (I.shrink h) := fun a ha => hI a (ball_subset_ball h ha)

theorem isoFace_restrict {K : Set (Fin 𝔇.N → ℂ)} {I : Iso 𝔇 s₀ ρ K} (hI : IsoFace I)
    {K' : Set (Fin 𝔇.N → ℂ)} (h : K' ⊆ K) : IsoFace (I.restrict h) := fun a ha y hy =>
  hI a ha y (h hy)

theorem LTF.mono {ρ' : ℝ} (hL : LTF 𝔇 s₀ ρ) (h : ρ' ≤ ρ) : LTF 𝔇 s₀ ρ' := fun K hK hKY => by
  obtain ⟨I, hI⟩ := hL K hK hKY
  exact ⟨I.shrink h, isoFace_shrink hI h⟩

/-! ## Hardt triviality over a ray and the shift step -/

open OAI.NumberTheory.Transcendence.Geo OAI.NumberTheory.Transcendence.Geo.SA

variable (𝔇) in
/-- **Hardt triviality over a ray** `t ↦ sr t`, `0 < t < b`: semialgebraic (over `kp`)
homeomorphisms of pairs `T r₀ t : (F_{sr r₀}, F_{sr r₀} ∩ D) → (F_{sr t}, F_{sr t} ∩ D)`, jointly
continuous, the identity for `t = r₀`, preserving each face. -/
structure HardtRay (kp : Set ℝ) (sr : ℝ → ℂ) (b : ℝ) where
  T : ℝ → ℝ → (Fin 𝔇.N → ℂ) → (Fin 𝔇.N → ℂ)
  sa : SA kp (fun p : (ℝ × ℝ) × (Fin 𝔇.N → ℂ) => T p.1.1 p.1.2 p.2)
  cont : ∀ r₀ ∈ Ioo 0 b, ContinuousOn (fun p : ℝ × (Fin 𝔇.N → ℂ) => T r₀ p.1 p.2)
    (Ioo 0 b ×ˢ 𝔇.F (sr r₀))
  id : ∀ r₀ ∈ Ioo 0 b, ∀ y ∈ 𝔇.F (sr r₀), T r₀ r₀ y = y
  maps : ∀ r₀ ∈ Ioo 0 b, ∀ y ∈ 𝔇.F (sr r₀), ∀ t ∈ Ioo 0 b, T r₀ t y ∈ 𝔇.F (sr t) ∧
    (y ∈ 𝔇.D → T r₀ t y ∈ 𝔇.D) ∧
    ∀ j (ε : ℂ), (ε = 0 ∨ ε = 1) → 𝔇.z y j = ε → 𝔇.z (T r₀ t y) j = ε

variable {kp : Set ℝ} {sr : ℝ → ℂ} {b : ℝ}

theorem HardtRay.relCycC (H : HardtRay 𝔇 kp sr b) {rs r : ℝ} (hrs : rs ∈ Ioo 0 b)
    (hr : r ∈ Ioo 0 b) {Z : Chain q 𝔇.N} (hZ : RelCycC q Z (𝔇.F (sr rs)) (𝔇.D ∩ 𝔇.F (sr rs))) :
    RelCycC q (TrivChains.push (H.T rs r) Z) (𝔇.F (sr r)) (𝔇.D ∩ 𝔇.F (sr r)) :=
  hZ.push inter_subset_right ((H.cont rs hrs).comp (continuous_const.prodMk
    continuous_id).continuousOn fun y hy => ⟨hr, hy⟩) (fun y hy => (H.maps rs hrs y hy r hr).1)
    fun y hy => ⟨(H.maps rs hrs y hy.2 r hr).2.1 hy.1, (H.maps rs hrs y hy.2 r hr).1⟩

theorem HardtRay.bdryInFaces (H : HardtRay 𝔇 kp sr b) {rs r : ℝ} (hrs : rs ∈ Ioo 0 b)
    (hr : r ∈ Ioo 0 b) {Z : Chain q 𝔇.N} (hZ : RelCycC q Z (𝔇.F (sr rs)) (𝔇.D ∩ 𝔇.F (sr rs)))
    (hZf : BdryInFaces 𝔇 q Z) : BdryInFaces 𝔇 q (TrivChains.push (H.T rs r) Z) :=
  bdryInFaces_push (fun c hc x hx => (hZ.supp c hc).2 x hx)
    (fun y hy => (H.maps rs hrs y hy r hr).2.2) hZf

/-- **The shift step**: near `r₀`, the Hardt image of `Z` at `r` is homologous to the push-forward
by a local trivialisation of its image at `r₀`. -/
theorem shift_step (H : HardtRay 𝔇 kp sr b) (hsr : ContinuousOn sr (Ioo 0 b)) {rs r₀ : ℝ}
    (hrs : rs ∈ Ioo 0 b) (hr₀ : r₀ ∈ Ioo 0 b) {Z : Chain q 𝔇.N}
    (hZ : RelCycC q Z (𝔇.F (sr rs)) (𝔇.D ∩ 𝔇.F (sr rs))) (hZf : BdryInFaces 𝔇 q Z)
    (hρ : 0 < ρ) (hL : LTF 𝔇 (sr r₀) ρ) {K₁ : Set (Fin 𝔇.N → ℂ)} (hK₁ : IsCompact K₁)
    (hK₁Y : K₁ ⊆ 𝔇.Y) :
    ∃ K : Set (Fin 𝔇.N → ℂ), IsCompact K ∧ K ⊆ 𝔇.Y ∧ K₁ ⊆ K ∧
      (∀ c ∈ (TrivChains.push (H.T rs r₀) Z).support, ∀ x ∈ cube q, c x ∈ K) ∧
      ∃ I : Iso 𝔇 (sr r₀) ρ K, IsoFace I ∧ ∃ δ > 0, ∀ r : ℝ, |r - r₀| < δ →
        r ∈ Ioo 0 b ∧ sr r ∈ ball (sr r₀) ρ ∧
        HomCF 𝔇 (𝔇.F (sr r)) (𝔇.D ∩ 𝔇.F (sr r))
          (TrivChains.push (I.φ (sr r)) (TrivChains.push (H.T rs r₀) Z))
          (TrivChains.push (H.T rs r) Z) := by
  set δ₀ : ℝ := min (r₀ / 2) ((b - r₀) / 2) with hδ₀
  have hδ₀p : 0 < δ₀ := lt_min (by linarith [hr₀.1]) (by linarith [hr₀.2])
  set J : Set ℝ := Icc (r₀ - δ₀) (r₀ + δ₀) with hJdef
  have hJsub : J ⊆ Ioo 0 b := fun t ht => by
    have h1 := min_le_left (r₀ / 2) ((b - r₀) / 2)
    have h2 := min_le_right (r₀ / 2) ((b - r₀) / 2)
    exact ⟨by linarith [ht.1, hr₀.1], by linarith [ht.2, hr₀.2]⟩
  have hZs : SuppInC Z (𝔇.F (sr rs)) := hZ.supp
  set Zi := chainImg Z with hZi
  have hZic : IsCompact Zi := isCompact_chainImg hZs
  have hZiF : Zi ⊆ 𝔇.F (sr rs) := chainImg_sub hZs
  set L := (fun p : ℝ × (Fin 𝔇.N → ℂ) => H.T rs p.1 p.2) '' (J ×ˢ Zi) with hLdef
  have hLc : IsCompact L := (isCompact_Icc.prod hZic).image_of_continuousOn
    ((H.cont rs hrs).mono (prod_mono hJsub hZiF))
  set K := L ∪ K₁ with hK
  have hKc : IsCompact K := hLc.union hK₁
  have hKY : K ⊆ 𝔇.Y := by
    rintro y (⟨⟨t, y'⟩, ⟨ht, hy'⟩, rfl⟩ | hy)
    · exact (H.maps rs hrs y' (hZiF hy') t (hJsub ht)).1.1
    · exact hK₁Y hy
  obtain ⟨I, hIf⟩ := hL K hKc hKY
  have hr₀J : r₀ ∈ J := ⟨by linarith, by linarith⟩
  have hAK : ∀ c ∈ (TrivChains.push (H.T rs r₀) Z).support, ∀ x ∈ cube q, c x ∈ K := by
    intro c' hc' x hx
    obtain ⟨c, hc, rfl⟩ := mem_support_push hc'
    exact Or.inl ⟨(r₀, c x), ⟨hr₀J, mem_chainImg hc hx⟩, rfl⟩
  have hsrc : ContinuousAt sr r₀ := hsr.continuousAt (Ioo_mem_nhds hr₀.1 hr₀.2)
  obtain ⟨δ₁, hδ₁, hδ₁c⟩ := Metric.continuousAt_iff.1 hsrc (ρ / 2) (half_pos hρ)
  refine ⟨K, hKc, hKY, subset_union_right, hAK, I, hIf, min δ₀ δ₁, lt_min hδ₀p hδ₁,
    fun r hr => ?_⟩
  have hrδ₀ : |r - r₀| < δ₀ := hr.trans_le (min_le_left _ _)
  have hrδ₁ : |r - r₀| < δ₁ := hr.trans_le (min_le_right _ _)
  have hball : ∀ t : ℝ, |t - r₀| ≤ |r - r₀| → dist (sr t) (sr r₀) < ρ / 2 := fun t ht =>
    hδ₁c (by rw [Real.dist_eq]; exact ht.trans_lt hrδ₁)
  have hrJ : r ∈ J := by
    rw [abs_lt] at hrδ₀; exact ⟨by linarith, by linarith⟩
  have hrball : sr r ∈ ball (sr r₀) ρ := by
    have := hball r le_rfl; rw [mem_ball]; linarith
  refine ⟨hJsub hrJ, hrball, ?_⟩
  set ε := |r - r₀| with hε
  have hJr : ∀ t ∈ Icc (r₀ - ε) (r₀ + ε), |t - r₀| ≤ ε := fun t ht =>
    abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hJrJ : ∀ t ∈ Icc (r₀ - ε) (r₀ + ε), t ∈ J := fun t ht => by
    have := hJr t ht
    rw [abs_le] at this
    exact ⟨by linarith [hrδ₀.le], by linarith [hrδ₀.le]⟩
  have hZ' : RelCycC q Z (𝔇.F (sr rs) ∩ Zi) (𝔇.D ∩ (𝔇.F (sr rs) ∩ Zi)) := by
    rw [← inter_assoc]; exact hZ.inter fun c hc x hx => mem_chainImg hc hx
  exact homCF_shiftF I hIf hρ (sr := sr) (G := H.T rs) (S₀ := 𝔇.F (sr rs) ∩ Zi) hZ' hZf
    (a := r₀ - ε) (b := r₀ + ε) (r₀ := r₀) (r := r)
    ⟨by linarith [abs_nonneg (r - r₀)], by linarith [abs_nonneg (r - r₀)]⟩
    ⟨by linarith [neg_abs_le (r - r₀)], by linarith [le_abs_self (r - r₀)]⟩ rfl
    (hsr.mono fun t ht => hJsub (hJrJ t ht))
    ((H.cont rs hrs).mono (prod_mono (fun t ht => hJsub (hJrJ t ht)) inter_subset_left))
    (fun t ht y hy => ⟨(H.maps rs hrs y hy.1 t (hJsub (hJrJ t ht))).1,
      Or.inl ⟨(t, y), ⟨hJrJ t ht, hy.2⟩, rfl⟩⟩)
    (fun t ht y hy => (H.maps rs hrs y hy.2.1 t (hJsub (hJrJ t ht))).2.1 hy.1)
    (fun t ht y hy => (H.maps rs hrs y hy.2.1 t (hJsub (hJrJ t ht))).2.2)
    (fun t ht => ⟨by rw [mem_ball]; linarith [hball t (hJr t ht)], by
      rw [mem_ball, dist_eq_norm, show sr r - sr t + sr r₀ - sr r₀ =
        (sr r - sr r₀) - (sr t - sr r₀) by ring]
      have h1 := hball r le_rfl
      have h2 := hball t (hJr t ht)
      rw [dist_eq_norm] at h1 h2
      linarith [norm_sub_le (sr r - sr r₀) (sr t - sr r₀)]⟩)

end FormTransport

end SemialgMoments.ArithVar.VarN
