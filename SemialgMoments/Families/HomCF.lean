module

public import SemialgMoments.Families.FibCont

/-!
# Face-adapted continuous relative homology

`HomCF 𝔇 S T Z Z'`: `Z - Z' = ∂e + d` with `e` continuous in `S` and `d` continuous in `T`, where
every cube of `d` either lies in one face `{z_j = ε}` or is smooth. Unlike a continuous cube of
`D`, both kinds survive Bernstein smoothing followed by a face retraction: the first stays in `D`,
and the second converges in `C¹`.

* `HomCF.refl`, `.symm`, `.trans`, `.mono`, `.push`, `.toHomC`.
* `homCF_homotopy'`: homotopies through face-preserving maps, for face-adapted `Z`.
* `homCF_push_of_eqOn`, `homCF_shift`, `homCF_iso_push`: face-adapted versions of the transport
  lemmas of `RayTop3`–`RayTop5`.
-/

@[expose] public section
noncomputable section

open Set Filter Topology Metric

namespace SemialgMoments.ArithVar.VarN.RayTop

open CubeDatum TrivChains TrivHyp

variable {𝔇 : CubeDatum} {q : ℕ}

/-- `f` preserves each face `{z_j = ε}`, `ε ∈ {0, 1}`, at the points of `A`. -/
def FacePres (𝔇 : CubeDatum) (f : (Fin 𝔇.N → ℂ) → (Fin 𝔇.N → ℂ)) (A : Set (Fin 𝔇.N → ℂ)) :
    Prop :=
  ∀ y ∈ A, ∀ j (ε : ℂ), (ε = 0 ∨ ε = 1) → 𝔇.z y j = ε → 𝔇.z (f y) j = ε

/-- A cube lies in one face or agrees on `[0,1]^q` with a smooth map. -/
def Good (𝔇 : CubeDatum) (c : Cub q 𝔇.N) : Prop :=
  InFace 𝔇 c ∨ ∃ c' : Cub q 𝔇.N, ContDiff ℝ (⊤ : ℕ∞) c' ∧ EqOn c c' (cube q)

/-- Every cube of the chain lies in one face or is smooth. -/
def AllGood (𝔇 : CubeDatum) (d : Chain q 𝔇.N) : Prop := ∀ c ∈ d.support, Good 𝔇 c

/-- **Face-adapted continuous relative homology.** -/
def HomCF (𝔇 : CubeDatum) (S T : Set (Fin 𝔇.N → ℂ)) (Z Z' : Chain q 𝔇.N) : Prop :=
  ∃ (e : Chain (q + 1) 𝔇.N) (d : Chain q 𝔇.N), SuppInC e S ∧ SuppInC d T ∧ AllGood 𝔇 d ∧
    Z - Z' = bdry e + d

theorem allGood_zero : AllGood 𝔇 (0 : Chain q 𝔇.N) := fun c hc => by simp at hc

theorem allGood_add {d d' : Chain q 𝔇.N} (h : AllGood 𝔇 d) (h' : AllGood 𝔇 d') :
    AllGood 𝔇 (d + d') := by
  classical
  intro c hc
  rcases Finset.mem_union.1 (Finsupp.support_add hc) with hc | hc
  · exact h c hc
  · exact h' c hc

theorem allGood_neg {d : Chain q 𝔇.N} (h : AllGood 𝔇 d) : AllGood 𝔇 (-d) := fun c hc =>
  h c (by rwa [Finsupp.support_neg] at hc)

theorem allGood_push {d : Chain q 𝔇.N} {T : Set (Fin 𝔇.N → ℂ)} (h : AllGood 𝔇 d)
    (hdT : ∀ c ∈ d.support, ∀ x ∈ cube q, c x ∈ T) {f : (Fin 𝔇.N → ℂ) → (Fin 𝔇.N → ℂ)}
    (hfT : FacePres 𝔇 f T) (hf : ContDiff ℝ (⊤ : ℕ∞) f) : AllGood 𝔇 (TrivChains.push f d) := by
  intro c' hc'
  obtain ⟨c, hc, rfl⟩ := mem_support_push hc'
  rcases h c hc with ⟨j, ε, hε, hj⟩ | hs
  · exact Or.inl ⟨j, ε, hε, fun x hx => hfT _ (hdT c hc x hx) j ε hε (hj x hx)⟩
  · obtain ⟨c'', hs, he⟩ := hs
    exact Or.inr ⟨f ∘ c'', hf.comp hs, fun x hx => by simp [he hx]⟩

/-- The prism over a face-adapted chain under face-preserving maps is face-adapted. -/
theorem allGood_prism {Z : Chain q 𝔇.N} {T : Set (Fin 𝔇.N → ℂ)}
    (hZ : ∀ c ∈ Z.support, InFace 𝔇 c) (hZT : ∀ c ∈ Z.support, ∀ x ∈ cube q, c x ∈ T)
    {H : ℝ → (Fin 𝔇.N → ℂ) → (Fin 𝔇.N → ℂ)} (hH : ∀ t ∈ Icc (0 : ℝ) 1, FacePres 𝔇 (H t) T) :
    AllGood 𝔇 (prism H Z) := by
  intro c' hc'
  obtain ⟨c, hc, rfl⟩ := mem_support_prism hc'
  obtain ⟨j, ε, hε, hj⟩ := hZ c hc
  refine Or.inl ⟨j, ε, hε, fun v hv => ?_⟩
  exact hH _ (zero_mem_Icc_of_cube hv) _ (hZT c hc _ (tail_mem_cube hv)) j ε hε
    (hj _ (tail_mem_cube hv))

theorem HomCF.toHomC {S T : Set (Fin 𝔇.N → ℂ)} {Z Z' : Chain q 𝔇.N} (h : HomCF 𝔇 S T Z Z') :
    HomC S T Z Z' := by
  obtain ⟨e, d, he, hd, -, h⟩ := h
  exact ⟨e, d, he, hd, h⟩

theorem HomCF.refl (S T : Set (Fin 𝔇.N → ℂ)) (Z : Chain q 𝔇.N) : HomCF 𝔇 S T Z Z :=
  ⟨0, 0, suppInC_zero S, suppInC_zero T, allGood_zero, by simp⟩

theorem HomCF.symm {S T : Set (Fin 𝔇.N → ℂ)} {Z Z' : Chain q 𝔇.N} (h : HomCF 𝔇 S T Z Z') :
    HomCF 𝔇 S T Z' Z := by
  obtain ⟨e, d, he, hd, hg, h⟩ := h
  refine ⟨-e, -d, suppInC_neg he, suppInC_neg hd, allGood_neg hg, ?_⟩
  rw [map_neg, ← neg_add, ← h, neg_sub]

theorem HomCF.trans {S T : Set (Fin 𝔇.N → ℂ)} {Z Z' Z'' : Chain q 𝔇.N} (h : HomCF 𝔇 S T Z Z')
    (h' : HomCF 𝔇 S T Z' Z'') : HomCF 𝔇 S T Z Z'' := by
  obtain ⟨e, d, he, hd, hg, h⟩ := h
  obtain ⟨e', d', he', hd', hg', h'⟩ := h'
  refine ⟨e + e', d + d', suppInC_add he he', suppInC_add hd hd', allGood_add hg hg', ?_⟩
  rw [map_add, show Z - Z'' = (Z - Z') + (Z' - Z'') by abel, h, h']; abel

theorem HomCF.mono {S T S' T' : Set (Fin 𝔇.N → ℂ)} {Z Z' : Chain q 𝔇.N} (h : HomCF 𝔇 S T Z Z')
    (hS : S ⊆ S') (hT : T ⊆ T') : HomCF 𝔇 S' T' Z Z' := by
  obtain ⟨e, d, he, hd, hg, h⟩ := h
  exact ⟨e, d, suppInC_mono he hS, suppInC_mono hd hT, hg, h⟩

/-- Push-forward along a smooth map of pairs which preserves the faces. -/
theorem HomCF.push {S T S' T' : Set (Fin 𝔇.N → ℂ)} {Z Z' : Chain q 𝔇.N} (h : HomCF 𝔇 S T Z Z')
    {f : (Fin 𝔇.N → ℂ) → (Fin 𝔇.N → ℂ)} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hTS : T ⊆ S)
    (hfS : ∀ y ∈ S, f y ∈ S') (hfT : ∀ y ∈ T, f y ∈ T') (hfF : FacePres 𝔇 f T) :
    HomCF 𝔇 S' T' (TrivChains.push f Z) (TrivChains.push f Z') := by
  obtain ⟨e, d, he, hd, hg, h⟩ := h
  refine ⟨TrivChains.push f e, TrivChains.push f d, suppInC_push he hf.continuous.continuousOn hfS,
    suppInC_push hd hf.continuous.continuousOn hfT,
    allGood_push hg (fun c hc => (hd c hc).2) hfF hf, ?_⟩
  rw [← map_sub, h, map_add, push_bdry]

/-- **Homotopy invariance** for face-adapted relative cycles and face-preserving homotopies. -/
theorem homCF_homotopy' {Z : Chain q 𝔇.N} {S T S' T' : Set (Fin 𝔇.N → ℂ)}
    (hZ : RelCycC q Z S T) (hZf : BdryInFaces 𝔇 q Z) (hTS : T ⊆ S)
    {H : ℝ → (Fin 𝔇.N → ℂ) → (Fin 𝔇.N → ℂ)}
    (hH : ContinuousOn (fun p : ℝ × (Fin 𝔇.N → ℂ) => H p.1 p.2) (Icc (0 : ℝ) 1 ×ˢ S))
    (hHS : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ S, H t y ∈ S')
    (hHT : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ T, H t y ∈ T')
    (hHF : ∀ t ∈ Icc (0 : ℝ) 1, FacePres 𝔇 (H t) T) :
    HomCF 𝔇 S' T' (TrivChains.push (H 0) Z) (TrivChains.push (H 1) Z) := by
  cases q with
  | zero =>
    refine ⟨prism H Z, 0, suppInC_prism hZ hH hHS, suppInC_zero _, allGood_zero, ?_⟩
    rw [bdry_prism0, add_zero]
  | succ q =>
    refine ⟨prism H Z, prism H (bdry Z), suppInC_prism hZ.1 hH hHS,
      suppInC_prism hZ.2 (hH.mono (prod_mono subset_rfl hTS)) hHT,
      allGood_prism hZf (fun c hc => (hZ.2 c hc).2) hHF, ?_⟩
    rw [bdry_prism]; abel

/-- A map which is the identity on the images does not change the face-adapted class. -/
theorem homCF_push_of_eqOn {Z : Chain q 𝔇.N} {S T : Set (Fin 𝔇.N → ℂ)}
    (hZ : RelCycC q Z S T) (hZf : BdryInFaces 𝔇 q Z) (hTS : T ⊆ S)
    {f : (Fin 𝔇.N → ℂ) → (Fin 𝔇.N → ℂ)} (hf : ∀ y ∈ S, f y = y) :
    HomCF 𝔇 S T (TrivChains.push f Z) Z := by
  classical
  set H : ℝ → (Fin 𝔇.N → ℂ) → (Fin 𝔇.N → ℂ) := fun τ => if τ = 0 then f else id with hH
  have h := homCF_homotopy' (S' := S) (T' := T) hZ hZf hTS (H := H)
    ((continuous_snd.continuousOn).congr fun p hp => by
      by_cases h0 : p.1 = 0
      · simp [hH, h0, hf p.2 hp.2]
      · simp [hH, h0])
    (fun t _ y hy => by by_cases h0 : t = 0 <;> simp [hH, h0, hf y hy, hy])
    (fun t _ y hy => by by_cases h0 : t = 0 <;> simp [hH, h0, hf y (hTS hy), hy])
    (fun t _ y hy j ε _ hj => by
      by_cases h0 : t = 0 <;> simp [hH, h0, hf y (hTS hy), hj])
  simpa [hH, push_id] using h

/-- An isotopy preserving the faces. -/
def IsoFace {s₁ : ℂ} {ρ : ℝ} {K : Set (Fin 𝔇.N → ℂ)} (I : Iso 𝔇 s₁ ρ K) : Prop :=
  ∀ a ∈ ball s₁ ρ, FacePres 𝔇 (I.φ a) K

/-- **Push step**, face-adapted. -/
theorem homCF_iso_push {s₁ : ℂ} {ρ : ℝ} {K : Set (Fin 𝔇.N → ℂ)} (I : Iso 𝔇 s₁ ρ K)
    (hIf : IsoFace I) (hρ : 0 < ρ) {u : ℂ} (hu : u ∈ ball s₁ ρ) {W W' : Chain 𝔇.q 𝔇.N}
    (h : HomCF 𝔇 (𝔇.F s₁ ∩ K) (𝔇.D ∩ 𝔇.F s₁ ∩ K) W W') :
    HomCF 𝔇 (𝔇.F u) (𝔇.D ∩ 𝔇.F u) (TrivChains.push (I.φ u) W)
      (TrivChains.push (I.φ u) W') := by
  have hF : ∀ y ∈ 𝔇.F s₁ ∩ K, I.φ u y ∈ 𝔇.F u := fun y hy => by
    have := iso_mapsF I hρ hu (mem_ball_self hρ) hy.2 hy.1
    rwa [add_sub_cancel] at this
  refine h.push (contDiff_slice I.smooth u) (fun y hy => ⟨hy.1.2, hy.2⟩) hF
    (fun y hy => ⟨I.memD u hu y hy.2 hy.1.1, hF y ⟨hy.1.2, hy.2⟩⟩)
    fun y hy => hIf u hu y hy.2

theorem homCF_shift {s₁ : ℂ} {ρ : ℝ} {K : Set (Fin 𝔇.N → ℂ)} (I : Iso 𝔇 s₁ ρ K)
    (hIf : IsoFace I) (hρ : 0 < ρ)
    {G : ℝ → (Fin 𝔇.N → ℂ) → (Fin 𝔇.N → ℂ)} {S₀ : Set (Fin 𝔇.N → ℂ)} {Z : Chain 𝔇.q 𝔇.N}
    (hZ : RelCycC 𝔇.q Z S₀ (𝔇.D ∩ S₀)) (hZf : BdryInFaces 𝔇 𝔇.q Z) {a b r₀ r : ℝ}
    (hr₀ : r₀ ∈ Icc a b) (hr : r ∈ Icc a b)
    (hs₁ : s₁ = ((r₀ : ℂ))⁻¹) (hpos : ∀ t ∈ Icc a b, 0 < t)
    (hGc : ContinuousOn (fun p : ℝ × (Fin 𝔇.N → ℂ) => G p.1 p.2) (Icc a b ×ˢ S₀))
    (hGF : ∀ t ∈ Icc a b, ∀ y ∈ S₀, G t y ∈ 𝔇.F ((t : ℂ))⁻¹ ∧ G t y ∈ K)
    (hGD : ∀ t ∈ Icc a b, ∀ y ∈ 𝔇.D ∩ S₀, G t y ∈ 𝔇.D)
    (hGf : ∀ t ∈ Icc a b, FacePres 𝔇 (G t) (𝔇.D ∩ S₀))
    (hball : ∀ t ∈ Icc a b, ((t : ℂ))⁻¹ ∈ ball s₁ ρ ∧
      ((r : ℂ))⁻¹ - ((t : ℂ))⁻¹ + s₁ ∈ ball s₁ ρ) :
    HomCF 𝔇 (𝔇.F ((r : ℂ))⁻¹) (𝔇.D ∩ 𝔇.F ((r : ℂ))⁻¹)
      (TrivChains.push (I.φ ((r : ℂ))⁻¹) (TrivChains.push (G r₀) Z))
      (TrivChains.push (G r) Z) := by
  set tt : ℝ → ℝ := fun τ => r₀ + τ * (r - r₀) with htt
  have htt_mem : ∀ τ ∈ Icc (0 : ℝ) 1, tt τ ∈ Icc a b := fun τ hτ => by
    have h1 := hτ.1; have h2 := hτ.2
    constructor
    · rcases le_total r₀ r with h | h <;> nlinarith [hr₀.1, hr.1]
    · rcases le_total r₀ r with h | h <;> nlinarith [hr₀.2, hr.2]
  set H : ℝ → (Fin 𝔇.N → ℂ) → (Fin 𝔇.N → ℂ) :=
    fun τ y => I.φ (((r : ℂ))⁻¹ - ((tt τ : ℝ) : ℂ)⁻¹ + s₁) (G (tt τ) y) with hH
  have hcont : ContinuousOn (fun p : ℝ × (Fin 𝔇.N → ℂ) => H p.1 p.2) (Icc (0 : ℝ) 1 ×ˢ S₀) := by
    have hφ : Continuous fun p : ℂ × (Fin 𝔇.N → ℂ) => I.φ p.1 p.2 := I.smooth.continuous
    have htc : Continuous tt := continuous_const.add (continuous_id.mul continuous_const)
    have hinv : ContinuousOn (fun p : ℝ × (Fin 𝔇.N → ℂ) => ((tt p.1 : ℝ) : ℂ)⁻¹)
        (Icc (0 : ℝ) 1 ×ˢ S₀) := by
      refine ContinuousOn.inv₀ (Complex.continuous_ofReal.comp
        (htc.comp continuous_fst)).continuousOn fun p hp => ?_
      exact Complex.ofReal_ne_zero.2 (hpos _ (htt_mem _ hp.1)).ne'
    have hG : ContinuousOn (fun p : ℝ × (Fin 𝔇.N → ℂ) => G (tt p.1) p.2) (Icc (0 : ℝ) 1 ×ˢ S₀) :=
      hGc.comp ((htc.comp continuous_fst).prodMk continuous_snd).continuousOn
        fun p hp => ⟨htt_mem _ hp.1, hp.2⟩
    exact hφ.comp_continuousOn ((continuousOn_const.sub hinv).add continuousOn_const |>.prodMk hG)
  have hmapF : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ y ∈ S₀, H τ y ∈ 𝔇.F ((r : ℂ))⁻¹ := fun τ hτ y hy => by
    obtain ⟨hF, hK⟩ := hGF _ (htt_mem τ hτ) y hy
    obtain ⟨hb1, hb2⟩ := hball _ (htt_mem τ hτ)
    have := iso_mapsF I hρ hb2 hb1 hK hF
    rwa [show ((tt τ : ℝ) : ℂ)⁻¹ + (((r : ℂ))⁻¹ - ((tt τ : ℝ) : ℂ)⁻¹ + s₁ - s₁) = ((r : ℂ))⁻¹ by
      ring] at this
  have hmapD : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ y ∈ 𝔇.D ∩ S₀, H τ y ∈ 𝔇.D ∩ 𝔇.F ((r : ℂ))⁻¹ :=
    fun τ hτ y hy => ⟨I.memD _ (hball _ (htt_mem τ hτ)).2 _ (hGF _ (htt_mem τ hτ) y hy.2).2
      (hGD _ (htt_mem τ hτ) y hy), hmapF τ hτ y hy.2⟩
  have hface : ∀ τ ∈ Icc (0 : ℝ) 1, FacePres 𝔇 (H τ) (𝔇.D ∩ S₀) := fun τ hτ y hy j ε hε hj =>
    hIf _ (hball _ (htt_mem τ hτ)).2 _ (hGF _ (htt_mem τ hτ) y hy.2).2 j ε hε
      (hGf _ (htt_mem τ hτ) y hy j ε hε hj)
  have hh : HomCF 𝔇 (𝔇.F ((r : ℂ))⁻¹) (𝔇.D ∩ 𝔇.F ((r : ℂ))⁻¹) (TrivChains.push (H 0) Z)
      (TrivChains.push (H 1) Z) :=
    homCF_homotopy' hZ hZf inter_subset_right hcont hmapF hmapD hface
  have h0 : H 0 = I.φ ((r : ℂ))⁻¹ ∘ G r₀ := by
    funext y; simp only [hH, htt, zero_mul, add_zero, Function.comp_apply]
    rw [← hs₁, sub_add_cancel]
  have h1 : H 1 = G r := by
    funext y; simp only [hH, htt, one_mul, add_sub_cancel, sub_self, zero_add, I.init, id]
  rw [h0, h1, ← push_comp] at hh
  exact hh

end SemialgMoments.ArithVar.VarN.RayTop
