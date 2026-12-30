module

public import SemialgMoments.Families.RootExt

/-!
# Hardt over `(0, ε)` from a level-preserving triangulation

Hardt over `(0, ε)`, stage H4, as used in Lemma transport of `variation.tex`.

`RTri K r ρ S T Φ` says that `Φ : |K| → S` is a continuous injection onto `S` with
`ρ ∘ Φ = r`, for a linear form `r`. Each `T i` is a union of images of open simplices.

* **`hardt_of_rtri`**: then there are `b > 0` and maps `H t : Y → Y`, jointly continuous in
  `(t, y)` over `0 < t, ρ y < b`, such that for `y ∈ S` with `0 < ρ y < b`:
  * `H (ρ y) y = y`;
  * `H t y ∈ S` and `ρ (H t y) = t`;
  * `H (ρ y) (H t y) = y`;
  * `H t y ∈ T i ↔ y ∈ T i`.

  So `H t` restricted to the fibre `S ∩ {ρ = t₀}` is a homeomorphism of pairs onto
  `S ∩ {ρ = t}`, with inverse `H t₀`, and `H t₀` is the identity there.
-/

@[expose] public section
noncomputable section

set_option linter.deprecated false

open Set Finset Topology

namespace SemialgMoments.Families.OMin

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] {ι : Type*}

/-- A triangulation `Φ : |K| → S` carrying the linear form `r` to the level function `ρ`, adapted
to the sets `T i`. -/
structure RTri (K : Geometry.SimplicialComplex ℝ E) (r : E →L[ℝ] ℝ) (ρ : Y → ℝ) (S : Set Y)
    (T : ι → Set Y) (Φ : E → Y) : Prop where
  fin : K.faces.Finite
  cont : ContinuousOn Φ K.space
  inj : InjOn Φ K.space
  img : Φ '' K.space = S
  pres : ∀ p ∈ K.space, ρ (Φ p) = r p
  adapt : ∀ i, ∀ s ∈ K.faces, ∀ p ∈ openSimplex s, ∀ q ∈ openSimplex s, (Φ p ∈ T i ↔ Φ q ∈ T i)

variable {K : Geometry.SimplicialComplex ℝ E} {r : E →L[ℝ] ℝ}

/-- There is `b > 0` below which no vertex has a positive value of `r`. -/
theorem exists_gap (hK : K.faces.Finite) (r : E →L[ℝ] ℝ) :
    ∃ b > 0, ∀ s ∈ K.faces, ∀ v ∈ s, r v ≤ 0 ∨ b ≤ r v := by
  classical
  set V : Finset E := hK.toFinset.biUnion id
  set P : Finset ℝ := (V.filter fun v => 0 < r v).image r
  by_cases hP : P.Nonempty
  · refine ⟨P.min' hP, ?_, fun s hs v hv => ?_⟩
    · obtain ⟨x, hx, hxe⟩ := Finset.mem_image.1 (P.min'_mem hP)
      rw [← hxe]; exact (Finset.mem_filter.1 hx).2
    · by_cases h : 0 < r v
      · right
        refine P.min'_le _ (Finset.mem_image.2 ⟨v, Finset.mem_filter.2 ⟨?_, h⟩, rfl⟩)
        exact Finset.mem_biUnion.2 ⟨s, hK.mem_toFinset.2 hs, hv⟩
      · left; linarith
  · refine ⟨1, one_pos, fun s hs v hv => Or.inl ?_⟩
    by_contra h
    push Not at h
    exact hP ⟨r v, Finset.mem_image.2 ⟨v, Finset.mem_filter.2
      ⟨Finset.mem_biUnion.2 ⟨s, hK.mem_toFinset.2 hs, hv⟩, h⟩, rfl⟩⟩

/-- The slide of a point of an open simplex stays in that open simplex. -/
theorem gslide_openSimplex {b : ℝ} (hgap : ∀ s ∈ K.faces, ∀ v ∈ s, r v ≤ 0 ∨ b ≤ r v) {p : E}
    (hp : p ∈ K.space) (hpa : 0 < r p) (hpb : r p < b) {t : ℝ} (ht : 0 < t) (ht' : t < b) :
    gslide K r 0 t p ∈ openSimplex (carrier K p) := by
  obtain ⟨hc, hpc⟩ := carrier_spec hp
  set q := gslide K r 0 t p
  have hq : q ∈ convexHull ℝ (↑(carrier K p) : Set E) :=
    gslide_mem hgap hp hpa hpb hc (openSimplex_subset_convexHull _ hpc) ht ht'
  obtain ⟨hsub, hqf, hqo⟩ := carrier_sub hc hq
  have hqK : q ∈ K.space := Geometry.SimplicialComplex.mem_space_iff.2 ⟨_, hc, hq⟩
  have hrq : r q = t := gslide_level hgap hp hpa hpb t
  -- sliding back lands in the carrier of `q`
  have hback : gslide K r 0 (r p) q = p := by
    rw [gslide_gslide hgap hp hpa hpb ht ht', gslide_self hgap hp hpa hpb]
  have hpq : p ∈ convexHull ℝ (↑(carrier K q) : Set E) := by
    rw [← hback]
    exact gslide_mem hgap hqK (by rw [hrq]; exact ht) (by rw [hrq]; exact ht') hqf
      (openSimplex_subset_convexHull _ hqo) hpa hpb
  have h2 := (carrier_sub hqf hpq).1
  have heq : carrier K q = carrier K p := subset_antisymm hsub (by
    rwa [carrier_eq hc hpc] at h2)
  rw [← heq]; exact hqo

/-- The explicit trivialisation of `hardt_of_rtri`. -/
def hardtH (K : Geometry.SimplicialComplex ℝ E) (r : E →L[ℝ] ℝ) {Y : Type*} [Nonempty E]
    (Φ : E → Y) (t : ℝ) (y : Y) : Y :=
  Φ (gslide K r 0 t (Function.invFunOn Φ K.space y))

/-- **Hardt from a level-preserving triangulation**, with the explicit trivialisation. -/
theorem hardt_of_rtri' [Nonempty E] {ρ : Y → ℝ} {S : Set Y} {T : ι → Set Y} {Φ : E → Y}
    (h : RTri K r ρ S T Φ) :
    ∃ b > 0, (∀ s ∈ K.faces, ∀ v ∈ s, r v ≤ 0 ∨ b ≤ r v) ∧
      ContinuousOn (fun z : ℝ × Y => hardtH K r Φ z.1 z.2)
        {z | 0 < z.1 ∧ z.1 < b ∧ z.2 ∈ S ∧ 0 < ρ z.2 ∧ ρ z.2 < b} ∧
      ∀ y ∈ S, 0 < ρ y → ρ y < b → hardtH K r Φ (ρ y) y = y ∧
        ∀ t, 0 < t → t < b → hardtH K r Φ t y ∈ S ∧ ρ (hardtH K r Φ t y) = t ∧
          hardtH K r Φ (ρ y) (hardtH K r Φ t y) = y ∧
          ∀ i, (hardtH K r Φ t y ∈ T i ↔ y ∈ T i) := by
  unfold hardtH
  obtain ⟨b, hb, hgap⟩ := exists_gap h.fin r
  have hcpt : IsCompact K.space := by
    haveI : Finite K.faces := h.fin.to_subtype
    have : K.space = ⋃ s : K.faces, convexHull ℝ (↑(s : Finset E) : Set E) := by
      ext p
      rw [Geometry.SimplicialComplex.mem_space_iff, mem_iUnion]
      exact ⟨fun ⟨s, hs, hp⟩ => ⟨⟨s, hs⟩, hp⟩, fun ⟨s, hp⟩ => ⟨s, s.2, hp⟩⟩
    rw [this]
    exact isCompact_iUnion fun s => Set.Finite.isCompact_convexHull (𝕜 := ℝ) s.1.finite_toSet
  set Ψ := Function.invFunOn Φ K.space
  have hΨc : ContinuousOn Ψ S := by
    rw [← h.img]; exact continuousOn_invFunOn_image hcpt h.cont h.inj
  have hΨ : ∀ y ∈ S, Ψ y ∈ K.space ∧ Φ (Ψ y) = y := fun y hy => by
    rw [← h.img] at hy
    exact ⟨Function.invFunOn_mem hy, Function.invFunOn_eq hy⟩
  have hΨΦ : ∀ p ∈ K.space, Ψ (Φ p) = p := fun p hp =>
    h.inj.leftInvOn_invFunOn hp
  refine ⟨b, hb, hgap, ?_, fun y hy hy0 hyb => ?_⟩
  · -- continuity
    have h1 : ContinuousOn (fun z : ℝ × Y => (z.1, Ψ z.2))
        {z | 0 < z.1 ∧ z.1 < b ∧ z.2 ∈ S ∧ 0 < ρ z.2 ∧ ρ z.2 < b} :=
      continuous_fst.continuousOn.prodMk (hΨc.comp continuous_snd.continuousOn fun z hz => hz.2.2.1)
    have hmaps : MapsTo (fun z : ℝ × Y => (z.1, Ψ z.2))
        {z | 0 < z.1 ∧ z.1 < b ∧ z.2 ∈ S ∧ 0 < ρ z.2 ∧ ρ z.2 < b} (slab r 0 b K.space) := by
      rintro z ⟨h1, h2, h3, h4, h5⟩
      obtain ⟨hK, hΦ⟩ := hΨ z.2 h3
      have hr : r (Ψ z.2) = ρ z.2 := by rw [← h.pres _ hK, hΦ]
      exact ⟨h1, h2, hK, by rw [hr]; exact h4, by rw [hr]; exact h5⟩
    have h2 := (continuousOn_gslide h.fin hgap).comp h1 hmaps
    refine h.cont.comp h2 fun z hz => ?_
    have := hmaps hz
    exact gslide_space hgap this.2.2.1 this.2.2.2.1 this.2.2.2.2 this.1 this.2.1
  · obtain ⟨hK, hΦ⟩ := hΨ y hy
    have hr : r (Ψ y) = ρ y := by rw [← h.pres _ hK, hΦ]
    have hpa : 0 < r (Ψ y) := by rw [hr]; exact hy0
    have hpb : r (Ψ y) < b := by rw [hr]; exact hyb
    refine ⟨?_, fun t ht ht' => ?_⟩
    · rw [← hr, gslide_self hgap hK hpa hpb, hΦ]
    · have hqK := gslide_space hgap hK hpa hpb ht ht'
      refine ⟨h.img ▸ mem_image_of_mem Φ hqK, ?_, ?_, fun i => ?_⟩
      · rw [h.pres _ hqK, gslide_level hgap hK hpa hpb t]
      · rw [hΨΦ _ hqK, ← hr, gslide_gslide hgap hK hpa hpb ht ht', gslide_self hgap hK hpa hpb,
          hΦ]
      · obtain ⟨hc, hpc⟩ := carrier_spec hK
        have hqo := gslide_openSimplex hgap hK hpa hpb ht ht'
        have := h.adapt i _ hc _ hqo _ hpc
        rw [this, hΦ]

/-- **Hardt over `(0, b)` from a level-preserving triangulation.** -/
theorem hardt_of_rtri [Nonempty E] {ρ : Y → ℝ} {S : Set Y} {T : ι → Set Y} {Φ : E → Y}
    (h : RTri K r ρ S T Φ) :
    ∃ b > 0, ∃ H : ℝ → Y → Y,
      ContinuousOn (fun z : ℝ × Y => H z.1 z.2)
        {z | 0 < z.1 ∧ z.1 < b ∧ z.2 ∈ S ∧ 0 < ρ z.2 ∧ ρ z.2 < b} ∧
      ∀ y ∈ S, 0 < ρ y → ρ y < b → H (ρ y) y = y ∧
        ∀ t, 0 < t → t < b → H t y ∈ S ∧ ρ (H t y) = t ∧ H (ρ y) (H t y) = y ∧
          ∀ i, (H t y ∈ T i ↔ y ∈ T i) := by
  obtain ⟨b, hb, -, hc, hH⟩ := hardt_of_rtri' h
  exact ⟨b, hb, _, hc, hH⟩

end SemialgMoments.Families.OMin
