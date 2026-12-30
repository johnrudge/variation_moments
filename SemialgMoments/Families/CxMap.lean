module

public import SemialgMoments.Families.LevelTri

/-!
# Simplicial complexes along linear equivalences

`cxMap K e`: the image of a simplicial complex under a continuous linear equivalence;
`space_cxMap`, `openSimplex_image`, and **`RTri.cxMap`**: level-preserving triangulations
transport along the domain.
-/

@[expose] public section
noncomputable section

open Set

namespace SemialgMoments.Families.OMin

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [DecidableEq F]

theorem image_convexHull_clm (e : E ≃L[ℝ] F) (A : Set E) :
    e '' convexHull ℝ A = convexHull ℝ (e '' A) :=
  LinearMap.image_convexHull (e : E →ₗ[ℝ] F) A

/-- The image of a simplicial complex under a linear equivalence. -/
def cxMap (K : Geometry.SimplicialComplex ℝ E) (e : E ≃L[ℝ] F) :
    Geometry.SimplicialComplex ℝ F where
  faces := (fun s => s.image e) '' K.faces
  isRelLowerSet_faces := by
    rintro _ ⟨s, hs, rfl⟩
    refine ⟨(K.nonempty_of_mem_faces hs).image _, fun t hts ht => ?_⟩
    refine ⟨t.image e.symm, K.down_closed hs (fun x hx => ?_) (ht.image _), ?_⟩
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 (hts hy)
      simpa using hz
    · ext x; simp
  indep := by
    rintro _ ⟨s, hs, rfl⟩
    have h := (e.toLinearEquiv.toAffineEquiv.affineIndependent_set_of_eq_iff
      (s := (↑s : Set E))).2 (K.indep hs)
    have he : (e.toLinearEquiv.toAffineEquiv : E → F) '' ↑s = ↑(s.image e) := by
      rw [Finset.coe_image]; rfl
    rw [he] at h
    exact h
  inter_subset_convexHull := by
    rintro _ _ ⟨s, hs, rfl⟩ ⟨t, ht, rfl⟩
    simp only [Finset.coe_image]
    rw [← image_convexHull_clm, ← image_convexHull_clm, ← Set.image_inter e.injective,
      ← Set.image_inter e.injective, ← image_convexHull_clm]
    exact Set.image_mono (K.inter_subset_convexHull hs ht)

variable {K : Geometry.SimplicialComplex ℝ E} {e : E ≃L[ℝ] F}

theorem cxMap_faces_finite (hK : K.faces.Finite) : (cxMap K e).faces.Finite := hK.image _

theorem space_cxMap : (cxMap K e).space = e '' K.space := by
  ext x
  simp only [Geometry.SimplicialComplex.mem_space_iff]
  constructor
  · rintro ⟨_, ⟨s, hs, rfl⟩, hx⟩
    rw [Finset.coe_image, ← image_convexHull_clm] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    exact ⟨y, Geometry.SimplicialComplex.mem_space_iff.2 ⟨s, hs, hy⟩, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨s, hs, hys⟩ := Geometry.SimplicialComplex.mem_space_iff.1 hy
    refine ⟨s.image e, ⟨s, hs, rfl⟩, ?_⟩
    rw [Finset.coe_image, ← image_convexHull_clm]
    exact mem_image_of_mem e hys

theorem openSimplex_image (s : Finset E) (e : E ≃L[ℝ] F) :
    openSimplex (s.image e) = e '' openSimplex s := by
  ext x
  constructor
  · rintro ⟨w, hw0, hw1, hw2⟩
    refine ⟨∑ v ∈ s, w (e v) • v, ⟨fun v => w (e v), fun v hv => hw0 _ (Finset.mem_image_of_mem _ hv),
      ?_, rfl⟩, ?_⟩
    · rw [Finset.sum_image fun a _ b _ h => e.injective h] at hw1; exact hw1
    · rw [map_sum]; simp only [map_smul]
      rw [Finset.sum_image fun a _ b _ h => e.injective h] at hw2; exact hw2
  · rintro ⟨y, ⟨w, hw0, hw1, rfl⟩, rfl⟩
    refine ⟨fun v => w (e.symm v), fun v hv => ?_, ?_, ?_⟩
    · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hv; simpa using hw0 u hu
    · rw [Finset.sum_image fun a _ b _ h => e.injective h]; simpa using hw1
    · rw [Finset.sum_image fun a _ b _ h => e.injective h, map_sum]; simp

variable {Y : Type*} [TopologicalSpace Y] {ι : Type*}

/-- **Level-preserving triangulations transport along the domain.** -/
theorem RTri.cxMap {r : E →L[ℝ] ℝ} {ρ : Y → ℝ} {S : Set Y} {T : ι → Set Y} {Φ : E → Y}
    (h : RTri K r ρ S T Φ) (e : E ≃L[ℝ] F) :
    RTri (OMin.cxMap K e) (r.comp (e.symm : F →L[ℝ] E)) ρ S T (Φ ∘ e.symm) := by
  have hmaps : MapsTo e.symm (OMin.cxMap K e).space K.space := by
    rw [space_cxMap]; rintro _ ⟨y, hy, rfl⟩; simpa using hy
  refine ⟨cxMap_faces_finite h.fin, h.cont.comp e.symm.continuous.continuousOn hmaps,
    fun p hp q hq he => e.symm.injective (h.inj (hmaps hp) (hmaps hq) he), ?_,
    fun p hp => h.pres _ (hmaps hp), ?_⟩
  · rw [space_cxMap, image_comp, ← image_comp e.symm e]
    simp [h.img]
  · rintro i _ ⟨s, hs, rfl⟩ p hp q hq
    rw [openSimplex_image] at hp hq
    obtain ⟨p, hp, rfl⟩ := hp
    obtain ⟨q, hq, rfl⟩ := hq
    simpa using h.adapt i s hs p hp q hq

end SemialgMoments.Families.OMin
