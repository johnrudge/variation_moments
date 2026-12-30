module

public import SemialgMoments.Families.PrismSpace

/-!
# Gluing complexes over a base complex

Triangulation, stage T5c. Let `L` be a simplicial complex in `E`.

* `mem_convexHull_filter`: if the vertices of `A ⊆ E × ℝ` lie over a face `s` of `L` and the
  projection of `x ∈ conv A` lies in `conv t` with `t ⊆ s`, then `x` lies in the hull of the
  vertices of `A` over `t`.
* **`glue`**: complexes `C i`, each lying over a face `sb i` of `L`, such that the part of a face
  of `C i` over `sb j` is a face of `C j`, glue to one complex. Its faces are all the faces of all
  the `C i`.
-/

@[expose] public section
noncomputable section

open Set Finset Topology

namespace SemialgMoments.Families.OMin

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [DecidableEq E]
variable {L : Geometry.SimplicialComplex ℝ E}

theorem mem_convexHull_filter {s : Finset E} (hs : s ∈ L.faces) {A : Finset (E × ℝ)}
    (hA : ∀ a ∈ A, a.1 ∈ s) {x : E × ℝ} (hx : x ∈ convexHull ℝ (↑A : Set (E × ℝ)))
    {t : Finset E} (hts : t ⊆ s) (hxt : x.1 ∈ convexHull ℝ (↑t : Set E)) :
    x ∈ convexHull ℝ (↑(A.filter fun a => a.1 ∈ t) : Set (E × ℝ)) := by
  obtain ⟨w, hw0, hw1, hwx⟩ := Finset.mem_convexHull'.1 hx
  obtain ⟨ν, hν0, hν1, hνx⟩ := Finset.mem_convexHull'.1 hxt
  set μ : E → ℝ := fun v => ∑ a ∈ A with a.1 = v, w a
  have hμ1 : ∑ v ∈ s, μ v = 1 := by
    simp only [μ]; rw [Finset.sum_fiberwise_of_maps_to hA]; exact hw1
  have hμx : ∑ v ∈ s, μ v • v = x.1 := by
    rw [← hwx, Prod.fst_sum]
    simp only [μ, Finset.sum_smul]
    conv_rhs => rw [← Finset.sum_fiberwise_of_maps_to hA]
    refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun a ha => ?_
    rw [Prod.smul_fst, (Finset.mem_filter.1 ha).2]
  set ν' : E → ℝ := fun v => if v ∈ t then ν v else 0
  have hν1' : ∑ v ∈ s, ν' v = 1 := by
    simp only [ν']; rw [Finset.sum_ite_mem, Finset.inter_eq_right.2 hts]; exact hν1
  have hνx' : ∑ v ∈ s, ν' v • v = x.1 := by
    simp only [ν', ite_smul, zero_smul]; rw [Finset.sum_ite_mem, Finset.inter_eq_right.2 hts]
    exact hνx
  have heq := (L.indep hs).eq_of_sum_eq_sum_subtype (w₁ := μ) (w₂ := ν') (hμ1.trans hν1'.symm)
    (hμx.trans hνx'.symm)
  have hzero : ∀ a ∈ A, a.1 ∉ t → w a = 0 := fun a ha hat => by
    have h1 : μ a.1 = 0 := by rw [heq _ (hA a ha)]; simp [ν', hat]
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun b hb => hw0 b (Finset.mem_filter.1 hb).1).1 h1
    exact h2 a (Finset.mem_filter.2 ⟨ha, rfl⟩)
  refine Finset.mem_convexHull'.2 ⟨w, fun a ha => hw0 a (Finset.mem_filter.1 ha).1, ?_, ?_⟩
  · rw [Finset.sum_filter_of_ne fun a ha hne => by_contra fun hat => hne (hzero a ha hat)]
    exact hw1
  · rw [Finset.sum_filter_of_ne fun a ha hne => by_contra fun hat =>
      hne (by rw [hzero a ha hat, zero_smul])]
    exact hwx

theorem fst_mem_convexHull {s : Finset E} {A : Finset (E × ℝ)} (hA : ∀ a ∈ A, a.1 ∈ s)
    {x : E × ℝ} (hx : x ∈ convexHull ℝ (↑A : Set (E × ℝ))) :
    x.1 ∈ convexHull ℝ (↑s : Set E) := by
  have : x.1 ∈ (LinearMap.fst ℝ E ℝ) '' convexHull ℝ (↑A : Set (E × ℝ)) := ⟨x, hx, rfl⟩
  rw [LinearMap.image_convexHull] at this
  refine convexHull_mono ?_ this
  rintro _ ⟨a, ha, rfl⟩
  exact Finset.mem_coe.2 (hA a (Finset.mem_coe.1 ha))

/-- **Gluing.** -/
def glue {ι : Type*} (C : ι → Geometry.SimplicialComplex ℝ (E × ℝ)) (sb : ι → Finset E)
    (hsb : ∀ i, sb i ∈ L.faces) (hover : ∀ i, ∀ A ∈ (C i).faces, ∀ a ∈ A, a.1 ∈ sb i)
    (hres : ∀ i j, ∀ A ∈ (C i).faces, (A.filter fun a => a.1 ∈ sb j).Nonempty →
      (A.filter fun a => a.1 ∈ sb j) ∈ (C j).faces) :
    Geometry.SimplicialComplex ℝ (E × ℝ) where
  faces := ⋃ i, (C i).faces
  isRelLowerSet_faces := by
    intro A hA
    obtain ⟨i, hi⟩ := mem_iUnion.1 hA
    exact ⟨(C i).nonempty_of_mem_faces hi, fun B hBA hB =>
      mem_iUnion.2 ⟨i, (C i).down_closed hi hBA hB⟩⟩
  indep := by
    intro A hA
    obtain ⟨i, hi⟩ := mem_iUnion.1 hA
    exact (C i).indep hi
  inter_subset_convexHull := by
    intro A B hA hB x ⟨hxA, hxB⟩
    obtain ⟨i, hi⟩ := mem_iUnion.1 hA
    obtain ⟨j, hj⟩ := mem_iUnion.1 hB
    have h1 := fst_mem_convexHull (hover i A hi) hxA
    have h2 := fst_mem_convexHull (hover j B hj) hxB
    have h3 : x.1 ∈ convexHull ℝ (↑(sb i ∩ sb j) : Set E) := by
      rw [Finset.coe_inter]; exact L.inter_subset_convexHull (hsb i) (hsb j) ⟨h1, h2⟩
    have h4 := mem_convexHull_filter (hsb i) (hover i A hi) hxA Finset.inter_subset_left h3
    have hfil : (A.filter fun a => a.1 ∈ sb i ∩ sb j) = A.filter fun a => a.1 ∈ sb j :=
      Finset.filter_congr fun a ha => by
        rw [Finset.mem_inter]; exact ⟨fun h => h.2, fun h => ⟨hover i A hi a ha, h⟩⟩
    rw [hfil] at h4
    have hne : (A.filter fun a => a.1 ∈ sb j).Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      rw [h, Finset.coe_empty, convexHull_empty] at h4
      exact h4
    have h5 := (C j).inter_subset_convexHull (hres i j A hi hne) hj ⟨h4, hxB⟩
    refine convexHull_mono ?_ h5
    intro y hy
    obtain ⟨hy1, hy2⟩ := hy
    exact ⟨Finset.mem_coe.2 (Finset.mem_filter.1 (Finset.mem_coe.1 hy1)).1, hy2⟩

theorem glue_space {ι : Type*} (C : ι → Geometry.SimplicialComplex ℝ (E × ℝ)) (sb : ι → Finset E)
    (hsb : ∀ i, sb i ∈ L.faces) (hover : ∀ i, ∀ A ∈ (C i).faces, ∀ a ∈ A, a.1 ∈ sb i)
    (hres : ∀ i j, ∀ A ∈ (C i).faces, (A.filter fun a => a.1 ∈ sb j).Nonempty →
      (A.filter fun a => a.1 ∈ sb j) ∈ (C j).faces) :
    (glue (L := L) C sb hsb hover hres).space = ⋃ i, (C i).space := by
  ext x
  simp only [Geometry.SimplicialComplex.mem_space_iff, mem_iUnion]
  constructor
  · rintro ⟨A, hA, hx⟩
    obtain ⟨i, hi⟩ := mem_iUnion.1 hA
    exact ⟨i, A, hi, hx⟩
  · rintro ⟨i, A, hi, hx⟩
    exact ⟨A, mem_iUnion.2 ⟨i, hi⟩, hx⟩

end SemialgMoments.Families.OMin
