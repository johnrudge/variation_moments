module

public import SemialgMoments.Families.RootExtend
public import Mathlib.Analysis.Convex.SimplicialComplex.Basic

/-!
# Simplicial complexes and semialgebraic triangulations

Triangulation, stage T2.

* `openSimplex s`: the points with strictly positive barycentric coordinates in the vertices `s`.
* `exists_openSimplex_of_mem_convexHull`: a closed simplex is the union of the open simplices of
  its faces.
* **`SimplicialComplex.eq_of_mem_openSimplex`**: in a simplicial complex, distinct faces have
  disjoint open simplices. This uses uniqueness of barycentric coordinates.
* `SimplicialComplex.space_eq_iUnion_openSimplex`: the space of a complex is partitioned by the
  open simplices of its faces.
* `IsTriang S 𝒮`: a semialgebraic triangulation of `S` compatible with the sets in `𝒮`. It is a
  finite simplicial complex `K` and a semialgebraic homeomorphism `Φ : |K| → S` such that the
  image of every open simplex lies in, or is disjoint from, each `T ∈ 𝒮`.
-/

@[expose] public section
noncomputable section

open Set Finset Topology

namespace SemialgMoments.Families.OMin

open OAI.NumberTheory.Transcendence.Geo

local notation "U" => (Set.univ : Set ℝ)

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The open simplex spanned by `s`. -/
def openSimplex (s : Finset E) : Set E :=
  {x | ∃ w : E → ℝ, (∀ v ∈ s, 0 < w v) ∧ ∑ v ∈ s, w v = 1 ∧ ∑ v ∈ s, w v • v = x}

theorem openSimplex_subset_convexHull (s : Finset E) :
    openSimplex s ⊆ convexHull ℝ (s : Set E) := by
  rintro x ⟨w, hw0, hw1, rfl⟩
  exact Finset.mem_convexHull'.2 ⟨w, fun v hv => (hw0 v hv).le, hw1, rfl⟩

/-- A closed simplex is the union of the open simplices of its faces. -/
theorem exists_openSimplex_of_mem_convexHull {s : Finset E} {x : E}
    (hx : x ∈ convexHull ℝ (s : Set E)) : ∃ t ⊆ s, t.Nonempty ∧ x ∈ openSimplex t := by
  classical
  obtain ⟨w, hw0, hw1, rfl⟩ := Finset.mem_convexHull'.1 hx
  set t := s.filter fun v => 0 < w v
  have hzero : ∀ v ∈ s, v ∉ t → w v = 0 := fun v hv hvt => by
    have : ¬ 0 < w v := fun h => hvt (Finset.mem_filter.2 ⟨hv, h⟩)
    exact le_antisymm (not_lt.1 this) (hw0 v hv)
  have hsum : ∑ v ∈ t, w v = ∑ v ∈ s, w v :=
    Finset.sum_subset (Finset.filter_subset _ _) fun v hv hvt => hzero v hv hvt
  have hsum' : ∑ v ∈ t, w v • v = ∑ v ∈ s, w v • v :=
    Finset.sum_subset (Finset.filter_subset _ _) fun v hv hvt => by rw [hzero v hv hvt, zero_smul]
  refine ⟨t, Finset.filter_subset _ _, ?_, w, fun v hv => (Finset.mem_filter.1 hv).2,
    hsum.trans hw1, hsum'⟩
  by_contra hne
  rw [Finset.not_nonempty_iff_eq_empty] at hne
  rw [hne, Finset.sum_empty] at hsum
  linarith

namespace SimplicialComplex

variable {K : Geometry.SimplicialComplex ℝ E}

/-- **Distinct faces of a simplicial complex have disjoint open simplices.** -/
theorem subset_of_mem_openSimplex {s t : Finset E} (hs : s ∈ K.faces) (ht : t ∈ K.faces) {x : E}
    (hxs : x ∈ openSimplex s) (hxt : x ∈ openSimplex t) : s ⊆ t := by
  classical
  have hmem : x ∈ convexHull ℝ ((s ∩ t : Finset E) : Set E) := by
    rw [Finset.coe_inter]
    exact K.inter_subset_convexHull hs ht
      ⟨openSimplex_subset_convexHull s hxs, openSimplex_subset_convexHull t hxt⟩
  obtain ⟨u, hu0, hu1, hux⟩ := Finset.mem_convexHull'.1 hmem
  obtain ⟨w, hw0, hw1, hwx⟩ := hxs
  set u' : E → ℝ := fun v => if v ∈ t then u v else 0
  have h1 : ∑ v ∈ s, u' v = 1 := by
    simp only [u']; rw [Finset.sum_ite_mem]; exact hu1
  have h2 : ∑ v ∈ s, u' v • v = x := by
    simp only [u', ite_smul, zero_smul]; rw [Finset.sum_ite_mem]; exact hux
  have heq := (K.indep hs).eq_of_sum_eq_sum_subtype (w₁ := w) (w₂ := u') (hw1.trans h1.symm)
    (hwx.trans h2.symm)
  intro v hv
  have := heq v hv
  by_contra hvt
  have h0 : u' v = 0 := by simp [u', hvt]
  linarith [hw0 v hv]

theorem eq_of_mem_openSimplex {s t : Finset E} (hs : s ∈ K.faces) (ht : t ∈ K.faces) {x : E}
    (hxs : x ∈ openSimplex s) (hxt : x ∈ openSimplex t) : s = t :=
  Finset.Subset.antisymm (subset_of_mem_openSimplex hs ht hxs hxt)
    (subset_of_mem_openSimplex ht hs hxt hxs)

/-- The space of a complex is the union of the open simplices of its faces. -/
theorem space_eq_iUnion_openSimplex :
    K.space = ⋃ s ∈ K.faces, openSimplex s := by
  ext x
  constructor
  · intro hx
    obtain ⟨s, hs, hxs⟩ := Geometry.SimplicialComplex.mem_space_iff.1 hx
    obtain ⟨t, hts, htne, hxt⟩ := exists_openSimplex_of_mem_convexHull hxs
    exact mem_iUnion₂.2 ⟨t, K.down_closed hs hts htne, hxt⟩
  · intro hx
    obtain ⟨s, hs, hxs⟩ := mem_iUnion₂.1 hx
    exact Geometry.SimplicialComplex.mem_space_iff.2 ⟨s, hs, openSimplex_subset_convexHull s hxs⟩

end SimplicialComplex

/-- **A semialgebraic triangulation of `S` compatible with `𝒮`.** -/
def IsTriang {n : ℕ} (S : Set (Fin n → ℝ)) (𝒮 : Set (Set (Fin n → ℝ))) : Prop :=
  ∃ (K : Geometry.SimplicialComplex ℝ (Fin n → ℝ)) (Φ Ψ : (Fin n → ℝ) → (Fin n → ℝ)),
    K.faces.Finite ∧ SA U Φ ∧ SA U Ψ ∧ ContinuousOn Φ K.space ∧ ContinuousOn Ψ S ∧
    MapsTo Φ K.space S ∧ MapsTo Ψ S K.space ∧ (∀ x ∈ K.space, Ψ (Φ x) = x) ∧
    (∀ y ∈ S, Φ (Ψ y) = y) ∧
    ∀ T ∈ 𝒮, ∀ s ∈ K.faces, Φ '' openSimplex s ⊆ T ∨ Disjoint (Φ '' openSimplex s) T

end SemialgMoments.Families.OMin
