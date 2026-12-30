module

public import SemialgMoments.Families.HardtPL

/-!
# Subcomplexes cut out by a closed set

Hardt over `(0, ε)`, stage H5.

* `subcx K P hP`: the faces of `K` satisfying a property closed under passing to faces.
* `closure_openSimplex_eq`: the closure of an open simplex is the closed simplex.
* **`select_rtri`**: let `Θ` be a continuous injection of `|Q|` whose image contains a closed set
  `S`. Suppose each open simplex maps into `S` or misses it, and those mapping into `S` are
  adapted to sets `T i`. Then the faces mapping into `S` form a subcomplex, and `Θ` restricted to
  it is a triangulation of `S` (`RTri`).
-/

@[expose] public section
noncomputable section

set_option linter.deprecated false

open Set Finset Topology

namespace SemialgMoments.Families.OMin

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]

/-- The subcomplex of faces with a property closed under passing to nonempty subfaces. -/
def subcx (K : Geometry.SimplicialComplex ℝ E) (P : Finset E → Prop)
    (hP : ∀ s ∈ K.faces, P s → ∀ t ⊆ s, t.Nonempty → P t) : Geometry.SimplicialComplex ℝ E where
  faces := {s | s ∈ K.faces ∧ P s}
  isRelLowerSet_faces := by
    rintro s ⟨hs, hPs⟩
    refine ⟨K.nonempty_of_mem_faces hs, fun t hts ht => ⟨K.down_closed hs hts ht, hP s hs hPs t hts ht⟩⟩
  indep := fun hs => K.indep hs.1
  inter_subset_convexHull := fun hs ht => K.inter_subset_convexHull hs.1 ht.1

theorem closure_openSimplex_eq {s : Finset E} (hs : s.Nonempty) :
    closure (openSimplex s) = convexHull ℝ (↑s : Set E) :=
  subset_antisymm (closure_minimal (openSimplex_subset_convexHull s)
    (Set.Finite.isCompact_convexHull (𝕜 := ℝ) s.finite_toSet).isClosed)
    (convexHull_subset_closure_openSimplex hs)

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] {ι : Type*}

/-- **Selecting the subcomplex over a closed set.** -/
theorem select_rtri {Q : Geometry.SimplicialComplex ℝ E} (hQ : Q.faces.Finite) {Θ : E → Y}
    (hc : ContinuousOn Θ Q.space) (hi : InjOn Θ Q.space) {S : Set Y} (hS : IsClosed S)
    (hSsub : S ⊆ Θ '' Q.space) (hdich : ∀ A ∈ Q.faces, Θ '' openSimplex A ⊆ S ∨
      Disjoint (Θ '' openSimplex A) S)
    {T : ι → Set Y} (hT : ∀ i, ∀ A ∈ Q.faces, Θ '' openSimplex A ⊆ S →
      ∀ p ∈ openSimplex A, ∀ q ∈ openSimplex A, (Θ p ∈ T i ↔ Θ q ∈ T i))
    {r : E →L[ℝ] ℝ} {ρ : Y → ℝ} (hρ : ∀ p ∈ Q.space, ρ (Θ p) = r p) :
    ∃ hP, RTri (subcx Q (fun A => Θ '' openSimplex A ⊆ S) hP) r ρ S T Θ := by
  -- the image of a closed face whose open face maps into `S`
  have hcl : ∀ A ∈ Q.faces, Θ '' openSimplex A ⊆ S → Θ '' convexHull ℝ (↑A : Set E) ⊆ S := by
    intro A hA hsub
    have hne := Q.nonempty_of_mem_faces hA
    have hcA : ContinuousOn Θ (closure (openSimplex A)) := by
      rw [closure_openSimplex_eq hne]
      exact hc.mono fun p hp => Geometry.SimplicialComplex.mem_space_iff.2 ⟨A, hA, hp⟩
    rw [← closure_openSimplex_eq hne]
    exact (hcA.image_closure).trans (closure_minimal hsub hS)
  have hP : ∀ s ∈ Q.faces, Θ '' openSimplex s ⊆ S → ∀ t ⊆ s, t.Nonempty →
      Θ '' openSimplex t ⊆ S := by
    intro s hs hsub t hts _
    refine (image_mono fun p hp => ?_).trans (hcl s hs hsub)
    exact convexHull_mono (Finset.coe_subset.2 hts) (openSimplex_subset_convexHull t hp)
  have hspace : (subcx Q (fun A => Θ '' openSimplex A ⊆ S) hP).space ⊆ Q.space := by
    intro p hp
    obtain ⟨A, hA, hpA⟩ := Geometry.SimplicialComplex.mem_space_iff.1 hp
    exact Geometry.SimplicialComplex.mem_space_iff.2 ⟨A, hA.1, hpA⟩
  refine ⟨hP, ⟨hQ.subset fun s hs => hs.1, hc.mono hspace, hi.mono hspace, ?_,
    fun p hp => hρ p (hspace hp), fun i A hA p hp q hq => hT i A hA.1 hA.2 p hp q hq⟩⟩
  apply subset_antisymm
  · rintro _ ⟨p, hp, rfl⟩
    obtain ⟨A, hA, hpA⟩ := Geometry.SimplicialComplex.mem_space_iff.1 hp
    exact hcl A hA.1 hA.2 (mem_image_of_mem Θ hpA)
  · intro y hy
    obtain ⟨p, hp, rfl⟩ := hSsub hy
    obtain ⟨hc', hpc⟩ := carrier_spec hp
    have hin : Θ '' openSimplex (carrier Q p) ⊆ S := by
      rcases hdich _ hc' with h | h
      · exact h
      · exact absurd hy (Set.disjoint_left.1 h (mem_image_of_mem Θ hpc))
    exact mem_image_of_mem Θ (Geometry.SimplicialComplex.mem_space_iff.2
      ⟨_, ⟨hc', hin⟩, openSimplex_subset_convexHull _ hpc⟩)

end SemialgMoments.Families.OMin
