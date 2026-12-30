module

public import SemialgMoments.Families.Triang

/-!
# The complex of one simplex; triangulation in `ℝ⁰`

Triangulation, stage T3.

* `simplexComplex s hs`: the faces of one affinely independent simplex `s`. Its space is the
  convex hull of `s`.
* `isTriang_zero`: every subset of `ℝ⁰` (a point or empty) is triangulable, compatibly with any
  family of subsets. This is the base case of the induction on the dimension.
-/

@[expose] public section
noncomputable section

open Set Finset Topology

namespace SemialgMoments.Families.OMin

open OAI.NumberTheory.Transcendence.Geo

local notation "U" => (Set.univ : Set ℝ)

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The complex of all faces of one simplex. -/
def simplexComplex (s : Finset E) (hs : AffineIndependent ℝ ((↑) : s → E)) :
    Geometry.SimplicialComplex ℝ E where
  faces := {t | t.Nonempty ∧ t ⊆ s}
  isRelLowerSet_faces := fun t ht => ⟨ht.1, fun u hut hu => ⟨hu, hut.trans ht.2⟩⟩
  indep := fun {t} ht => hs.mono (s := (t : Set E)) (t := (s : Set E)) (by exact_mod_cast ht.2)
  inter_subset_convexHull := by
    intro t u ht hu x ⟨hxt, hxu⟩
    -- barycentric coordinates in `s` are unique
    classical
    obtain ⟨w, hw0, hw1, hwx⟩ := Finset.mem_convexHull'.1 hxt
    obtain ⟨w', hw0', hw1', hwx'⟩ := Finset.mem_convexHull'.1 hxu
    set a : E → ℝ := fun v => if v ∈ t then w v else 0
    set b : E → ℝ := fun v => if v ∈ u then w' v else 0
    have ha1 : ∑ v ∈ s, a v = 1 := by
      simp only [a]; rw [Finset.sum_ite_mem, Finset.inter_eq_right.2 ht.2]; exact hw1
    have hb1 : ∑ v ∈ s, b v = 1 := by
      simp only [b]; rw [Finset.sum_ite_mem, Finset.inter_eq_right.2 hu.2]; exact hw1'
    have hax : ∑ v ∈ s, a v • v = x := by
      simp only [a, ite_smul, zero_smul]; rw [Finset.sum_ite_mem, Finset.inter_eq_right.2 ht.2]
      exact hwx
    have hbx : ∑ v ∈ s, b v • v = x := by
      simp only [b, ite_smul, zero_smul]; rw [Finset.sum_ite_mem, Finset.inter_eq_right.2 hu.2]
      exact hwx'
    have heq := hs.eq_of_sum_eq_sum_subtype (ha1.trans hb1.symm) (hax.trans hbx.symm)
    rw [← Finset.coe_inter]
    refine Finset.mem_convexHull'.2 ⟨w, fun v hv => hw0 v (Finset.mem_inter.1 hv).1, ?_, ?_⟩
    · have hsub : ∀ v ∈ t, v ∉ t ∩ u → w v = 0 := fun v hvt hvtu => by
        have hvu : v ∉ u := fun h => hvtu (Finset.mem_inter.2 ⟨hvt, h⟩)
        have := heq v (ht.2 hvt)
        simpa [a, b, hvt, hvu] using this
      rw [Finset.sum_subset Finset.inter_subset_left hsub]; exact hw1
    · have hsub : ∀ v ∈ t, v ∉ t ∩ u → w v • v = 0 := fun v hvt hvtu => by
        have hvu : v ∉ u := fun h => hvtu (Finset.mem_inter.2 ⟨hvt, h⟩)
        have := heq v (ht.2 hvt)
        simp [a, b, hvt, hvu] at this
        rw [this, zero_smul]
      rw [Finset.sum_subset Finset.inter_subset_left hsub]; exact hwx

theorem simplexComplex_space (s : Finset E) (hs : AffineIndependent ℝ ((↑) : s → E))
    (hne : s.Nonempty) : (simplexComplex s hs).space = convexHull ℝ (s : Set E) := by
  ext x
  rw [Geometry.SimplicialComplex.mem_space_iff]
  constructor
  · rintro ⟨t, ⟨-, hts⟩, hx⟩
    exact convexHull_mono (by exact_mod_cast hts) hx
  · intro hx; exact ⟨s, ⟨hne, subset_rfl⟩, hx⟩

/-- **Triangulation in `ℝ⁰`.** -/
theorem isTriang_zero (S : Set (Fin 0 → ℝ)) (𝒮 : Set (Set (Fin 0 → ℝ))) : IsTriang S 𝒮 := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | ⟨p, hp⟩
  · refine ⟨⊥, id, id, by simp [Geometry.SimplicialComplex.faces_bot], SA.self, SA.self,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [Geometry.SimplicialComplex.space_bot, Geometry.SimplicialComplex.faces_bot]
  · have hS : S = univ := eq_univ_of_forall fun x => by rwa [Subsingleton.elim x p]
    have hind : AffineIndependent ℝ ((↑) : ({p} : Finset (Fin 0 → ℝ)) → (Fin 0 → ℝ)) :=
      affineIndependent_of_subsingleton ℝ _
    set K := simplexComplex {p} hind
    have hspace : K.space = univ := by
      rw [simplexComplex_space _ _ (singleton_nonempty p)]
      exact eq_univ_of_forall fun x => by
        rw [Subsingleton.elim x p]; exact subset_convexHull ℝ _ (by simp)
    refine ⟨K, id, id, ?_, SA.self, SA.self, continuousOn_id, continuousOn_id, ?_, ?_,
      fun _ _ => rfl, fun _ _ => rfl, ?_⟩
    · refine (Finset.powerset {p}).finite_toSet.subset fun t ht => ?_
      exact Finset.mem_coe.2 (Finset.mem_powerset.2 ht.2)
    · intro x _; rw [hS]; trivial
    · intro x _; rw [hspace]; trivial
    · intro T _ s _
      rcases T.eq_empty_or_nonempty with rfl | ⟨q, hq⟩
      · exact Or.inr (disjoint_empty _)
      · left; intro y _; rwa [Subsingleton.elim y q]

end SemialgMoments.Families.OMin
