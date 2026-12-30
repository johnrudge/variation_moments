module

public import SemialgMoments.Families.VertCells
public import OAI.NumberTheory.Transcendence.Geo.SA.Triangulate

/-!
# Triangulation from the OpenAI library

The OAI library (`OAI.NumberTheory.Transcendence.Geo.SA.Triangulate`) proves semialgebraic
triangulation, `Cut.triangulation`. Every semialgebraic space embeds semialgebraically onto a
region of the order complex of a finite poset. Each set of a given finite family of semialgebraic
subsets maps onto a region, i.e. a union of open simplices.

* **`triangulate_set`**: the corollary for a semialgebraic subset of `ℝⁿ` and finitely many
  semialgebraic subsets. This is the form used in Lemma transport of `variation.tex`
  (BCR 9.2.1).
-/

@[expose] public section
noncomputable section

open Set Topology

namespace SemialgMoments.Families.OMin

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Geo

/-- **Triangulation of a semialgebraic subset of `ℝⁿ`** compatibly with finitely many
semialgebraic subsets (from `Cut.triangulation`). -/
theorem triangulate_set {k : Set ℝ} {n : ℕ} (S : Set (Fin n → ℝ)) (hS : SA k fun x => x ∈ S)
    {B : Type} [Finite B] (T : B → Set (Fin n → ℝ)) (hT : ∀ b, SA k fun x => x ∈ T b) :
    ∃ (V : Type) (_ : Fintype V) (_ : PartialOrder V) (f : S → barycentricSimplex V)
      (K : Set V), IsEmbedding f ∧ SA k f ∧ (∃ A, range f = Cut.region K A) ∧
        ∀ b, ∃ A, f '' {x : S | (x : Fin n → ℝ) ∈ T b} = Cut.region K A := by
  haveI : SA.QE := SA.QE.assembled
  letI := SAObject.subtype hS
  haveI : SASpace k S := SASpace.subtype hS
  exact Cut.triangulation (fun b => {x : S | (x : Fin n → ℝ) ∈ T b})
    (fun b => (hT b).comp SA.self.val)

end SemialgMoments.Families.OMin
