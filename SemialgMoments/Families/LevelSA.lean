module

public import SemialgMoments.Families.LevelBase

/-!
# Semialgebraicity of the root set

Hardt over `(0, ε)`, stage H14: `sa_Om`, `sa_closure`, `sa_fibFr`, `sa_Zs`.
-/

@[expose] public section
noncomputable section

open Set Topology

namespace SemialgMoments.Families.OMin

open OAI.NumberTheory.Transcendence.Geo

local notation "U" => (Set.univ : Set ℝ)

theorem sa_Om {n : ℕ} (b : ℕ) :
    SA U fun z : (Fin (n + 1) → ℝ) × ℝ => Om b z.1 z.2 := by
  unfold Om cp Fin.tail
  sadef

theorem mem_closure_box {k : ℕ} {X : Set ((Fin k → ℝ) × ℝ)} {p : (Fin k → ℝ) × ℝ} :
    p ∈ closure X ↔ ∀ δ : ℝ, 0 < δ → ∃ q, q ∈ X ∧ (∀ i, |p.1 i - q.1 i| < δ) ∧
      |p.2 - q.2| < δ := by
  rw [Metric.mem_closure_iff]
  refine forall₂_congr fun δ hδ => exists_congr fun q => and_congr_right fun _ => ?_
  rw [Prod.dist_eq, max_lt_iff, dist_pi_lt_iff hδ, Real.dist_eq]
  simp only [Real.dist_eq]

theorem sa_closure {k : ℕ} {X : Set ((Fin k → ℝ) × ℝ)} (hX : SA U fun p => p ∈ X) :
    SA U fun p => p ∈ closure X := by
  have h : (fun p => p ∈ closure X) = fun p : (Fin k → ℝ) × ℝ => ∀ δ : ℝ, 0 < δ →
      ∃ q, q ∈ X ∧ (∀ i, |p.1 i - q.1 i| < δ) ∧ |p.2 - q.2| < δ := by
    funext p; exact propext mem_closure_box
  rw [h]; sadef

theorem sa_fibFr {k : ℕ} {P : Set ((Fin k → ℝ) × ℝ)} (hP : SA U fun p => p ∈ P) :
    SA U fun w => w ∈ fibFr P := by
  have h : (fun w => w ∈ fibFr P) = fun w : (Fin k → ℝ) × ℝ => ∀ δ : ℝ, δ > 0 →
      (∃ y, (w.1, y) ∈ P ∧ |y - w.2| < δ) ∧ (∃ y, ¬ (w.1, y) ∈ P ∧ |y - w.2| < δ) := by
    funext w
    exact propext (FrF_iff (P := fun x y => (x, y) ∈ P) (x := w.1) (z := w.2)).symm
  rw [h]; sadef

theorem sa_Sl {n : ℕ} (b : ℕ) (ε : ℝ) {S : Set (Fin (n + 2) → ℝ)} (hS : SA U fun x => x ∈ S) :
    SA U fun z => z ∈ Sl b ε S := by
  have h := sa_Om (n := n) b
  have h' : (fun z => z ∈ Sl b ε S) = fun z : (Fin (n + 1) → ℝ) × ℝ =>
      Om b z.1 z.2 ∈ S ∧ 0 ≤ z.1 0 ∧ z.1 0 ≤ ε := rfl
  rw [h']; sadef

theorem sa_Tl {n : ℕ} (b : ℕ) (ε : ℝ) {S T : Set (Fin (n + 2) → ℝ)} (hS : SA U fun x => x ∈ S)
    (hT : SA U fun x => x ∈ T) : SA U fun z => z ∈ Tl b ε S T := by
  have h := sa_Om (n := n) b
  have h2 := sa_Sl b ε hS
  have h' : (fun z => z ∈ Tl b ε S T) = fun z : (Fin (n + 1) → ℝ) × ℝ =>
      Om b z.1 z.2 ∈ T ∧ z ∈ Sl b ε S := rfl
  rw [h']; sadef

theorem sa_Zs {n : ℕ} {ι : Type*} [Finite ι] (b : ℕ) (ε : ℝ) {S : Set (Fin (n + 2) → ℝ)}
    {T : ι → Set (Fin (n + 2) → ℝ)} (hS : SA U fun x => x ∈ S) (hT : ∀ i, SA U fun x => x ∈ T i) :
    SA U fun z => z ∈ Zs b ε S T := by
  refine sa_closure ?_
  have h1 := sa_fibFr (sa_Sl b ε hS)
  have h2 : ∀ i, SA U fun z => z ∈ fibFr (Tl b ε S (T i)) := fun i => sa_fibFr (sa_Tl b ε hS (hT i))
  have h' : (fun z => z ∈ fibFr (Sl b ε S) ∪ ⋃ i, fibFr (Tl b ε S (T i))) =
      fun z => z ∈ fibFr (Sl b ε S) ∨ ∃ i, z ∈ fibFr (Tl b ε S (T i)) := by
    funext z; simp
  rw [h']
  exact SA.or h1 (SA.exists_finite h2)

end SemialgMoments.Families.OMin
