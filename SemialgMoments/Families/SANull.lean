module

public import SemialgMoments.Families.GenDiff
public import SemialgMoments.New.ZeroSetNull

/-!
# Semialgebraic sets with empty interior are null

* **`volume_of_interior_empty`**: a semialgebraic subset of `ℝⁿ` with empty interior is
  Lebesgue-null.
* **`ae_differentiableAt`**: a semialgebraic function on `ℝ^q` is differentiable almost
  everywhere.
-/

@[expose] public section
noncomputable section

open Set Topology MeasureTheory

namespace SemialgMoments.Families.OMin

open OAI.NumberTheory.Transcendence.Geo

local notation "U" => (Set.univ : Set ℝ)

theorem volume_of_interior_empty {n : ℕ} {S : Set (Fin n → ℝ)} (hS : SA U fun x => x ∈ S)
    (hi : interior S = ∅) : volume S = 0 := by
  obtain ⟨g, hg, hsub⟩ := frontier_subset_zeroSet hS
  have hSf : S ⊆ frontier S := fun x hx => ⟨subset_closure hx, by rw [hi]; exact id⟩
  exact measure_mono_null (hSf.trans hsub) (SemialgMoments.volume_zeroSet hg)

/-- **A semialgebraic function is differentiable almost everywhere.** -/
theorem ae_differentiableAt {q : ℕ} {f : (Fin q → ℝ) → ℝ} (hf : SA U f) :
    ∀ᵐ x ∂(volume : Measure (Fin q → ℝ)), DifferentiableAt ℝ f x := by
  rw [ae_iff]
  exact volume_of_interior_empty (sa_nondiff hf) (interior_nondiff q hf)

end SemialgMoments.Families.OMin
