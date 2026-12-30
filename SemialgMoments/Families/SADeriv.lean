module

public import SemialgMoments.Families.HardtNC

/-!
# Derivatives of semialgebraic functions are semialgebraic, over any coefficient set

Milestone 1 towards `RayFibHyp` (pull-back densities of semialgebraic chains).
For `f : ℝ^q → ℝ` semialgebraic over `k`:

* `sa_diffAt_k`: the set where `f` is differentiable is semialgebraic over `k`;
* `sa_fderiv_k`: `(x, v) ↦ fderiv ℝ f x v` is semialgebraic over `k` (it is `0` where `f` is not
  differentiable);
* `sa_partial_k`: the partial derivatives `x ↦ ∂_j f(x)`.
-/

@[expose] public section
noncomputable section

open Set

namespace SemialgMoments.Families.OMin

open OAI.NumberTheory.Transcendence.Geo OAI.NumberTheory.Transcendence.Geo.SA

variable {k : Set ℝ} {q : ℕ}

theorem sa_diffAt_k {f : (Fin q → ℝ) → ℝ} (hf : SA k f) :
    SA k fun x => DifferentiableAt ℝ f x := by
  have : (fun x => DifferentiableAt ℝ f x) = fun x => ∃ l : Fin q → ℝ, DForm f x l :=
    funext fun x => propext (diffAt_iff f x)
  rw [this]; unfold DForm; sadef

theorem fderiv_apply_eq_of_DForm {f : (Fin q → ℝ) → ℝ} {x l : Fin q → ℝ} (hl : DForm f x l)
    (v : Fin q → ℝ) : fderiv ℝ f x v = ∑ i, l i * v i := by
  rw [(hasFDerivAt_of_DForm hl).fderiv, Lof_apply]

/-- **The derivative of a semialgebraic function is semialgebraic.** -/
theorem sa_fderiv_k {f : (Fin q → ℝ) → ℝ} (hf : SA k f) :
    SA k fun p : (Fin q → ℝ) × (Fin q → ℝ) => fderiv ℝ f p.1 p.2 := by
  refine SA.of_iff (fun p y => (∃ l : Fin q → ℝ, DForm f p.1 l ∧ y = ∑ i, l i * p.2 i) ∨
      ((¬ ∃ l : Fin q → ℝ, DForm f p.1 l) ∧ y = 0)) (by unfold DForm; sadef) fun p y => ?_
  constructor
  · rintro rfl
    by_cases h : ∃ l, DForm f p.1 l
    · obtain ⟨l, hl⟩ := h
      exact Or.inl ⟨l, hl, fderiv_apply_eq_of_DForm hl p.2⟩
    · refine Or.inr ⟨h, ?_⟩
      rw [fderiv_zero_of_not_differentiableAt (fun hd => h ((diffAt_iff f p.1).1 hd))]; rfl
  · rintro (⟨l, hl, rfl⟩ | ⟨h, rfl⟩)
    · exact fderiv_apply_eq_of_DForm hl p.2
    · rw [fderiv_zero_of_not_differentiableAt (fun hd => h ((diffAt_iff f p.1).1 hd))]; rfl

theorem sa_partial_k {f : (Fin q → ℝ) → ℝ} (hf : SA k f) (j : Fin q) :
    SA k fun x => fderiv ℝ f x (Pi.single j 1) := by
  have h := sa_fderiv_k hf
  have hs : SA k fun x : Fin q → ℝ => (x, (Pi.single j 1 : Fin q → ℝ)) := by
    have : (fun x : Fin q → ℝ => (x, (Pi.single j 1 : Fin q → ℝ))) =
        fun x => (x, fun i => if i = j then 1 else 0) := by
      funext x; congr 1; funext i; simp [Pi.single_apply]
    rw [this]; sadef
  exact h.comp hs

/-- The partial derivatives of the components of a semialgebraic map. -/
theorem sa_partial_comp_k {M : ℕ} {Φ : (Fin q → ℝ) → (Fin M → ℝ)} (hΦ : SA k Φ) (i : Fin M)
    (j : Fin q) : SA k fun x => fderiv ℝ (fun x' => Φ x' i) x (Pi.single j 1) :=
  sa_partial_k (by sadef) j

end SemialgMoments.Families.OMin
