module

public import OAIVendor.NumberTheory.Transcendence.Curves.Paths.TWordsBasis
public import OAIVendor.NumberTheory.Transcendence.MixedTate.PathSpan.Matrix
public import OAIVendor.NumberTheory.Transcendence.Curves.Integrals.PathMatrix

/-!
# Compatibility of nets; universal depth-one functions

An `Atlas` specifies nets of word frames for all punctured lines, compatible
with forgetting and scaling, and comparing at ordinary endpoints to actual
path holonomies. This yields a universal family of functions `Atlas.fn`
on the twice-punctured line, governing all high-weight critical edges.
We also prove high-weight vanishing for diagonal edges by passing to
`G_m` and comparing dilation and concatenation.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.PathSpan

open Curves Curves.Series




variable {α β : Type} [Finite α] [DecidableEq α] [Finite β] [DecidableEq β] {L : ℕ}


namespace Atlas











end Atlas

def puncture (z : ℂ) : Unit ↪ ℂ := ⟨fun _ => z, fun _ _ _ => rfl⟩

@[simp] lemma puncture_apply (z : ℂ) (a) : puncture z a = z := rfl

@[simp] lemma pole_singleton {x z : ℂ} : x ∈ poleDomain (puncture z) ↔ x ≠ z := by
  simp [mem_poleDomain]

namespace Atlas


omit [Finite α] [DecidableEq α] in
lemma pole_finite (p : α ↪ ℂ) {x y : poleDomain p} (γ : πpath x y)
    {l : List α} (h : l.length ≤ L) :
    poleHolonomy p (.fin L) γ l = poleHolonomy p .top γ l :=
  by rw [poleHolonomy, poleHolonomy, holonomy_apply, holonomy_apply]; trivial; exact h


omit [DecidableEq α] in
lemma hol_double (p : α ↪ ℂ) {x y : poleDomain p} (γ : πpath x y)
    (L : ℕ) (a : α) (n : ℕ) :
    let v := poleHolonomy p (.fin L) γ
    (v * v : TWords ℂ α L) (List.replicate n a) =
      2 ^ n * v (List.replicate n a) := by
  intro v
  rcases le_or_gt n L with h | h
  case inr =>
    have he : L < (List.replicate n a).length := by simpa
    rw [apply_of_length_gt _ he, apply_of_length_gt _ he, mul_zero]
  have he : (Bound.fin L).Allows (List.replicate n a).length := by simpa
  have sh : IsShuffle (poleHolonomy p .top γ) := holonomy_shuffle _ _
  rw [Series.mul_apply _ _ he, sum_splits, List.length_replicate]
  have t : ∑ i ∈ Finset.range (n + 1), (n.choose i : ℂ) = 2 ^ n := by
    exact_mod_cast Nat.sum_range_choose n
  rw [← t, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi : i ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  dsimp only [v]
  rw [List.take_replicate, List.drop_replicate, min_eq_left hi,
    pole_finite, pole_finite, pole_finite,
    ← sh.shuffle, shuffleSum_replicate, Nat.add_sub_of_le hi, nsmul_eq_mul]
  all_goals rw [List.length_replicate]; omega




end Atlas

def standard : Bool ↪ ℂ :=
  ⟨fun b => if b then 1 else 0, by rintro (_|_) (_|_) <;> simp⟩

@[simp] lemma std_zero : standard false = 0 := rfl
@[simp] lemma std_one : standard true = 1 := rfl

lemma domain_std (z : ℂ) : z ∈ poleDomain standard ↔ z ≠ 0 ∧ z ≠ 1 := by
  simp [mem_poleDomain]

def tailWord (k : ℕ) := true :: List.replicate (k+1) false

@[simp] lemma tail_length (k) : (tailWord k).length = k+2 := by simp [tailWord]

namespace Atlas



end Atlas

end OAI.NumberTheory.Transcendence.MixedTate.PathSpan
