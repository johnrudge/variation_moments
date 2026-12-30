module

public import SemialgMoments.New.MassHypAll

/-!
# Finitely many parameters

A formula uses finitely many parameters, so a function semialgebraic over `ℝ` is semialgebraic
over a finite set of reals.

* `SAFinite.exists_finite_complex`: `SA univ f → ∃ k finite, SA k f` for `f : X → ℂ`.
* `SAFinite.massBound_of_paramRepK`: **Lemma growth (3) for real parameters.** Every
  presentation `ParamRepK k q K P`, for any `k`, satisfies the mass bound.
-/

open Set MeasureTheory
open OAI.NumberTheory.Transcendence Geo

@[expose] public section
noncomputable section

namespace SemialgMoments.SAFinite

universe u

open SemialgMoments.ArithVar

theorem raw_exists_finite {X : Type u} [SACoord X] {p : X → Prop} {k : Set ℝ}
    (hp : SA.Raw k p) : ∃ s : Set ℝ, s.Finite ∧ s ⊆ k ∧ SA.Raw s p := by
  induction hp with
  | atom hr ha hb hc =>
    cases hr with
    | eq => exact ⟨∅, finite_empty, empty_subset _, .atom .eq ha hb hc⟩
    | lt => exact ⟨∅, finite_empty, empty_subset _, .atom .lt ha hb hc⟩
    | add => exact ⟨∅, finite_empty, empty_subset _, .atom .add ha hb hc⟩
    | mul => exact ⟨∅, finite_empty, empty_subset _, .atom .mul ha hb hc⟩
    | zero => exact ⟨∅, finite_empty, empty_subset _, .atom .zero ha hb hc⟩
    | one => exact ⟨∅, finite_empty, empty_subset _, .atom .one ha hb hc⟩
    | param t ht =>
      exact ⟨{t}, finite_singleton t, singleton_subset_iff.2 ht, .atom (k := ({t} : Set ℝ)) (.param t (mem_singleton t)) ha hb hc⟩
  | and _ _ ih1 ih2 =>
    obtain ⟨s, hs, hsk, h⟩ := ih1
    obtain ⟨s', hs', hsk', h'⟩ := ih2
    exact ⟨s ∪ s', hs.union hs', union_subset hsk hsk',
      (h.change_coeff fun x hx => SA.of_mem (Or.inl hx)).and
        (h'.change_coeff fun x hx => SA.of_mem (Or.inr hx))⟩
  | not _ ih =>
    obtain ⟨s, hs, hsk, h⟩ := ih
    exact ⟨s, hs, hsk, h.not⟩
  | ex _ ih =>
    obtain ⟨s, hs, hsk, h⟩ := ih
    exact ⟨s, hs, hsk, h.ex⟩

theorem exists_finite_prop {X : Type u} [SACoord X] {p : X → Prop} {k : Set ℝ} (hp : SA k p) :
    ∃ s : Set ℝ, s.Finite ∧ s ⊆ k ∧ SA s p := by
  obtain ⟨s, hs, hsk, h⟩ := raw_exists_finite (SA.prop_iff.1 hp)
  exact ⟨s, hs, hsk, SA.prop_iff.2 h⟩

theorem exists_finite_complex {X : Type} [SACoord X] {f : X → ℂ} {k : Set ℝ} (hf : SA k f) :
    ∃ s : Set ℝ, s.Finite ∧ s ⊆ k ∧ SA s f := by
  obtain ⟨s, hs, hsk, h⟩ := exists_finite_prop (SA.graph_iff.1 hf)
  exact ⟨s, hs, hsk, SA.graph_iff.2 h⟩

/-- **Lemma growth (3) for real parameters.** -/
theorem massBound_of_paramRepK {k : Set ℝ} {q : ℕ} {K : (Fin (q + 1) → ℝ) → ℂ} {P : ℝ → ℂ}
    (hR : ParamRepK k q K P) : MassBound K := by
  obtain ⟨s, hs, -, h⟩ := exists_finite_complex hR.sa
  exact MassHypAll.massBound_of_paramRepK hs.countable ⟨h, hR.ev⟩

end SemialgMoments.SAFinite

end
