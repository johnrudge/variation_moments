module

public import SemialgMoments.Families.Cell2
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Topology.Algebra.MvPolynomial

/-!
# Frontiers of semialgebraic sets are thin

* `eq_zero_of_vanish_open`: a real polynomial vanishing on a nonempty open set is zero.
* **`frontier_subset_zeroSet`**: the frontier of a semialgebraic subset of `ℝⁿ` lies in the zero
  set of a nonzero polynomial. The proof is by quantifier elimination, since
  `frontier {p > 0} ⊆ {p = 0}`.
* `interior_frontier_eq_empty`: hence the frontier of a semialgebraic set has empty interior.
-/

@[expose] public section
noncomputable section

open Set Topology

namespace SemialgMoments.Families.OMin

open OAI.NumberTheory.Transcendence.Geo

local notation "U" => (Set.univ : Set ℝ)

/-- A real polynomial vanishing on a nonempty open set is zero. -/
theorem eq_zero_of_vanish_open {n : ℕ} {p : MvPolynomial (Fin n) ℝ} {V : Set (Fin n → ℝ)}
    (hV : IsOpen V) (hne : V.Nonempty) (h : ∀ x ∈ V, MvPolynomial.eval x p = 0) : p = 0 := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hV x hx
  refine MvPolynomial.funext_set (fun i => Ioo (x i - ε / 2) (x i + ε / 2))
    (fun i => Ioo_infinite (by linarith)) fun y hy => ?_
  rw [map_zero]
  refine h y (hball ?_)
  rw [Metric.mem_ball]
  refine lt_of_le_of_lt ((dist_pi_le_iff (by linarith)).2 fun i => ?_) (half_lt_self hε)
  have := hy i (mem_univ i)
  rw [Real.dist_eq, abs_le]
  constructor <;> linarith [this.1, this.2]

theorem interior_zeroSet {n : ℕ} {p : MvPolynomial (Fin n) ℝ} (hp : p ≠ 0) :
    interior {x | MvPolynomial.eval x p = 0} = ∅ := by
  by_contra hne
  exact hp (eq_zero_of_vanish_open isOpen_interior (nonempty_iff_ne_empty.2 hne)
    fun x hx => (interior_subset hx : x ∈ {x | MvPolynomial.eval x p = 0}))

theorem QF.frontier_subset_zeroSet {R : Type*} [CommRing R] {e : R →+* ℝ} {n : ℕ}
    {p : (Fin n → ℝ) → Prop} (hp : SA.QF e p) :
    ∃ g : MvPolynomial (Fin n) ℝ, g ≠ 0 ∧ frontier {x | p x} ⊆ {x | MvPolynomial.eval x g = 0} := by
  induction hp with
  | pos f =>
    set g := MvPolynomial.map e f
    have hev : ∀ x, MvPolynomial.eval₂ e x f = MvPolynomial.eval x g := fun x =>
      (MvPolynomial.eval_map e x f).symm
    simp_rw [hev]
    by_cases hg : g = 0
    · exact ⟨1, one_ne_zero, by simp [hg]⟩
    · refine ⟨g, hg, (frontier_lt_subset_eq continuous_const
        (MvPolynomial.continuous_eval g)).trans fun x hx => hx.symm⟩
  | and _ _ ih ij =>
    obtain ⟨g₁, h₁, s₁⟩ := ih
    obtain ⟨g₂, h₂, s₂⟩ := ij
    refine ⟨g₁ * g₂, mul_ne_zero h₁ h₂, (frontier_inter_subset _ _).trans fun x hx => ?_⟩
    simp only [mem_ofPred_eq, map_mul, mul_eq_zero]
    rcases hx with hx | hx
    · exact Or.inl (s₁ hx.1)
    · exact Or.inr (s₂ hx.2)
  | not _ ih =>
    obtain ⟨g, hg, s⟩ := ih
    rename_i q _
    refine ⟨g, hg, ?_⟩
    have : {x : Fin n → ℝ | ¬ q x} = {x | q x}ᶜ := rfl
    rw [this, frontier_compl]; exact s

/-- **The frontier of a semialgebraic subset of `ℝⁿ` lies in the zero set of a nonzero
polynomial.** -/
theorem frontier_subset_zeroSet {n : ℕ} {S : Set (Fin n → ℝ)} (hS : SA U fun x => x ∈ S) :
    ∃ g : MvPolynomial (Fin n) ℝ, g ≠ 0 ∧ frontier S ⊆ {x | MvPolynomial.eval x g = 0} := by
  have hqe : SA.QE := SA.QE.assembled
  exact QF.frontier_subset_zeroSet hS.qf

theorem interior_frontier_eq_empty {n : ℕ} {S : Set (Fin n → ℝ)} (hS : SA U fun x => x ∈ S) :
    interior (frontier S) = ∅ := by
  obtain ⟨g, hg, hsub⟩ := frontier_subset_zeroSet hS
  exact subset_eq_empty (interior_mono hsub) (interior_zeroSet hg)

end SemialgMoments.Families.OMin
