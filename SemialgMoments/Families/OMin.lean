module

public import OAI.NumberTheory.Transcendence.Proofs.GeometricPeriodFields
public import OAI.NumberTheory.Transcendence.Geo.SA.Quantifier
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Topology.Algebra.Polynomial

/-!
# O-minimality of the real field (from quantifier elimination)

The basic finiteness fact of semialgebraic geometry in one variable, from the OAI library's
quantifier elimination (`Geo.SA.QE.assembled`):

* `QF.frontier_finite`: a Boolean combination of polynomial sign conditions in one variable has
  finite frontier.
* **`frontier_finite`**: every semialgebraic subset of `ℝ` (with any parameters) has finite
  frontier, so it is a finite union of points and open intervals.
* `finite_or_mem_nhds`, `finite_of_interior_empty`: a semialgebraic subset of `ℝ` with empty
  interior is finite.
-/

@[expose] public section
noncomputable section

open Set Topology

namespace SemialgMoments.Families.OMin

open OAI.NumberTheory.Transcendence.Geo

/-- The univariate polynomial of a polynomial in one variable indexed by `Unit`. -/
def uni {R : Type*} [CommRing R] (e : R →+* ℝ) (f : MvPolynomial Unit R) : Polynomial ℝ :=
  MvPolynomial.eval₂ (Polynomial.C.comp e) (fun _ => Polynomial.X) f

theorem eval_uni {R : Type*} [CommRing R] (e : R →+* ℝ) (f : MvPolynomial Unit R) (t : ℝ) :
    (uni e f).eval t = MvPolynomial.eval₂ e (fun _ => t) f := by
  rw [uni, ← Polynomial.coe_evalRingHom, MvPolynomial.eval₂_comp_left]
  congr 1
  · ext r; simp
  · ext; simp

theorem frontier_pos_finite {R : Type*} [CommRing R] (e : R →+* ℝ) (f : MvPolynomial Unit R) :
    (frontier {t : ℝ | 0 < MvPolynomial.eval₂ e (fun _ => t) f}).Finite := by
  simp_rw [← eval_uni]
  by_cases hg : uni e f = 0
  · simp [hg]
  · refine (Polynomial.finite_setOfPred_isRoot hg).subset ?_
    refine (frontier_lt_subset_eq continuous_const (uni e f).continuous).trans ?_
    intro t ht
    exact ht.symm

/-- **A quantifier-free formula in one variable has finite frontier.** -/
theorem QF.frontier_finite {R : Type*} [CommRing R] {e : R →+* ℝ} {p : (Unit → ℝ) → Prop}
    (hp : SA.QF e p) : (frontier {t : ℝ | p fun _ => t}).Finite := by
  induction hp with
  | pos f => exact frontier_pos_finite e f
  | and _ _ ih ij =>
    refine (ih.union ij).subset ?_
    refine (frontier_inter_subset _ _).trans ?_
    exact union_subset_union inter_subset_left inter_subset_right
  | not _ ih =>
    rename_i q _
    have : {t : ℝ | ¬ q fun _ => t} = {t : ℝ | q fun _ => t}ᶜ := rfl
    rw [this, frontier_compl]; exact ih

/-- **O-minimality**: a semialgebraic subset of `ℝ` has finite frontier. -/
theorem frontier_finite {k : Set ℝ} {s : Set ℝ} (hs : SA k fun x : ℝ => x ∈ s) :
    (frontier s).Finite := by
  have hqe : SA.QE := SA.QE.assembled
  have h1 : SA k fun x : Unit → ℝ => x () ∈ s := hs.comp (SA.self.app ())
  exact QF.frontier_finite h1.qf

/-- A semialgebraic subset of `ℝ` with empty interior is finite. -/
theorem finite_of_interior_empty {k : Set ℝ} {s : Set ℝ} (hs : SA k fun x : ℝ => x ∈ s)
    (hi : interior s = ∅) : s.Finite := by
  refine (frontier_finite hs).subset fun x hx => ?_
  rw [frontier, hi, sdiff_empty]
  exact subset_closure hx

end SemialgMoments.Families.OMin
