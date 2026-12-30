module

public import SemialgMoments.Families.Thin
public import Mathlib.Topology.Baire.LocallyCompactRegular
public import Mathlib.Topology.Baire.Lemmas

/-!
# Generic continuity of semialgebraic functions

* `continuousAt_of_notMem_frontiers`: `f` is continuous at every point outside all the frontiers
  `∂{f > c}`, `c ∈ ℚ`.
* **`generic_continuity`**: a semialgebraic `f : ℝⁿ → ℝ` is continuous off the zero set of a
  nonzero polynomial.
  * By the previous point and the Baire category theorem, the continuity points are dense, since
    each frontier is closed with empty interior.
  * The set of discontinuities is semialgebraic with empty interior, hence it lies in its frontier.
-/

@[expose] public section
noncomputable section

open Set Topology

namespace SemialgMoments.Families.OMin

open OAI.NumberTheory.Transcendence.Geo

local notation "U" => (Set.univ : Set ℝ)

theorem continuousAt_of_notMem_frontiers {X : Type*} [TopologicalSpace X] {f : X → ℝ} {x : X}
    (h : ∀ c : ℚ, x ∉ frontier {y | (c : ℝ) < f y}) : ContinuousAt f x := by
  rw [ContinuousAt, (nhds_basis_Ioo_pos (f x)).tendsto_right_iff]
  intro ε hε
  obtain ⟨c₁, hc₁, hc₁'⟩ := exists_rat_btwn (show f x - ε < f x by linarith)
  obtain ⟨c₂, hc₂, hc₂'⟩ := exists_rat_btwn (show f x < f x + ε by linarith)
  -- `x` is in the interior of `{f > c₁}`
  have h1 : x ∈ interior {y | (c₁ : ℝ) < f y} := by
    have := h c₁
    rw [frontier, Set.mem_sdiff, not_and_or, not_not] at this
    rcases this with h' | h'
    · exact absurd (subset_closure (show x ∈ {y | (c₁ : ℝ) < f y} from hc₁')) h'
    · exact h'
  -- `x` is outside the closure of `{f > c₂}`
  have h2 : x ∉ closure {y | (c₂ : ℝ) < f y} := by
    have := h c₂
    rw [frontier, Set.mem_sdiff, not_and_or, not_not] at this
    rcases this with h' | h'
    · exact h'
    · exact absurd (interior_subset h' : x ∈ {y | (c₂ : ℝ) < f y}) (not_lt.2 hc₂.le)
  filter_upwards [mem_interior_iff_mem_nhds.1 h1,
    (isClosed_closure.isOpen_compl.mem_nhds h2 : (closure {y | (c₂ : ℝ) < f y})ᶜ ∈ 𝓝 x)]
    with y hy1 hy2
  have hy2' : f y ≤ c₂ := by
    by_contra hlt; push Not at hlt
    exact hy2 (subset_closure hlt)
  constructor <;> linarith [show (c₁ : ℝ) < f y from hy1]

/-- Continuity at a point of `ℝⁿ`, as a first-order formula. -/
def CAn {n : ℕ} (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ y : Fin n → ℝ, (∀ i, |y i - x i| < δ) → |f y - f x| < ε

theorem continuousAt_iff_CAn {n : ℕ} {f : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ} :
    ContinuousAt f x ↔ CAn f x := by
  rw [Metric.continuousAt_iff]
  simp only [CAn, Real.dist_eq]
  constructor
  · intro h ε hε
    obtain ⟨δ, hδ, h'⟩ := h ε hε
    refine ⟨δ, hδ, fun y hy => h' ?_⟩
    rw [dist_pi_lt_iff hδ]
    intro i; rw [Real.dist_eq]; exact hy i
  · intro h ε hε
    obtain ⟨δ, hδ, h'⟩ := h ε hε
    refine ⟨δ, hδ, fun {y} hy => h' y fun i => ?_⟩
    have := (dist_le_pi_dist y x i).trans_lt hy
    rwa [Real.dist_eq] at this

/-- **Generic continuity**: a semialgebraic function on `ℝⁿ` is continuous off the zero set of a
nonzero polynomial. -/
theorem generic_continuity {n : ℕ} {f : (Fin n → ℝ) → ℝ} (hf : SA U f) :
    ∃ g : MvPolynomial (Fin n) ℝ, g ≠ 0 ∧
      ∀ x, MvPolynomial.eval x g ≠ 0 → ContinuousAt f x := by
  -- the discontinuity set is semialgebraic
  set D : Set (Fin n → ℝ) := {x | ¬ ContinuousAt f x}
  have hD : SA U fun x => x ∈ D := by
    simp only [D, mem_ofPred_eq, continuousAt_iff_CAn, CAn]; sadef
  -- its complement is dense
  have hdense : Dense Dᶜ := by
    have hopen : ∀ c : ℚ, IsOpen (frontier {y : Fin n → ℝ | (c : ℝ) < f y})ᶜ :=
      fun c => isClosed_frontier.isOpen_compl
    have hd : ∀ c : ℚ, Dense (frontier {y : Fin n → ℝ | (c : ℝ) < f y})ᶜ := fun c => by
      rw [dense_iff_closure_eq, closure_compl, interior_frontier_eq_empty (by sadef), compl_empty]
    refine (dense_iInter_of_isOpen hopen hd).mono fun x hx => ?_
    exact not_not.2 (continuousAt_of_notMem_frontiers fun c => (mem_iInter.1 hx) c)
  have hint : interior D = ∅ := by
    rw [← subset_empty_iff]
    intro x hx
    obtain ⟨y, hyU, hyD⟩ := hdense.inter_open_nonempty _ isOpen_interior ⟨x, hx⟩
    exact hyD (interior_subset hyU)
  obtain ⟨g, hg, hsub⟩ := frontier_subset_zeroSet hD
  refine ⟨g, hg, fun x hx => by_contra fun hc => hx (hsub ?_)⟩
  refine ⟨subset_closure (show x ∈ D from hc), ?_⟩
  rw [hint]; exact notMem_empty x

end SemialgMoments.Families.OMin
