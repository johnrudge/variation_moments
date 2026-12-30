module

public import SemialgMoments.Families.LevelZ

/-!
# The controlling polynomial of the inductive step

Hardt over `(0, ε)`, stage H12.

* **`level_poly`**: take finitely many semialgebraic `A j ⊆ ℝᵏ⁺²`. There are a polynomial `H` and
  `q₀ ≠ 0` with `H (0, v) = q₀ v`. `H` vanishes on every `frontier (A j)` off the level `0`, and
  `q₀` vanishes on the frontier of every slice `{v | (0, v) ∈ A j}`.
-/

@[expose] public section
noncomputable section

open Set Topology

namespace SemialgMoments.Families.OMin

open OAI.NumberTheory.Transcendence.Geo

local notation "U" => (Set.univ : Set ℝ)

theorem sa_cons0 {k : ℕ} :
    SA U fun v : Fin (k + 1) → ℝ => (Fin.cons 0 v : Fin (k + 2) → ℝ) := by
  sadef

/-- **The controlling polynomial.** -/
theorem level_poly {k : ℕ} {ι : Type*} [Fintype ι] (A : ι → Set (Fin (k + 2) → ℝ))
    (hA : ∀ j, SA U fun x => x ∈ A j) :
    ∃ H : MvPolynomial (Fin (k + 2)) ℝ, ∃ q₀ : MvPolynomial (Fin (k + 1)) ℝ, q₀ ≠ 0 ∧
      (∀ v, MvPolynomial.eval (Fin.cons 0 v : Fin (k + 2) → ℝ) H = MvPolynomial.eval v q₀) ∧
      (∀ j, ∀ w ∈ frontier (A j), w 0 ≠ 0 → MvPolynomial.eval w H = 0) ∧
      (∀ j, ∀ v ∈ frontier {v : Fin (k + 1) → ℝ | (Fin.cons 0 v : Fin (k + 2) → ℝ) ∈ A j},
        MvPolynomial.eval v q₀ = 0) := by
  classical
  choose g hg0 hgf using fun j => frontier_subset_zeroSet (hA j)
  have hsl : ∀ j, SA U fun v : Fin (k + 1) → ℝ =>
      v ∈ {v : Fin (k + 1) → ℝ | (Fin.cons 0 v : Fin (k + 2) → ℝ) ∈ A j} := fun j =>
    (hA j).comp sa_cons0
  choose h hh0 hhf using fun j => frontier_subset_zeroSet (hsl j)
  set G := ∏ j, g j
  have hG : G ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => hg0 j
  obtain ⟨H₁, hH₁, q₁, hq₁, hH₁0⟩ := drop_level_power hG
  set Q := ∏ j, h j
  have hQ : Q ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => hh0 j
  refine ⟨H₁ * MvPolynomial.rename Fin.succ Q, q₁ * Q, mul_ne_zero hq₁ hQ, fun v => ?_,
    fun j w hw hw0 => ?_, fun j v hv => ?_⟩
  · rw [map_mul, map_mul, hH₁0, MvPolynomial.eval_rename]
    rfl
  · rw [map_mul, hH₁ w hw0 ?_, zero_mul]
    rw [MvPolynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ j) (hgf j hw)
  · rw [map_mul, MvPolynomial.eval_prod]
    exact mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ j) (hhf j hv))

/-- Frontier points of a vertical fibre in the new coordinates are zeros of `H`. -/
theorem zero_of_frontier_fibre {k : ℕ} {H : MvPolynomial (Fin (k + 2)) ℝ}
    {q₀ : MvPolynomial (Fin (k + 1)) ℝ}
    (hH0 : ∀ v, MvPolynomial.eval (Fin.cons 0 v : Fin (k + 2) → ℝ) H = MvPolynomial.eval v q₀)
    (b : ℕ) {A : Set (Fin (k + 2) → ℝ)}
    (hAf : ∀ w ∈ frontier A, w 0 ≠ 0 → MvPolynomial.eval w H = 0)
    (hAq : ∀ v ∈ frontier {v : Fin (k + 1) → ℝ | (Fin.cons 0 v : Fin (k + 2) → ℝ) ∈ A},
      MvPolynomial.eval v q₀ = 0)
    {x : Fin (k + 1) → ℝ} {t : ℝ} (ht : t ∈ frontier {t | Om b x t ∈ A}) :
    MvPolynomial.eval (Om b x t) H = 0 := by
  by_cases hx : x 0 = 0
  · set c : Fin (k + 1) → ℝ := Fin.cons 0 (Fin.tail x)
    have hfe : {t | Om b x t ∈ A} =
        (cp b c) ⁻¹' {v : Fin (k + 1) → ℝ | (Fin.cons 0 v : Fin (k + 2) → ℝ) ∈ A} := by
      ext s; simp only [Set.mem_ofPred_eq, mem_preimage, Om_level_zero b hx]; exact Iff.rfl
    rw [hfe] at ht
    have := (continuous_cp b c).frontier_preimage_subset _ ht
    rw [Om_level_zero b hx, hH0]
    exact hAq _ this
  · have hc : Continuous fun s => Om b x s := (continuous_Om b).comp (Continuous.prodMk_right x)
    have := hc.frontier_preimage_subset A ht
    exact hAf _ this (by simpa [Om] using hx)

/-- The fibre of `Tl`. -/
theorem Tl_fibre {n : ℕ} (b : ℕ) (ε : ℝ) (S T : Set (Fin (n + 2) → ℝ)) {x : Fin (n + 1) → ℝ}
    (hx : 0 ≤ x 0 ∧ x 0 ≤ ε) :
    {t | (x, t) ∈ Tl b ε S T} = {t | Om b x t ∈ T} ∩ {t | Om b x t ∈ S} := by
  ext t; simp [Tl, Sl, OmH_apply, hx]

theorem Tl_fibre_empty {n : ℕ} (b : ℕ) (ε : ℝ) (S T : Set (Fin (n + 2) → ℝ))
    {x : Fin (n + 1) → ℝ} (hx : ¬ (0 ≤ x 0 ∧ x 0 ≤ ε)) : {t | (x, t) ∈ Tl b ε S T} = ∅ := by
  ext t; simp only [Tl, Sl, mem_inter_iff, mem_preimage, Set.mem_ofPred_eq, mem_empty_iff_false,
    iff_false, not_and]; exact fun _ _ h1 h2 => hx ⟨h1, h2⟩

/-- **The root set lies in the zero set of `H ∘ Om`.** -/
theorem Zs_subset_zero {k : ℕ} {ι : Type*} {H : MvPolynomial (Fin (k + 2)) ℝ}
    {q₀ : MvPolynomial (Fin (k + 1)) ℝ}
    (hH0 : ∀ v, MvPolynomial.eval (Fin.cons 0 v : Fin (k + 2) → ℝ) H = MvPolynomial.eval v q₀)
    (b : ℕ) (ε : ℝ) {S : Set (Fin (k + 2) → ℝ)} {T : ι → Set (Fin (k + 2) → ℝ)}
    (hSf : ∀ w ∈ frontier S, w 0 ≠ 0 → MvPolynomial.eval w H = 0)
    (hSq : ∀ v ∈ frontier {v : Fin (k + 1) → ℝ | (Fin.cons 0 v : Fin (k + 2) → ℝ) ∈ S},
      MvPolynomial.eval v q₀ = 0)
    (hTf : ∀ i, ∀ w ∈ frontier (T i), w 0 ≠ 0 → MvPolynomial.eval w H = 0)
    (hTq : ∀ i, ∀ v ∈ frontier {v : Fin (k + 1) → ℝ | (Fin.cons 0 v : Fin (k + 2) → ℝ) ∈ T i},
      MvPolynomial.eval v q₀ = 0) :
    Zs b ε S T ⊆ {z | MvPolynomial.eval (Om b z.1 z.2) H = 0} := by
  have hcl : IsClosed {z : (Fin (k + 1) → ℝ) × ℝ | MvPolynomial.eval (Om b z.1 z.2) H = 0} :=
    isClosed_eq ((MvPolynomial.continuous_eval H).comp (continuous_Om b)) continuous_const
  refine closure_minimal (union_subset ?_ (iUnion_subset fun i => ?_)) hcl
  · rintro ⟨x, t⟩ hw
    simp only [fibFr, Set.mem_ofPred_eq] at hw
    by_cases hx : 0 ≤ x 0 ∧ x 0 ≤ ε
    · rw [Sl_fibre b ε S hx] at hw
      exact zero_of_frontier_fibre hH0 b hSf hSq hw
    · rw [Sl_fibre_empty b ε S hx, frontier_empty] at hw; exact hw.elim
  · rintro ⟨x, t⟩ hw
    simp only [fibFr, Set.mem_ofPred_eq] at hw
    by_cases hx : 0 ≤ x 0 ∧ x 0 ≤ ε
    · rw [Tl_fibre b ε S (T i) hx] at hw
      rcases frontier_inter_subset _ _ hw with h | h
      · exact zero_of_frontier_fibre hH0 b (hTf i) (hTq i) h.1
      · exact zero_of_frontier_fibre hH0 b hSf hSq h.2
    · rw [Tl_fibre_empty b ε S (T i) hx, frontier_empty] at hw; exact hw.elim

end SemialgMoments.Families.OMin
