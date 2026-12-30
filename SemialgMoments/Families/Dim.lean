module

public import SemialgMoments.Families.RayCells

/-!
# Thin semialgebraic sets

* `subset_zeroSet_of_interior_empty`: a semialgebraic set with empty interior lies in the zero set
  of a nonzero polynomial.
* `interior_sUnion_eq_empty`: a finite union of semialgebraic sets with empty interior has empty
  interior.
* `IsCell.interior_eq_empty`: a cell of dimension `d < n` in `ℝⁿ` has empty interior.
* `interior_eq_empty_iff_cells`: a semialgebraic set has empty interior iff all cells of an adapted
  decomposition lying in it have dimension `< n`.
-/

@[expose] public section
noncomputable section

open Set Topology

namespace SemialgMoments.Families.OMin

open OAI.NumberTheory.Transcendence.Geo

local notation "U" => (Set.univ : Set ℝ)

theorem subset_frontier_of_interior_empty {X : Type*} [TopologicalSpace X] {S : Set X}
    (h : interior S = ∅) : S ⊆ frontier S := fun x hx =>
  ⟨subset_closure hx, by rw [h]; exact notMem_empty x⟩

theorem subset_zeroSet_of_interior_empty {n : ℕ} {S : Set (Fin n → ℝ)}
    (hS : SA U fun x => x ∈ S) (h : interior S = ∅) :
    ∃ g : MvPolynomial (Fin n) ℝ, g ≠ 0 ∧ S ⊆ {x | MvPolynomial.eval x g = 0} := by
  obtain ⟨g, hg, hsub⟩ := frontier_subset_zeroSet hS
  exact ⟨g, hg, (subset_frontier_of_interior_empty h).trans hsub⟩

/-- A finite union of semialgebraic sets with empty interior has empty interior. -/
theorem interior_sUnion_eq_empty {n : ℕ} {𝒮 : Set (Set (Fin n → ℝ))} (hf : 𝒮.Finite)
    (hsa : ∀ S ∈ 𝒮, SA U fun x => x ∈ S) (hint : ∀ S ∈ 𝒮, interior S = ∅) :
    interior (⋃₀ 𝒮) = ∅ := by
  induction 𝒮, hf using Set.Finite.induction_on with
  | empty => simp
  | @insert S 𝒯 _ _ ih =>
    rw [sUnion_insert]
    obtain ⟨g, hg, hsub⟩ := subset_zeroSet_of_interior_empty (hsa S (mem_insert _ _))
      (hint S (mem_insert _ _))
    have h𝒯 := ih (fun T hT => hsa T (mem_insert_of_mem _ hT))
      (fun T hT => hint T (mem_insert_of_mem _ hT))
    have h𝒯sa : SA U fun x => x ∈ ⋃₀ 𝒯 := by
      obtain ⟨m, Tf, -, hT⟩ := (show 𝒯.Finite from ‹𝒯.Finite›).fin_param
      have hTf : ∀ j, SA U fun x => x ∈ Tf j := fun j =>
        hsa _ (mem_insert_of_mem _ (hT ▸ mem_range_self j))
      have : SA U fun x => ∃ j, x ∈ Tf j := by sadef
      refine this.congr' fun x => ?_
      rw [← hT]; simp
    obtain ⟨g', hg', hsub'⟩ := subset_zeroSet_of_interior_empty h𝒯sa h𝒯
    refine subset_eq_empty (interior_mono fun x hx => ?_) (interior_zeroSet (mul_ne_zero hg hg'))
    simp only [mem_ofPred_eq, map_mul, mul_eq_zero]
    rcases hx with hx | hx
    · exact Or.inl (hsub hx)
    · exact Or.inr (hsub' hx)

/-- **A lower-dimensional cell has empty interior.** -/
theorem IsCell.interior_eq_empty {n d : ℕ} {C : Set (Fin n → ℝ)} (hC : IsCell n d C)
    (hd : d < n) : interior C = ∅ := by
  induction hC with
  | pt => omega
  | @graph n d C h _ _ _ _ =>
    rw [← subset_empty_iff]
    intro x hx
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 isOpen_interior x hx
    set z : Fin (n + 1) → ℝ := Function.update x (Fin.last n) (x (Fin.last n) + ε / 2)
    have hz : z ∈ Metric.ball x ε := by
      rw [Metric.mem_ball, dist_pi_lt_iff hε]
      intro i
      by_cases hi : i = Fin.last n
      · subst hi; simp [z, Real.dist_eq, abs_of_pos (half_pos hε), abs_of_pos hε]; linarith
      · simp [z, hi, hε]
    have hzC := interior_subset (hball hz)
    have hxC := interior_subset hx
    have hinit : Fin.init z = Fin.init x := by
      funext i; simp [z, Fin.init, Fin.castSucc_ne_last]
    have h1 := hzC.2
    rw [hinit, ← hxC.2] at h1
    simp [z] at h1
    linarith
  | @band n d C lo hi hC' _ _ _ ih =>
    have hdn : d < n := by omega
    have hCint := ih hdn
    rw [← subset_empty_iff]
    intro x hx
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 isOpen_interior x hx
    have hsub : Metric.ball (Fin.init x) ε ⊆ C := by
      intro y hy
      have hz : (Fin.snoc y (x (Fin.last n)) : Fin (n + 1) → ℝ) ∈ Metric.ball x ε := by
        rw [Metric.mem_ball, dist_pi_lt_iff hε]
        intro i
        induction i using Fin.lastCases with
        | last => simp [hε]
        | cast i =>
          simp only [Fin.snoc_castSucc]
          exact (dist_le_pi_dist _ _ i).trans_lt (by simpa [Fin.init] using hy)
      have := (interior_subset (hball hz)).1
      simpa using this
    have : Fin.init x ∈ interior C :=
      interior_maximal hsub Metric.isOpen_ball (Metric.mem_ball_self hε)
    rw [hCint] at this
    exact notMem_empty _ this

/-- **A semialgebraic set has empty interior iff the cells of an adapted decomposition lying in it
are all of dimension `< n`.** -/
theorem interior_eq_empty_iff_cells {n : ℕ} {S : Set (Fin n → ℝ)} {𝒟 : Set (Set (Fin n → ℝ))}
    (h𝒟 : IsDecomp n 𝒟) (had : Adapted 𝒟 S) :
    interior S = ∅ ↔ ∀ C ∈ 𝒟, C ⊆ S → ¬ IsCell n n C := by
  constructor
  · intro h C hC hCS hcell
    obtain ⟨x, hx⟩ := hcell.nonempty
    have := interior_maximal hCS hcell.isOpen hx
    rw [h] at this; exact this
  · intro h
    have hS : S = ⋃₀ {C ∈ 𝒟 | C ⊆ S} := by
      ext x
      constructor
      · intro hx
        obtain ⟨C, hC, hxC⟩ := h𝒟.cover x
        exact ⟨C, ⟨hC, had.subset_of_mem hC hxC hx⟩, hxC⟩
      · rintro ⟨C, ⟨-, hCS⟩, hxC⟩; exact hCS hxC
    rw [hS]
    refine interior_sUnion_eq_empty (h𝒟.finite.subset (sep_subset _ _)) ?_ ?_
    · rintro C ⟨hC, -⟩
      obtain ⟨d, hd⟩ := h𝒟.cell C hC
      exact hd.sa
    · rintro C ⟨hC, hCS⟩
      obtain ⟨d, hd⟩ := h𝒟.cell C hC
      have hdn : d < n := by
        rcases hd.le.lt_or_eq with h' | rfl
        · exact h'
        · exact absurd hd (h C hC hCS)
      exact hd.interior_eq_empty hdn

end SemialgMoments.Families.OMin
