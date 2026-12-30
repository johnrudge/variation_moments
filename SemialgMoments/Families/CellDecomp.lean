module

public import SemialgMoments.Families.Decomp

/-!
# Cylindrical cell decomposition

* `pc_zero`: the base case.
* `pc_succ`: `(∀ m ≤ n, PC m) → CD (n + 1) → PC (n + 1)`.
  * On a full-dimensional, hence open, cell adapted to the discontinuity set of `f`, the function
    `f` is continuous, because that set has empty interior (generic continuity).
  * A lower-dimensional cell is homeomorphic to an open cell in `ℝᵈ`, `d ≤ n`. Piecewise
    continuity there pulls back.
* **`pc_all`, `cd_all`**: every finite family of semialgebraic sets in `ℝⁿ` has an adapted
  cylindrical cell decomposition, on whose cells finitely many given semialgebraic functions are
  continuous.
* `finite_components`: every semialgebraic set is a finite union of connected semialgebraic sets.
-/

@[expose] public section
noncomputable section

open Set Topology

namespace SemialgMoments.Families.OMin

open OAI.NumberTheory.Transcendence.Geo

local notation "U" => (Set.univ : Set ℝ)

theorem pc_zero : PC 0 := by
  intro 𝒮 ℱ _ _ _ _
  refine ⟨{univ}, ⟨finite_singleton _, ?_, ?_, ?_⟩, ?_, ?_⟩
  · rintro C rfl; exact ⟨0, IsCell.pt⟩
  · rintro C rfl C' rfl _; rfl
  · intro x; exact ⟨univ, rfl, trivial⟩
  · rintro S - C rfl
    rcases S.eq_empty_or_nonempty with h | ⟨x, hx⟩
    · right; rw [h]; exact disjoint_empty _
    · left; intro y _; rwa [Subsingleton.elim y x]
  · rintro C rfl f -
    exact (continuous_of_const fun x y => by rw [Subsingleton.elim x y]).continuousOn

theorem sa_disc {n : ℕ} {f : (Fin n → ℝ) → ℝ} (hf : SA U f) :
    SA U fun x => x ∈ {x | ¬ ContinuousAt f x} := by
  simp only [mem_ofPred_eq, continuousAt_iff_CAn, CAn]; sadef

theorem interior_disc {n : ℕ} {f : (Fin n → ℝ) → ℝ} (hf : SA U f) :
    interior {x | ¬ ContinuousAt f x} = ∅ := by
  obtain ⟨g, hg, hcont⟩ := generic_continuity hf
  refine subset_eq_empty (interior_mono fun x hx => ?_) (interior_zeroSet hg)
  by_contra h
  exact hx (hcont x h)

theorem pc_succ {n : ℕ} (hPC : ∀ m ≤ n, PC m) (hCD : CD (n + 1)) : PC (n + 1) := by
  intro 𝒮 ℱ h𝒮f hℱf h𝒮sa hℱsa
  -- first level: adapted to the discontinuity sets
  obtain ⟨𝒟₁, h𝒟₁, had₁⟩ := hCD ((fun f => {x | ¬ ContinuousAt f x}) '' ℱ) (hℱf.image _)
    (by rintro S ⟨f, hf, rfl⟩; exact sa_disc (hℱsa f hf))
  -- each cell is covered by finitely many pieces on which every `f` is continuous
  have hpieces : ∀ C ∈ 𝒟₁, ∃ Pc : Set (Set (Fin (n + 1) → ℝ)), Pc.Finite ∧
      (∀ P ∈ Pc, SA U fun x => x ∈ P) ∧ (∀ x ∈ C, ∃ P ∈ Pc, x ∈ P) ∧
      ∀ P ∈ Pc, ∀ f ∈ ℱ, ContinuousOn f P := by
    intro C hC
    obtain ⟨d, hd⟩ := h𝒟₁.cell C hC
    rcases (show d ≤ n ∨ d = n + 1 by have := hd.le; omega) with hdn | rfl
    · -- lower-dimensional cell: pull back from the model
      obtain ⟨φ, ψ, hφ, hψ, hφc, hψc, hψφ, -⟩ := hd.model
      obtain ⟨𝒟C, h𝒟C, -, hcontC⟩ := hPC d hdn ∅ ((fun f => f ∘ ψ) '' ℱ) finite_empty
        (hℱf.image _) (by simp) (by rintro g ⟨f, hf, rfl⟩; exact (hℱsa f hf).comp hψ)
      have hCsa := hd.sa
      refine ⟨(fun D => C ∩ φ ⁻¹' D) '' 𝒟C, h𝒟C.finite.image _, ?_, ?_, ?_⟩
      · rintro P ⟨D, hD, rfl⟩
        obtain ⟨d', hd'⟩ := h𝒟C.cell D hD
        have hDsa := hd'.sa
        simp only [mem_inter_iff, mem_preimage]; sadef
      · intro x hx
        obtain ⟨D, hD, hxD⟩ := h𝒟C.cover (φ x)
        exact ⟨_, ⟨D, hD, rfl⟩, hx, hxD⟩
      · rintro P ⟨D, hD, rfl⟩ f hf
        have h1 : ContinuousOn ((f ∘ ψ) ∘ φ) (C ∩ φ ⁻¹' D) :=
          (hcontC D hD _ ⟨f, hf, rfl⟩).comp (hφc.mono inter_subset_left) fun x hx => hx.2
        exact h1.congr fun x hx => by simp [hψφ x hx.1]
    · -- full-dimensional cell: open, hence disjoint from the discontinuity sets
      refine ⟨{C}, finite_singleton _, fun P hP => by rw [mem_singleton_iff.1 hP]; exact hd.sa,
        fun x hx => ⟨C, rfl, hx⟩, ?_⟩
      intro P hP f hf
      rw [mem_singleton_iff.1 hP]
      have hopen := hd.isOpen
      rcases had₁ _ ⟨f, hf, rfl⟩ C hC with hsub | hdisj
      · obtain ⟨x, hx⟩ := hd.nonempty
        have : x ∈ interior {x | ¬ ContinuousAt f x} :=
          interior_maximal hsub hopen hx
        rw [interior_disc (hℱsa f hf)] at this
        exact absurd this (notMem_empty x)
      · intro x hx
        have : ContinuousAt f x := by
          by_contra h; exact hdisj.notMem_of_mem_left hx h
        exact this.continuousWithinAt
  choose! Pc hPcf hPcsa hPccov hPccont using hpieces
  -- second level: adapted to `𝒮` and all the pieces
  obtain ⟨𝒟, h𝒟, had⟩ := hCD (𝒮 ∪ ⋃ C ∈ 𝒟₁, Pc C)
    (h𝒮f.union (h𝒟₁.finite.biUnion fun C hC => hPcf C hC))
    (by
      rintro S (hS | hS)
      · exact h𝒮sa S hS
      · obtain ⟨C, hC, hSC⟩ := mem_iUnion₂.1 hS
        exact hPcsa C hC S hSC)
  refine ⟨𝒟, h𝒟, fun S hS => had S (Or.inl hS), fun E hE f hf => ?_⟩
  rcases (show E = ∅ ∨ E.Nonempty from E.eq_empty_or_nonempty) with h | ⟨x, hxE⟩
  · rw [h]; exact continuousOn_empty _
  obtain ⟨C, hC, hxC⟩ := h𝒟₁.cover x
  obtain ⟨P, hP, hxP⟩ := hPccov C hC x hxC
  have hEP : E ⊆ P :=
    (had P (Or.inr (mem_iUnion₂.2 ⟨C, hC, hP⟩))).subset_of_mem hE hxE hxP
  exact (hPccont C hC P hP f hf).mono hEP

/-- **Piecewise continuity / cell decomposition in every dimension.** -/
theorem pc_all (n : ℕ) : PC n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => exact pc_zero
    | succ n => exact pc_succ (fun m hm => ih m (by omega)) (cd_succ (ih n (by omega)))

/-- **Cylindrical cell decomposition.** -/
theorem cd_all (n : ℕ) : CD n := fun 𝒮 h1 h2 => by
  obtain ⟨𝒟, h, ha, -⟩ := pc_all n 𝒮 ∅ h1 finite_empty h2 (by simp)
  exact ⟨𝒟, h, ha⟩

/-- **A semialgebraic set is a finite union of connected semialgebraic sets** (cells). -/
theorem finite_components {n : ℕ} {S : Set (Fin n → ℝ)} (hS : SA U fun x => x ∈ S) :
    ∃ 𝒞 : Set (Set (Fin n → ℝ)), 𝒞.Finite ∧ (∀ C ∈ 𝒞, IsPreconnected C ∧ C.Nonempty ∧
      SA U fun x => x ∈ C) ∧ ⋃₀ 𝒞 = S := by
  obtain ⟨𝒟, h𝒟, had⟩ := cd_all n {S} (finite_singleton _) (by rintro _ rfl; exact hS)
  have hadS := had S rfl
  refine ⟨{C ∈ 𝒟 | C ⊆ S}, h𝒟.finite.subset (sep_subset _ _), ?_, ?_⟩
  · rintro C ⟨hC, -⟩
    obtain ⟨d, hd⟩ := h𝒟.cell C hC
    exact ⟨hd.isPreconnected, hd.nonempty, hd.sa⟩
  · ext x
    constructor
    · rintro ⟨C, ⟨-, hCS⟩, hxC⟩; exact hCS hxC
    · intro hx
      obtain ⟨C, hC, hxC⟩ := h𝒟.cover x
      exact ⟨C, ⟨hC, hadS.subset_of_mem hC hxC hx⟩, hxC⟩

end SemialgMoments.Families.OMin
