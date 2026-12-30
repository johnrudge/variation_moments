module

public import SemialgMoments.Families.UnifPoly

/-!
# Definable infima and small witnesses

* `sa_sInf`: `x ↦ sInf {t | A x t}` is semialgebraic when `A` is.
* **`unif_small_witness`**: in a semialgebraic family of sets `S(c, R)` with a semialgebraic
  `φ ≥ 0`, there are `k` and a finite set `Z` such that, for `c ∉ Z` and large `R`, a nonempty
  `S(c, R)` contains a point with `φ ≤ R^k`.
-/

@[expose] public section
noncomputable section

open Set Filter

namespace SemialgMoments.Families.OMin

open OAI.NumberTheory.Transcendence.Geo

local notation "U" => (Set.univ : Set ℝ)

theorem sInf_eq_iff (S : Set ℝ) (t : ℝ) :
    sInf S = t ↔ ((S.Nonempty ∧ BddBelow S) ∧ (∀ s ∈ S, t ≤ s) ∧ (∀ t', t < t' → ∃ s ∈ S, s < t')) ∨
      (¬ (S.Nonempty ∧ BddBelow S) ∧ t = 0) := by
  by_cases h : S.Nonempty ∧ BddBelow S
  · have hglb := isGLB_csInf h.1 h.2
    simp only [h, true_and, not_true_eq_false, false_and, or_false]
    constructor
    · rintro rfl
      refine ⟨fun s hs => csInf_le h.2 hs, fun t' ht' => ?_⟩
      by_contra hcon; push Not at hcon
      exact absurd (le_csInf h.1 hcon) (not_le.2 ht')
    · rintro ⟨hlow, happ⟩
      refine hglb.unique ⟨hlow, fun b hb => ?_⟩
      by_contra hcon; push Not at hcon
      obtain ⟨s, hs, hsb⟩ := happ b hcon
      exact absurd (hb hs) (not_le.2 hsb)
  · simp only [h, false_and, false_or, not_false_eq_true, true_and]
    rw [not_and_or] at h
    rcases h with h | h
    · rw [not_nonempty_iff_eq_empty.1 h, Real.sInf_empty]; exact eq_comm
    · rw [Real.sInf_of_not_bddBelow h]; exact eq_comm

/-- **Definable infimum.** -/
theorem sa_sInf {X : Type} [SACoord X] {A : X → ℝ → Prop} (hA : SA U fun p : X × ℝ => A p.1 p.2) :
    SA U fun x => sInf {t | A x t} := by
  refine SA.of_iff (fun x t => (((∃ s, A x s) ∧ (∃ b, ∀ s, A x s → b ≤ s)) ∧ (∀ s, A x s → t ≤ s) ∧
      (∀ t', t < t' → ∃ s, A x s ∧ s < t')) ∨
      (¬ ((∃ s, A x s) ∧ (∃ b, ∀ s, A x s → b ≤ s)) ∧ t = 0)) (by sadef) fun x t => ?_
  rw [sInf_eq_iff]
  simp only [Set.Nonempty, BddBelow, lowerBounds, Set.mem_ofPred_eq]

/-- **Small witnesses**, uniformly in a one-parameter family. -/
theorem unif_small_witness {ι : Type} [Fintype ι] {S : ℝ → ℝ → (ι → ℝ) → Prop} {φ : (ι → ℝ) → ℝ}
    (hS : SA U fun p : (ℝ × ℝ) × (ι → ℝ) => S p.1.1 p.1.2 p.2) (hφ : SA U φ) (hφ0 : ∀ y, 0 ≤ φ y) :
    ∃ k : ℕ, ∃ Z : Set ℝ, Z.Finite ∧ ∀ c ∉ Z, ∃ R₀ : ℝ, ∀ R, R₀ ≤ R →
      (∃ y, S c R y) → ∃ y, S c R y ∧ φ y ≤ R ^ k := by
  set m : ℝ → ℝ → ℝ := fun c R => sInf {t | ∃ y, S c R y ∧ φ y = t}
  have hm : SA U fun p : ℝ × ℝ => m p.1 p.2 :=
    sa_sInf (X := ℝ × ℝ) (A := fun p t => ∃ y, S p.1 p.2 y ∧ φ y = t) (by sadef)
  obtain ⟨k, Z, hZ, hk⟩ := unif_poly_bound hm
  refine ⟨k + 1, Z, hZ, fun c hc => ?_⟩
  obtain ⟨R₀, hR₀⟩ := hk c hc
  refine ⟨max R₀ 2, fun R hR ⟨y₀, hy₀⟩ => ?_⟩
  have hR2 : 2 ≤ R := le_trans (le_max_right _ _) hR
  have hmk := hR₀ R (le_trans (le_max_left _ _) hR)
  set T := {t | ∃ y, S c R y ∧ φ y = t}
  have hne : T.Nonempty := ⟨_, y₀, hy₀, rfl⟩
  have hbdd : BddBelow T := ⟨0, fun t ⟨y, _, hyt⟩ => hyt ▸ hφ0 y⟩
  obtain ⟨t, ⟨y, hy, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt hne (lt_add_one (sInf T))
  refine ⟨y, hy, ?_⟩
  have h1 : sInf T ≤ R ^ k := (le_abs_self _).trans hmk
  have h2 : 1 ≤ R ^ k := one_le_pow₀ (by linarith)
  calc φ y ≤ sInf T + 1 := hlt.le
    _ ≤ R ^ k + R ^ k := by linarith
    _ ≤ R * R ^ k := by nlinarith
    _ = R ^ (k + 1) := by ring

/-- Small witnesses, for families of points of `ℂⁿ`. -/
theorem unif_small_witnessC {n : ℕ} {S : ℝ → ℝ → (Fin n → ℂ) → Prop} {φ : (Fin n → ℂ) → ℝ}
    (hS : SA U fun p : (ℝ × ℝ) × (Fin n → ℂ) => S p.1.1 p.1.2 p.2) (hφ : SA U φ) (hφ0 : ∀ y, 0 ≤ φ y) :
    ∃ k : ℕ, ∃ Z : Set ℝ, Z.Finite ∧ ∀ c ∉ Z, ∃ R₀ : ℝ, ∀ R, R₀ ≤ R →
      (∃ y, S c R y) → ∃ y, S c R y ∧ φ y ≤ R ^ k := by
  set m : ℝ → ℝ → ℝ := fun c R => sInf {t | ∃ y, S c R y ∧ φ y = t}
  have hm : SA U fun p : ℝ × ℝ => m p.1 p.2 :=
    sa_sInf (X := ℝ × ℝ) (A := fun p t => ∃ y, S p.1 p.2 y ∧ φ y = t) (by sadef)
  obtain ⟨k, Z, hZ, hk⟩ := unif_poly_bound hm
  refine ⟨k + 1, Z, hZ, fun c hc => ?_⟩
  obtain ⟨R₀, hR₀⟩ := hk c hc
  refine ⟨max R₀ 2, fun R hR ⟨y₀, hy₀⟩ => ?_⟩
  have hR2 : 2 ≤ R := le_trans (le_max_right _ _) hR
  have hmk := hR₀ R (le_trans (le_max_left _ _) hR)
  set T := {t | ∃ y, S c R y ∧ φ y = t}
  have hne : T.Nonempty := ⟨_, y₀, hy₀, rfl⟩
  have hbdd : BddBelow T := ⟨0, fun t ⟨y, _, hyt⟩ => hyt ▸ hφ0 y⟩
  obtain ⟨t, ⟨y, hy, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt hne (lt_add_one (sInf T))
  refine ⟨y, hy, ?_⟩
  have h1 : sInf T ≤ R ^ k := (le_abs_self _).trans hmk
  have h2 : 1 ≤ R ^ k := one_le_pow₀ (by linarith)
  calc φ y ≤ sInf T + 1 := hlt.le
    _ ≤ R ^ k + R ^ k := by linarith
    _ ≤ R * R ^ k := by nlinarith
    _ = R ^ (k + 1) := by ring

end SemialgMoments.Families.OMin
