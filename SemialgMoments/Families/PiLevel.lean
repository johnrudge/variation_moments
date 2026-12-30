module

public import SemialgMoments.MainNew
public import SemialgMoments.New.HodgeLevel
public import SemialgMoments.New.LevelProducts

/-!
# Proposition pilevel, as stated

(1) `ℓ(A) = 0 ⇔ A ∈ ℚ̄`, and `ℓ(AA') ≤ ℓ(A) + ℓ(A')`; (2) `ℓ(π^j) ≤ j` for `j ≥ 0`,
`ℓ(π) = ℓ(log 2) = 1`; (3) `𝒮_q ∩ π^{q+1} 𝒫 = {0}`, `ℓ(π^j) = j` for `j ≥ 0`.
-/

@[expose] public section
noncomputable section

namespace SemialgMoments.ArithVar

open MeasureTheory OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Geo Problem26

theorem isAlgebraic_of_isSARealIn_zero {r : ℝ} (h : IsSARealIn 0 r) : IsAlgebraic ℚ r := by
  obtain ⟨f, hf, -, rfl⟩ := h
  haveI : Geo.SA.QE := Geo.SA.QE.assembled
  have hint : ∫ x, f x = f default := by
    rw [integral_unique]
    have h1 : (volume : Measure (Fin 0 → ℝ)).real Set.univ = 1 := by
      rw [MeasureTheory.volume_pi, Measure.pi_of_empty]; simp
    rw [h1, one_smul]; congr 1; exact Subsingleton.elim _ _
  rw [hint]
  have hpt : Geo.SA.Const (∅ : Set ℝ) (default : Fin 0 → ℝ) := by sadef
  exact Geo.SA.const_real_empty_iff.1 (Geo.SA.const_image hf hpt)

/-- `𝒮_0 = ℚ̄`. -/
theorem mem_saSpan_zero_iff {A : ℂ} : A ∈ saSpan 0 ↔ IsAlgebraic ℚ A := by
  constructor
  · intro hA
    induction hA using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨r, ⟨n, hn, hr⟩, rfl⟩ := hx
      obtain rfl : n = 0 := by omega
      simpa using (isAlgebraic_of_isSARealIn_zero hr).algebraMap (A := ℂ)
    | zero => exact isAlgebraic_zero
    | add x y _ _ hx hy => exact hx.add hy
    | smul c x _ hx =>
      rw [Algebra.smul_def]
      exact (mem_algebraicClosure_iff.1 c.2).mul hx
  · intro h
    have h1 := Submodule.smul_mem (saSpan 0)
      (⟨A, mem_algebraicClosure_iff.2 h⟩ : KZ.Qbar) (one_mem_saSpan 0)
    rwa [Algebra.smul_def, mul_one] at h1

theorem ell_le_of_mem {A : ℂ} {q : ℕ} (h : A ∈ saSpan q) : ell A ≤ q :=
  iInf₂_le q h

theorem ell_attained {A : ℂ} (h : ell A ≠ ⊤) : ∃ q : ℕ, A ∈ saSpan q ∧ ell A = q := by
  classical
  have hS : ∃ q, A ∈ saSpan q := by
    by_contra hn
    push Not at hn
    apply h
    simp only [ell, Set.mem_ofPred_eq, hn, iInf_false, iInf_top]
  refine ⟨Nat.find hS, Nat.find_spec hS, le_antisymm (ell_le_of_mem (Nat.find_spec hS))
    (le_iInf₂ fun q hq => ?_)⟩
  exact_mod_cast Nat.find_min' hS hq

/-- **Prop pilevel (1)**, first part. -/
theorem ell_eq_zero_iff {A : ℂ} : ell A = 0 ↔ IsAlgebraic ℚ A := by
  constructor
  · intro h
    obtain ⟨q, hq, hq'⟩ := ell_attained (by rw [h]; exact ENat.zero_ne_top)
    rw [h] at hq'
    have : q = 0 := by exact_mod_cast hq'.symm
    subst this
    exact mem_saSpan_zero_iff.1 hq
  · intro h
    exact nonpos_iff_eq_zero.1 (by exact_mod_cast ell_le_of_mem (mem_saSpan_zero_iff.2 h))

/-- **Prop pilevel (1)**, second part. -/
theorem ell_mul_le (A A' : ℂ) : ell (A * A') ≤ ell A + ell A' := by
  by_cases hA : ell A = ⊤
  · rw [hA, top_add]; exact le_top
  by_cases hA' : ell A' = ⊤
  · rw [hA', add_top]; exact le_top
  obtain ⟨q, hq, e⟩ := ell_attained hA
  obtain ⟨q', hq', e'⟩ := ell_attained hA'
  rw [e, e']
  have := ell_le_of_mem (saSpan_mul_le q q' (Submodule.mul_mem_mul hq hq'))
  exact_mod_cast this

/-- **Prop pilevel (3)**, second part, for all `j ≥ 0`. -/
theorem ell_pi_pow_all (j : ℕ) : ell ((Real.pi : ℂ) ^ j) = j := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · rw [pow_zero, Nat.cast_zero]; exact ell_eq_zero_iff.2 isAlgebraic_one
  · exact SemialgMoments.ell_pi_pow hj

/-- **Proposition pilevel.** -/
theorem prop_pilevel :
    (∀ A : ℂ, ell A = 0 ↔ IsAlgebraic ℚ A) ∧ (∀ A A' : ℂ, ell (A * A') ≤ ell A + ell A') ∧
    (∀ j : ℕ, ell ((Real.pi : ℂ) ^ j) ≤ j) ∧ ell (Real.pi : ℂ) = 1 ∧
    ell (Real.log 2 : ℂ) = 1 ∧
    (∀ (q : ℕ) (z y : ℂ), z ∈ saSpan q → y ∈ Problem26.KZ.periodRing →
      z = (Real.pi : ℂ) ^ (q + 1) * y → z = 0) ∧
    (∀ j : ℕ, ell ((Real.pi : ℂ) ^ j) = j) := by
  refine ⟨fun A => ell_eq_zero_iff, ell_mul_le, fun j => (ell_pi_pow_all j).le, ?_, ?_,
    fun q z y hz hy h => saSpan_period_level hz hy h, ell_pi_pow_all⟩
  · have := ell_pi_pow_all 1; rwa [pow_one, Nat.cast_one] at this
  · have := LevelProducts.ell_log (α := 2) (by exact_mod_cast isAlgebraic_algebraMap (R := ℚ) (A := ℝ) (2 : ℚ)) two_pos
      (by norm_num)
    exact_mod_cast this

end SemialgMoments.ArithVar

end
