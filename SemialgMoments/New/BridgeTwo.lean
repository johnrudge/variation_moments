module

public import SemialgMoments.New.SurveyStatements
public import SemialgMoments.New.AlgGen7
public import SemialgMoments.AlgThm

/-!
# The algebraic-transform and fixed-dimension claims: what is proved

Neither claim is proved here in general.  This file records what the library does establish.

* `not_bridgeTwo_naive`, `not_fixedDimension_naive`: the point masses must be removed.  The
  statements with `M_m` in place of `M*_m` are **false**: a single point mass has `H = 1/s` and
  `M_0 = 1 ∉ π𝒫`.  (These were the earlier encodings in `SurveyStatements.lean`.)
* `bridgeTwo_rational`: the algebraic-transform claim for a rational `H`.
* `bridgeTwo_of_qbar_moments`: the algebraic-transform claim when the moments are algebraic numbers.
* `bridgeTwoStatement_iff_atomfree`: the algebraic-transform claim is equivalent to its atom-free
  case.
* `bridgeTwo_of_fixedDimension`: the fixed-dimension claim (first row) implies the
  algebraic-transform claim.
* `fixedDimension_pi_pow_bound`: the fixed-dimension claim and the levels of the powers of `π` give
  the lower bound on the dimension: `M*_0 = π^k` with `H` algebraic needs at least `k` variables.
-/

@[expose] public section
noncomputable section

namespace SemialgMoments

open MeasureTheory Problem26

/-! ## The point masses must be removed -/

/-- A unit point mass at `0`. -/
def unitPoint : SemialgPair :=
  (nice_point (a := 0) (c := 1) (zero_mem KZ.Qbar) (one_mem KZ.Qbar)).pair

theorem unitPoint_moment (m : ℕ) : unitPoint.moment m = if m = 0 then 1 else 0 := by
  rw [unitPoint, Nice.pair_moment, mom, integral_fin_zero]
  split_ifs with h
  · simp [h]
  · simp [h]

theorem unitPoint_algebraicGerm : unitPoint.AlgebraicGerm := by
  have h : PowerSeries.mk unitPoint.moment = 1 := by
    ext n
    rw [PowerSeries.coeff_mk, unitPoint_moment, PowerSeries.coeff_one]
  rw [SemialgPair.AlgebraicGerm, h]
  exact isAlgebraic_one

theorem unitPoint_pairCauchy (s : ℂ) : pairCauchy unitPoint s = s⁻¹ := by
  show ∑ _i : Fin 1, ∫ _x : Fin 0 → ℝ, (1 : ℂ) * (s - 0)⁻¹ = s⁻¹
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, one_smul, integral_fin_zero]
  simp

theorem unitPoint_algebraicAtInfty : AlgebraicAtInfty (pairCauchy unitPoint) := by
  refine AlgebraicAtInfty.of_rational ⟨1, Polynomial.X, Polynomial.X_ne_zero, 0, fun s hs => ?_⟩
  rw [unitPoint_pairCauchy, Polynomial.eval_X, Polynomial.eval_one]
  exact mul_inv_cancel₀ (norm_pos_iff.1 hs)

theorem unitPoint_not_piP : ¬ piP (unitPoint.moment 0) := by
  rw [unitPoint_moment]
  intro h
  simp only [ite_true] at h
  exact one_ne_zero (eq_zero_of_piP (one_mem KZ.Qbar) h)

/-- **The algebraic-transform claim is false without removing the point masses.**  With `M_m` in
place of `M*_m`, and with either reading of "`H` is algebraic", the unit point mass is a
counterexample. -/
theorem not_bridgeTwo_naive :
    (¬ ∀ P : SemialgPair, AlgebraicAtInfty (pairCauchy P) → ∀ m : ℕ, piP (P.moment m)) ∧
    (¬ ∀ P : SemialgPair, P.AlgebraicGerm → ∀ m : ℕ, piP (P.moment m)) :=
  ⟨fun h => unitPoint_not_piP (h _ unitPoint_algebraicAtInfty 0),
    fun h => unitPoint_not_piP (h _ unitPoint_algebraicGerm 0)⟩

/-- `𝒮_d ⊆ 𝒫`. -/
theorem saSpan_le_periodRing (d : ℕ) {z : ℂ} (hz : z ∈ saSpan d) : z ∈ KZ.periodRing := by
  have h1 : kzSpan (d + 1) ≤ Subalgebra.toSubmodule KZ.periodRing := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨r, ⟨n, _, hr⟩, rfl⟩
    exact Algebra.subset_adjoin ⟨r, (isKZReal_iff_exists r).2 ⟨n, hr⟩, rfl⟩
  exact h1 (saSpan_le_kzSpan d hz)

/-- **The fixed-dimension claim is false without removing the point masses**, for the same reason.
-/
theorem not_fixedDimension_naive :
    ¬ ∀ (n : ℕ) (P : SemialgPair), 1 ≤ n → (∀ i, P.N i ≤ n) → P.AlgebraicGerm →
      ∀ m : ℕ, ∃ y ∈ saSpan (n - 1), P.moment m = (Real.pi : ℂ) * y := by
  intro h
  obtain ⟨y, hy, he⟩ := h 1 unitPoint le_rfl (fun _ => Nat.zero_le 1) unitPoint_algebraicGerm 0
  exact unitPoint_not_piP ⟨y, saSpan_le_periodRing _ hy, he⟩

/-! ## The algebraic-transform claim: the cases that are proved -/

/-- For a pair without atoms, `M*_m = M_m`. -/
theorem momentStar_of_atomfree {P : SemialgPair} (h : ∀ a, P.mass {a} = 0) (m : ℕ) :
    P.momentStar m = P.moment m := by
  simp [SemialgPair.momentStar, h]

/-- **The algebraic-transform claim for a rational `H`.**  No hypothesis on the moments. -/
theorem bridgeTwo_rational (P : SemialgPair) (r : RatFunc ℂ) (h : P.GermIs r) (m : ℕ) :
    piP (P.momentStar m) :=
  (theorem_rational_moments P r h).2 m

/-- **The algebraic-transform claim when the moments are algebraic numbers** (the setting of Theorem
1.6 of the mass paper). -/
theorem bridgeTwo_of_qbar_moments (P : SemialgPair) (hm : ∀ m, P.moment m ∈ KZ.Qbar)
    (halg : P.AlgebraicGerm) (m : ℕ) : piP (P.momentStar m) := by
  classical
  obtain ⟨S, c, hS, hsum, -⟩ := theorem_alg_i P hm halg
  refine (theorem_mero_moments P (r := fun s => ∑ a ∈ S, c a / (s - a)) (Z := S)
    (fun a ha => (hS a ha).1) (fun s hs => ?_) (fun a _ => ?_) hsum).2 m
  · refine DifferentiableAt.fun_sum fun a ha => ?_
    have hne : s - a ≠ 0 := sub_ne_zero.2 fun h => hs (by simpa [h] using ha)
    exact (differentiableAt_const _).div (differentiableAt_id.sub_const a) hne
  · refine MeromorphicAt.fun_sum fun b _ => ?_
    exact (MeromorphicAt.const _ _).div ((MeromorphicAt.id _).sub (MeromorphicAt.const _ _))

/-- **The algebraic-transform claim is equivalent to its atom-free case.** -/
theorem bridgeTwoStatement_iff_atomfree :
    BridgeTwoStatement ↔
      ∀ Q : SemialgPair, (∀ a, Q.mass {a} = 0) → Q.AlgebraicGerm → ∀ m, piP (Q.moment m) := by
  constructor
  · intro h Q hQ halg m
    rw [← momentStar_of_atomfree hQ m]
    exact h Q halg m
  · intro h P halg m
    exact (alg_general_of_atomfree' h P halg).2 m

/-! ## The fixed-dimension claim -/

/-- **The fixed-dimension claim (first row) implies the algebraic-transform claim**, because
`𝒮_d ⊆ 𝒫`. -/
theorem bridgeTwo_of_fixedDimension (h : FixedDimensionStatement) : BridgeTwoStatement := by
  intro P halg m
  obtain ⟨y, hy, he⟩ := h (Finset.univ.sup P.N + 1) P (Nat.le_add_left 1 _)
    (fun i => (Finset.le_sup (Finset.mem_univ i)).trans (Nat.le_succ _)) halg m
  exact ⟨y, saSpan_le_periodRing _ hy, he⟩

/-- **The lower bound on the dimension, conditional on the fixed-dimension claim.**  If `H` is
algebraic and `M*_0 = π^k` with `k ≥ 1`, then some summand has at least `k` variables: the
fixed-dimension claim puts `π^{k-1}` in `𝒮_{n-1}`, and Proposition 6.1 (3) (`pi_pow_mem_saSpan_iff`,
proved) forbids that for `n < k`. -/
theorem fixedDimension_pi_pow_bound (h : FixedDimensionStatement) {n k : ℕ} (hn : 1 ≤ n)
    (hk : 1 ≤ k) (P : SemialgPair) (hN : ∀ i, P.N i ≤ n) (halg : P.AlgebraicGerm)
    (h0 : P.momentStar 0 = (Real.pi : ℂ) ^ k) : k ≤ n := by
  obtain ⟨y, hy, he⟩ := h n P hn hN halg 0
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hyj : y = (Real.pi : ℂ) ^ j := by
    rw [h0, pow_succ'] at he
    exact (mul_left_cancel₀ hπ he).symm
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · exact hn
  · rw [hyj] at hy
    have := (pi_pow_mem_saSpan_iff hj).1 hy
    omega

end SemialgMoments

end
end
