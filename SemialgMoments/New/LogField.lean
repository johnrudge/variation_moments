module

public import SemialgMoments.OAIExt.KummerInstance
public import SemialgMoments.New.LogLevel
public import SemialgMoments.Families.ThmDPrime

/-!
# `ℚ̄(log α) ∩ π𝒫 = {0}`

For a real algebraic `α > 0`, `α ≠ 1`, the field `ℚ̄(log α)` contains no nonzero element of `π𝒫`
(**`logField_inter_piP`**). So Theorem D′ applies to sequences with transcendental moments, for
instance `M_m = log 2/(m+1)` (**`piFree_log_two`**).

Write `L = log α`. The profile of `L` twisted by complex conjugation is `t ↦ L (2 - t)`, on the
Kummer system of `OAIExt/KummerInstance.lean`. Twisted profiles are multiplicative and additive,
and constant on `ℚ̄`, so the twisted profile of `f(L)`, `f ∈ ℚ̄[X]`, is `f(L (2 - t))`. If
`f(L) ∈ π𝒫`, this vanishes at `t = 0` by the orbit criterion: `f(2L) = 0`. Applied to `f(2X)`,
`f(4X)`, …, this gives infinitely many zeros `2^k L` of `f`, so `f = 0`. The transcendence of `L`
is not used.
-/

@[expose] public section
noncomputable section

namespace SemialgMoments.LogField

open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.KZ
open OAI.NumberTheory.Transcendence.KZ.Degree
open OAI.NumberTheory.Transcendence.MumfordTate
open OAI.NumberTheory.Transcendence.Groups

/-- Complex conjugation, as a field automorphism of `ℂ`. -/
def conjC : GalC := Complex.conjAe.toRingEquiv

variable {α : ℝ}

/-- The twisted profile of `log α` for complex conjugation is `t ↦ (log α) (2 - t)`. -/
theorem exhibitsAt_log (hα : IsAlgebraic ℚ α) (h0 : 0 < α) :
    ExhibitsAt HGeometric conjC (Real.log α : ℂ)
      (Polynomial.C (2 * (Real.log α : ℂ)) - Polynomial.C (Real.log α : ℂ) * Polynomial.X) := by
  have hαC : IsAlgebraic ℚ (α : ℂ) := hα.algHom (Complex.ofRealAm.restrictScalars ℚ)
  let a : qbar := ⟨(α : ℂ), (mem_algebraicClosure_iff).2 hαC⟩
  have ha : a ≠ 0 := fun h => h0.ne' (by
    have := congrArg (fun x : qbar => (x : ℂ)) h
    simpa [a] using this)
  obtain ⟨X, hX⟩ := OAIExt.isKummerShape_kummerA (Units.mk0 a ha)
  have hl : Complex.log ((Units.mk0 a ha : qbar) : ℂ) = (Real.log α : ℂ) :=
    (Complex.ofReal_log h0.le).symm
  rw [hl, show tatePeriod = 2 * (Real.pi : ℂ) * Complex.I from rfl] at hX
  have h := hX.exhibitsAt conjC
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have e : conjC (-(Real.log α : ℂ) / (2 * (Real.pi : ℂ) * Complex.I))
      * (2 * (Real.pi : ℂ) * Complex.I) = (Real.log α : ℂ) := by
    change (starRingEnd ℂ) _ * _ = _
    simp only [map_div₀, map_neg, map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
    have := Complex.I_ne_zero
    field_simp
  rw [e] at h
  convert h using 3
  ring

/-- Twisted profiles are constant on `ℚ̄`. -/
theorem exhibitsAt_const {m : FI} {X : HSys m} (hX : HGeometric X) (σ : GalC) (a : qbar) :
    ExhibitsAt HGeometric σ (a : ℂ) (Polynomial.C (a : ℂ)) :=
  ⟨m, X, hX, MvPolynomial.C a, by simp [Degree.read], fun t => by simp [Degree.read]⟩

/-- The twisted profile of `f(z)` is `f` of the twisted profile of `z`, for `f ∈ ℚ̄[X]`. -/
theorem exhibitsAt_aeval {σ : GalC} {z : ℂ} {P : Polynomial ℂ}
    (h : ExhibitsAt HGeometric σ z P) (f : Polynomial qbar) :
    ExhibitsAt HGeometric σ (Polynomial.aeval z f)
      (f.eval₂ (Polynomial.C.comp (algebraMap qbar ℂ)) P) := by
  obtain ⟨m, X, hX, _⟩ := id h
  induction f using Polynomial.induction_on with
  | C a => simpa using exhibitsAt_const hX σ a
  | add p q hp hq => simpa [Polynomial.eval₂_add] using hp.add hq
  | monomial n a ih =>
    simpa [pow_succ, mul_assoc, Polynomial.eval₂_mul, Polynomial.eval₂_pow] using ih.mul h

/-- If `f(log α) ∈ π𝒫`, then `f(2 log α) = 0`. -/
theorem aeval_two_mul_log (hα : IsAlgebraic ℚ α) (h0 : 0 < α) (f : Polynomial qbar)
    (h : piP (Polynomial.aeval (Real.log α : ℂ) f)) :
    Polynomial.aeval (2 * (Real.log α : ℂ)) f = 0 := by
  by_contra hne
  refine not_piP_of_profileAt conjC ?_ h
  rw [(exhibitsAt_aeval (exhibitsAt_log hα h0) f).profileAt_eq, ← Polynomial.coe_evalRingHom,
    Polynomial.hom_eval₂]
  have e : (Polynomial.evalRingHom (0 : ℂ)) (Polynomial.C (2 * (Real.log α : ℂ))
      - Polynomial.C (Real.log α : ℂ) * Polynomial.X) = 2 * (Real.log α : ℂ) := by simp
  have e2 : (Polynomial.evalRingHom (0 : ℂ)).comp (Polynomial.C.comp (algebraMap qbar ℂ))
      = algebraMap qbar ℂ := by ext x; simp
  rw [e, e2]
  exact hne

/-- **`ℚ̄[log α] ∩ π𝒫 = {0}`**, in the strong form that the polynomial itself vanishes. -/
theorem eq_zero_of_piP_aeval_log (hα : IsAlgebraic ℚ α) (h0 : 0 < α) (h1 : α ≠ 1)
    (f : Polynomial qbar) (h : piP (Polynomial.aeval (Real.log α : ℂ) f)) : f = 0 := by
  have hL : (Real.log α : ℂ) ≠ 0 := LogLevel.log_ne_zero h0 h1
  have hz : piP (0 : ℂ) := ⟨0, zero_mem _, by simp⟩
  have key : ∀ k : ℕ, Polynomial.aeval ((2 : ℂ) ^ (k + 1) * (Real.log α : ℂ)) f = 0 := by
    intro k
    induction k with
    | zero => simpa using aeval_two_mul_log hα h0 f h
    | succ k ih =>
      have e : ∀ x : ℂ, Polynomial.aeval x
          (f.comp (Polynomial.C ((2 : qbar) ^ (k + 1)) * Polynomial.X))
          = Polynomial.aeval ((2 : ℂ) ^ (k + 1) * x) f := by
        intro x; rw [Polynomial.aeval_comp]; simp only [map_mul, Polynomial.aeval_X,
          map_pow, map_ofNat]
      have := aeval_two_mul_log hα h0
        (f.comp (Polynomial.C ((2 : qbar) ^ (k + 1)) * Polynomial.X)) (by rw [e, ih]; exact hz)
      rw [e] at this
      rw [← this, show (2 : ℂ) ^ (k + 1 + 1) * (Real.log α : ℂ)
        = 2 ^ (k + 1) * (2 * (Real.log α : ℂ)) by ring]
  by_contra hf
  have hf' : f.map (algebraMap qbar ℂ) ≠ 0 :=
    (Polynomial.map_ne_zero_iff (algebraMap qbar ℂ).injective).2 hf
  refine hf' (Polynomial.eq_zero_of_infinite_isRoot _ ?_)
  refine Set.Infinite.mono ?_ (Set.infinite_range_of_injective
    (f := fun k : ℕ => (2 : ℂ) ^ (k + 1) * (Real.log α : ℂ)) ?_)
  · rintro _ ⟨k, rfl⟩
    simpa [Polynomial.IsRoot, Polynomial.eval_map, Polynomial.aeval_def] using key k
  · intro a b hab
    have h1 := mul_right_cancel₀ hL hab
    have h2 : (2 : ℕ) ^ (a + 1) = 2 ^ (b + 1) := by exact_mod_cast h1
    have := Nat.pow_right_injective (le_refl 2) h2
    omega

/-- **`ℚ̄(log α) ∩ π𝒫 = {0}`** for every real algebraic `α > 0`, `α ≠ 1`. -/
theorem logField_inter_piP (hα : IsAlgebraic ℚ α) (h0 : 0 < α) (h1 : α ≠ 1) {z : ℂ}
    (hz : z ∈ IntermediateField.adjoin qbar {(Real.log α : ℂ)}) (h : piP z) : z = 0 := by
  obtain ⟨p, q, rfl⟩ := (IntermediateField.mem_adjoin_simple_iff qbar z).1 hz
  by_cases hq : Polynomial.aeval (Real.log α : ℂ) q = 0
  · rw [hq, div_zero]
  obtain ⟨y, hy, e⟩ := h
  have hL : (Real.log α : ℂ) ∈ Problem26.KZ.periodRing :=
    Algebra.subset_adjoin ⟨_, ⟨1, LogLevel.isKZRealIn_log hα h0⟩, rfl⟩
  have hqP : Polynomial.aeval (Real.log α : ℂ) q ∈ Problem26.KZ.periodRing := by
    rw [Polynomial.aeval_eq_sum_range]
    exact sum_mem fun i _ => Subalgebra.smul_mem _ (pow_mem hL i) _
  have : p = 0 := eq_zero_of_piP_aeval_log hα h0 h1 p ⟨_, mul_mem hy hqP, by
    rw [div_eq_iff hq] at e; rw [e]; ring⟩
  rw [this]; simp

/-- Every sequence in `ℚ̄(log α)` satisfies the arithmetic hypothesis of Theorem D′. -/
theorem piFree_of_mem_logField (hα : IsAlgebraic ℚ α) (h0 : 0 < α) (h1 : α ≠ 1) {M : ℕ → ℂ}
    (hM : ∀ m, M m ∈ IntermediateField.adjoin qbar {(Real.log α : ℂ)}) :
    PiFree M := by
  intro c hc hpi
  refine logField_inter_piP hα h0 h1 ?_ hpi
  have hle : momField M ≤
      (IntermediateField.adjoin qbar {(Real.log α : ℂ)}).restrictScalars ℚ :=
    IntermediateField.adjoin_le_iff.2 (by rintro _ ⟨m, rfl⟩; exact hM m)
  exact hle hc

/-- The sequence `log 2/(m+1)` satisfies the arithmetic hypothesis of Theorem D′. -/
theorem piFree_log_two :
    PiFree fun m : ℕ => (Real.log 2 : ℂ) / ((m : ℂ) + 1) := by
  refine piFree_of_mem_logField (α := 2) ?_ (by norm_num) (by norm_num) fun m => ?_
  · simpa using isAlgebraic_algebraMap (R := ℚ) (A := ℝ) (2 : ℚ)
  · exact div_mem (IntermediateField.mem_adjoin_simple_self _ _)
      (add_mem (natCast_mem _ m) (one_mem _))

end SemialgMoments.LogField

end
end
