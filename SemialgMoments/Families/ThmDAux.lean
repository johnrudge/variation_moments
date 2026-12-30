module

public import SemialgMoments.Families.ThmDRay
public import SemialgMoments.Families.DiffDesc
public import SemialgMoments.Families.ThmDUniq
public import SemialgMoments.New.RationalRecurrence

/-!
# Auxiliary results for Theorem D

* `exists_clear_qbar`: clearing the denominators of an operator with coefficients in `ℚ̄(t)`.
* `clear_opApp`: the cleared operator applied to an element of the Nilsson ring.
* `rep_sumPoly`, `rayRep_sumPoly`: germs of `∑ p_k ∂^k w` at the base point and down the ray.
* `opsT_poly`, `eq_poly_of_linRec`: a germ whose Taylor coefficients satisfy a linear recurrence
  is a rational function.
-/

@[expose] public section
noncomputable section

open Filter Topology Set Metric Complex Polynomial Finset
open scoped Classical

namespace SemialgMoments.ThmE.Analytic

open SemialgMoments.Monodromy SemialgMoments.DiffWr SemialgMoments.ArithVar
  SemialgMoments.RatRec Problem26

/-! ### Polynomials with algebraic coefficients -/

/-- A polynomial with algebraic coefficients. -/
def QPoly (p : ℂ[X]) : Prop := ∀ i, p.coeff i ∈ KZ.Qbar

theorem QPoly.mul {p q : ℂ[X]} (hp : QPoly p) (hq : QPoly q) : QPoly (p * q) := fun i => by
  rw [coeff_mul]; exact sum_mem fun x _ => mul_mem (hp _) (hq _)

theorem QPoly.add {p q : ℂ[X]} (hp : QPoly p) (hq : QPoly q) : QPoly (p + q) := fun i => by
  rw [coeff_add]; exact add_mem (hp i) (hq i)

theorem QPoly.C {c : ℂ} (hc : c ∈ KZ.Qbar) : QPoly (Polynomial.C c) := fun i => by
  rw [coeff_C]; split_ifs
  · exact hc
  · exact zero_mem _

theorem QPoly.zero : QPoly 0 := fun i => by rw [coeff_zero]; exact zero_mem _

theorem QPoly.one : QPoly 1 := fun i => by
  rw [coeff_one]; split_ifs
  · exact one_mem _
  · exact zero_mem _

theorem QPoly.prod {ι : Type*} (s : Finset ι) (f : ι → ℂ[X]) (h : ∀ i ∈ s, QPoly (f i)) :
    QPoly (∏ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact QPoly.one
  | insert a s ha ih =>
    rw [prod_insert ha]
    exact (h a (mem_insert_self _ _)).mul (ih fun i hi => h i (mem_insert_of_mem hi))

local notation "alg" => algebraMap ℂ[X] (RatFunc ℂ)

/-- **Clearing denominators with algebraic coefficients.** -/
theorem exists_clear_qbar (P : (RatFunc ℂ)[X])
    (h : ∀ n, ∃ p q : ℂ[X], q ≠ 0 ∧ QPoly p ∧ QPoly q ∧ P.coeff n = alg p / alg q) :
    ∃ (r : ℂ[X]) (pp : ℕ → ℂ[X]), r ≠ 0 ∧ QPoly r ∧ (∀ n, QPoly (pp n)) ∧
      ∀ n, alg r * P.coeff n = alg (pp n) := by
  choose p q hq hp hq' hpq using h
  set N := P.natDegree
  have hqF : ∀ j, alg (q j) ≠ 0 := fun j =>
    (map_ne_zero_iff _ (IsFractionRing.injective ℂ[X] (RatFunc ℂ))).2 (hq j)
  refine ⟨∏ j ∈ range (N + 1), q j,
    fun n => if n ≤ N then p n * ∏ j ∈ (range (N + 1)).erase n, q j else 0,
    prod_ne_zero_iff.2 fun j _ => hq j, QPoly.prod _ _ fun j _ => hq' j, fun n => ?_, fun n => ?_⟩
  · dsimp only
    split_ifs
    · exact (hp n).mul (QPoly.prod _ _ fun j _ => hq' j)
    · exact QPoly.zero
  · dsimp only
    split_ifs with hn
    · rw [hpq n, show ∏ j ∈ range (N + 1), q j = q n * ∏ j ∈ (range (N + 1)).erase n, q j from
        (mul_prod_erase _ _ (mem_range.2 (Nat.lt_succ_of_le hn))).symm]
      simp only [map_mul, map_prod]
      have := hqF n
      field_simp
    · rw [coeff_eq_zero_of_natDegree_lt (by omega), mul_zero, map_zero]

/-! ### The cleared operator -/

section Clear

variable {S : Set ℂ} (hS : S.Finite) {τ : ℝ}

local notation "FNτ" => FN (t₀ := (τ : ℂ)) hS
local notation "NRτ" => NR (τ : ℂ) hS
local notation "ιN" => algebraMap NRτ FNτ

theorem clear_opApp (P : (RatFunc ℂ)[X]) (r : ℂ[X]) (pp : ℕ → ℂ[X])
    (hpp : ∀ n, alg r * P.coeff n = alg (pp n)) (w : NRτ) :
    ψ hS (τ := τ) (alg r) * opApp (dfN hS (τ := τ)) (ψ hS (τ := τ)) P (ιN w) =
      ιN (∑ k ∈ range (P.natDegree + 1), polyN hS (pp k) * dN hS k w) := by
  rw [opApp_eq_range, mul_sum, map_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [← mul_assoc, ← map_mul, hpp k, ψ_algebraMap, dF_iter_ι, map_mul]
  rfl

theorem rep_sumPoly (N : ℕ) (pp : ℕ → ℂ[X]) (w : NRτ) {f : ℂ → ℂ}
    (hw : rep (w : O S (τ : ℂ)) =ᶠ[𝓝 (τ : ℂ)] f) :
    rep ((∑ k ∈ range N, polyN hS (pp k) * dN hS k w : NRτ) : O S (τ : ℂ)) =ᶠ[𝓝 (τ : ℂ)]
      fun t => ∑ k ∈ range N, (pp k).eval t * iteratedDeriv k f t := by
  induction N with
  | zero =>
    simp only [range_zero, sum_empty]
    exact rep_zero_NR hS
  | succ N ih =>
    simp only [sum_range_succ]
    have e1 : ((∑ k ∈ range N, polyN hS (pp k) * dN hS k w + polyN hS (pp N) * dN hS N w : NRτ) :
        O S (τ : ℂ)) = ((∑ k ∈ range N, polyN hS (pp k) * dN hS k w : NRτ) : O S (τ : ℂ)) +
        (polyO (pp N) * ((dN hS N w : NRτ) : O S (τ : ℂ))) := rfl
    rw [e1]
    refine (rep_add _ _).trans ?_
    refine (ih.add ((rep_mul _ _).trans ((rep_mk _).mul (rep_dN hS N w hw)))).trans ?_
    exact Eventually.of_forall fun t => rfl

section Ray

variable (hray : RayFree S τ) {t₁ : ℝ} (h1 : 0 < t₁) (h2 : t₁ ≤ τ)
include hray h1 h2

omit hray h1 h2 in
theorem RayRep.of_eq {w : O S (τ : ℂ)} {Φ Φ' : ℂ → ℂ} (h : RayRep t₁ w Φ) (e : ∀ z, Φ z = Φ' z) :
    RayRep t₁ w Φ' := by
  have : Φ = Φ' := funext e
  subst this; exact h

theorem rayRep_dN (w : NRτ) {Φ : ℂ → ℂ} (hw : RayRep t₁ (w : O S (τ : ℂ)) Φ) (k : ℕ) :
    RayRep t₁ ((dN hS k w : NRτ) : O S (τ : ℂ)) (iteratedDeriv k Φ) := by
  induction k with
  | zero => simpa [dN] using hw
  | succ k ih =>
    have e : dN hS (k + 1) w = derivN hS (dN hS k w) := by
      simp only [dN, Function.iterate_succ_apply']
    rw [e, iteratedDeriv_succ]
    exact RayRep.deriv hray h1 h2 ih

theorem rayRep_zero : RayRep t₁ ((0 : NRτ) : O S (τ : ℂ)) (fun _ => 0) :=
  rayRep_of_analytic hray h1 h2 (fun _ _ _ => analyticAt_const) (rep_zero_NR hS)

theorem rayRep_sumPoly (N : ℕ) (pp : ℕ → ℂ[X]) (w : NRτ) {Φ : ℂ → ℂ}
    (hw : RayRep t₁ (w : O S (τ : ℂ)) Φ) :
    RayRep t₁ ((∑ k ∈ range N, polyN hS (pp k) * dN hS k w : NRτ) : O S (τ : ℂ))
      (fun z => ∑ k ∈ range N, (pp k).eval z * iteratedDeriv k Φ z) := by
  induction N with
  | zero => simpa using rayRep_zero hS hray h1 h2
  | succ N ih =>
    simp only [sum_range_succ]
    have e1 : ((∑ k ∈ range N, polyN hS (pp k) * dN hS k w + polyN hS (pp N) * dN hS N w : NRτ) :
        O S (τ : ℂ)) = ((∑ k ∈ range N, polyN hS (pp k) * dN hS k w : NRτ) : O S (τ : ℂ)) +
        (polyO (pp N) * ((dN hS N w : NRτ) : O S (τ : ℂ))) := rfl
    rw [e1]
    exact (ih.add hray h1 h2 ((rayRep_polyO hray h1 h2 (pp N)).mul hray h1 h2
      (rayRep_dN hS hray h1 h2 w hw N))).of_eq fun z => rfl

end Ray

end Clear

/-! ### Rational germs from linear recurrences -/

theorem opsT_poly (p : ℂ[X]) (n : ℕ) : opsT n (fun z => p.eval z) = p.coeff n := by
  have h : ∀ᶠ z in 𝓝 (0 : ℂ), HasSum (fun n => p.coeff n * z ^ n) (p.eval z) :=
    Eventually.of_forall fun z => by
      rw [eval_eq_sum_range]
      exact hasSum_sum_of_ne_finset_zero fun m hm => by
        rw [coeff_eq_zero_of_natDegree_lt (by simpa using hm), zero_mul]
  exact (opsT_of_hasSum h).2 n

/-- **A germ with a recurrent Taylor sequence is rational.** -/
theorem eq_poly_of_linRec {K : ℂ → ℂ} (hK : AnalyticAt ℂ K 0)
    (h : EventualLinRec fun m => opsT m K) :
    ∃ Q P : ℂ[X], Q ≠ 0 ∧ (fun z => Q.eval z * K z) =ᶠ[𝓝 0] fun z => P.eval z := by
  obtain ⟨Q, hQ, N, hN⟩ := h
  set F : ℂ → ℂ := fun z => Q.eval z * K z with hF
  have hFan : AnalyticAt ℂ F 0 := (Q.differentiable.analyticAt 0).mul hK
  have hcoef : ∀ n, N ≤ n → opsT n F = 0 := by
    intro n hn
    rw [hF, opsT_mul (Q.differentiable.analyticAt 0) hK]
    simp only [opsT_poly]
    exact hN n hn
  refine ⟨Q, ∑ n ∈ range N, Polynomial.C (opsT n F) * X ^ n, hQ, ?_⟩
  filter_upwards [opsT_hasSum hFan] with z hz
  have h2 : HasSum (fun n => opsT n F * z ^ n) (∑ n ∈ range N, opsT n F * z ^ n) :=
    hasSum_sum_of_ne_finset_zero fun m hm => by
      rw [hcoef m (by simpa using hm), zero_mul]
  show F z = _
  rw [hz.unique h2]
  simp [eval_finsetSum]

end SemialgMoments.ThmE.Analytic
