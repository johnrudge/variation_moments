module

public import SemialgMoments.Shifts.Compose
public import SemialgMoments.ThmE.Concrete
public import Mathlib.Topology.Algebra.MvPolynomial
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.RingTheory.PowerSeries.NoZeroDivisors

/-!
# The substitution `t ↦ t/(1+bt)` on formal power series

`gB b = t/(1+bt)`. The substitutions compose like translations (`gB_comp`), the derivative of
`gB b` is `(1+bt)^{-2}` (`derivative_gB`), and the moment series satisfy
`G_{f,h}(t/(1+bt)) = (1+bt) G_{f-b,h}(t)` (`momentSeries_subst_gB`).
-/

@[expose] public section
noncomputable section

open PowerSeries
open scoped PowerSeries
open SemialgMoments.ThmE.Concrete

namespace SemialgMoments.Shifts

local notation "𝒟" => PowerSeries.derivative (R := ℂ)

/-- The series `t/(1+bt)`. -/
def gB (b : ℂ) : ℂ⟦X⟧ := PowerSeries.mk fun n => if n = 0 then 0 else (-b) ^ (n - 1)

/-- The series `1 + bt`. -/
abbrev lB (b : ℂ) : ℂ⟦X⟧ := 1 + C b * X

theorem constantCoeff_gB (b : ℂ) : constantCoeff (gB b) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, gB, coeff_mk]; simp

theorem hasSubst_gB (b : ℂ) : HasSubst (gB b) :=
  HasSubst.of_constantCoeff_zero' (constantCoeff_gB b)

theorem lB_ne_zero (b : ℂ) : lB b ≠ 0 := by
  intro h
  have := congrArg (coeff 0) h
  simp at this

theorem gB_mul (b : ℂ) : gB b * lB b = X := by
  ext n
  rw [mul_add, mul_one, map_add, show gB b * (C b * X) = C b * (X * gB b) by ring, coeff_C_mul]
  rcases n with _ | _ | n
  · simp [gB]
  · rw [coeff_succ_X_mul]; simp [gB, coeff_X]
  · rw [coeff_succ_X_mul]
    simp only [gB, coeff_mk, coeff_X]
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, add_tsub_cancel_right,
      Nat.add_one_sub_one]
    rw [ite_eq_right (by omega), pow_succ]
    ring

theorem eq_gB {b : ℂ} {q : ℂ⟦X⟧} (h : q * lB b = X) : q = gB b :=
  mul_right_cancel₀ (lB_ne_zero b) (h.trans (gB_mul b).symm)

theorem subst_C' {a : ℂ⟦X⟧} (c : ℂ) : (C c : ℂ⟦X⟧).subst a = C c := by
  rw [subst_C]; rfl

theorem subst_lB (b b' : ℂ) : (lB b').subst (gB b) = 1 + C b' * gB b := by
  have ha := hasSubst_gB b
  rw [subst_add ha, subst_mul ha, subst_X ha, subst_C', ← map_one (C (R := ℂ)), subst_C']

/-- The substitutions compose like translations. -/
theorem gB_comp (b b' : ℂ) : (gB b').subst (gB b) = gB (b + b') := by
  have ha := hasSubst_gB b
  apply eq_gB
  have h1 : (gB b' * lB b').subst (gB b) = (X : ℂ⟦X⟧).subst (gB b) := by rw [gB_mul]
  rw [subst_mul ha, subst_X ha, subst_lB] at h1
  calc (gB b').subst (gB b) * lB (b + b')
      = (gB b').subst (gB b) * (1 + C b' * gB b) * lB b := by
        rw [mul_assoc]; congr 1
        rw [add_mul, one_mul, mul_assoc, gB_mul]; simp only [lB, map_add]; ring
    _ = X := by rw [h1, gB_mul]

theorem gB_zero : gB 0 = X := (eq_gB (b := 0) (by simp)).symm

theorem derivative_lB (b : ℂ) : 𝒟 (lB b) = C b := by
  rw [lB, map_add, Derivation.map_one_eq_zero, Derivation.leibniz, derivative_C, derivative_X,
    smul_zero, add_zero, smul_eq_mul, mul_one, zero_add]

theorem derivative_gB (b : ℂ) : 𝒟 (gB b) * lB b ^ 2 = 1 := by
  have h := congrArg 𝒟 (gB_mul b)
  rw [Derivation.leibniz, derivative_X, derivative_lB, smul_eq_mul, smul_eq_mul] at h
  calc 𝒟 (gB b) * lB b ^ 2 = (gB b * C b + lB b * 𝒟 (gB b)) * lB b - C b * (gB b * lB b)
        := by ring
    _ = 1 := by rw [h, gB_mul]; simp only [lB]; ring

/-- The chain rule for `gB`. -/
theorem derivative_subst_gB (b : ℂ) (F : ℂ⟦X⟧) :
    (𝒟 F).subst (gB b) = lB b ^ 2 * 𝒟 (F.subst (gB b)) := by
  rw [derivative_subst (hasSubst_gB b), mul_comm (lB b ^ 2), mul_assoc, derivative_gB, mul_one]

/-! ### Geometric series -/

/-- `1/(1-ct)`. -/
def geo (c : ℂ) : ℂ⟦X⟧ := PowerSeries.mk fun m => c ^ m

theorem geo_mul (c : ℂ) : geo c * (1 - C c * X) = 1 := by
  ext n
  rw [mul_sub, mul_one, map_sub, show geo c * (C c * X) = C c * (X * geo c) by ring, coeff_C_mul]
  rcases n with _ | n
  · simp [geo]
  · rw [coeff_succ_X_mul]; simp [geo, coeff_one, pow_succ]; ring

theorem geo_subst (b c : ℂ) : (geo c).subst (gB b) = lB b * geo (c - b) := by
  have ha := hasSubst_gB b
  have h1 : (geo c * (1 - C c * X)).subst (gB b) = (1 : ℂ⟦X⟧).subst (gB b) := by rw [geo_mul]
  rw [subst_mul ha, subst_sub ha, subst_mul ha, subst_X ha, subst_C', ← map_one (C (R := ℂ)),
    subst_C', map_one] at h1
  have hu : (1 - C (c - b) * X : ℂ⟦X⟧) ≠ 0 := by
    intro h; have := congrArg (coeff 0) h; simp at this
  refine mul_right_cancel₀ hu ?_
  calc (geo c).subst (gB b) * (1 - C (c - b) * X)
      = (geo c).subst (gB b) * (1 - C c * gB b) * lB b := by
        rw [mul_assoc]; congr 1
        rw [sub_mul, one_mul, mul_assoc, gB_mul, map_sub]; ring
    _ = lB b * (geo (c - b) * (1 - C (c - b) * X)) := by rw [h1, geo_mul]; ring
    _ = _ := by ring

theorem coeff_geo_subst (b c : ℂ) (m : ℕ) :
    ∑ k ∈ Finset.range (m + 1), c ^ k * coeff m (gB b ^ k) =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal m, coeff p.1 (lB b) * (c - b) ^ p.2 := by
  have h := congrArg (coeff m) (geo_subst b c)
  rw [coeff_subst_eq (constantCoeff_gB b), coeff_mul] at h
  simpa [geo] using h

/-! ### The moment identity -/

theorem momentSeries_subst_gB (n : ℕ) (f h : MvPolynomial (Fin n) ℂ) (b : ℂ) :
    (momentSeries n f h).subst (gB b) = lB b * momentSeries n (f - MvPolynomial.C b) h := by
  ext m
  rw [coeff_subst_eq (constantCoeff_gB b), coeff_mul]
  simp only [momentSeries, coeff_mk, cubeMoment]
  set F : (Fin n → ℝ) → ℂ := fun x => MvPolynomial.eval (fun i => (x i : ℂ)) f
  set H : (Fin n → ℝ) → ℂ := fun x => MvPolynomial.eval (fun i => (x i : ℂ)) h
  have hF : Continuous F := (MvPolynomial.continuous_eval f).comp (by fun_prop)
  have hH : Continuous H := (MvPolynomial.continuous_eval h).comp (by fun_prop)
  have hsub : ∀ x : Fin n → ℝ,
      MvPolynomial.eval (fun i => (x i : ℂ)) (f - MvPolynomial.C b) = F x - b := by
    intro x; simp [F]
  simp_rw [hsub]
  have hint : ∀ (k : ℕ) (a : ℂ) (G : (Fin n → ℝ) → ℂ), Continuous G →
      MeasureTheory.IntegrableOn (fun x => a * (G x ^ k * H x)) (Set.Icc 0 1) := by
    intro k a G hG
    exact ContinuousOn.integrableOn_compact isCompact_Icc (by fun_prop)
  calc ∑ k ∈ Finset.range (m + 1), (∫ x in Set.Icc (0 : Fin n → ℝ) 1, F x ^ k * H x) *
        coeff m (gB b ^ k)
      = ∫ x in Set.Icc (0 : Fin n → ℝ) 1, ∑ k ∈ Finset.range (m + 1),
          coeff m (gB b ^ k) * (F x ^ k * H x) := by
        rw [MeasureTheory.integral_finsetSum _ fun k _ => hint k _ F hF]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [MeasureTheory.integral_const_mul, mul_comm]
    _ = ∫ x in Set.Icc (0 : Fin n → ℝ) 1, ∑ p ∈ Finset.HasAntidiagonal.antidiagonal m,
          coeff p.1 (lB b) * ((F x - b) ^ p.2 * H x) := by
        congr 1; funext x
        have := coeff_geo_subst b (F x) m
        calc ∑ k ∈ Finset.range (m + 1), coeff m (gB b ^ k) * (F x ^ k * H x)
            = (∑ k ∈ Finset.range (m + 1), F x ^ k * coeff m (gB b ^ k)) * H x := by
              rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ => by ring
          _ = _ := by
              rw [this, Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ => by ring
    _ = _ := by
        rw [MeasureTheory.integral_finsetSum]
        · refine Finset.sum_congr rfl fun p _ => ?_
          rw [MeasureTheory.integral_const_mul]
        · intro p _
          exact hint p.2 (coeff p.1 (lB b)) (fun x => F x - b) (hF.sub continuous_const)

end SemialgMoments.Shifts

end
