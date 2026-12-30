module

public import SemialgMoments.New.Conseq2

/-!
# Constant terms with the weight `z²` (for the stadium caps)

For `P = z^{-r} A(z)`, the generating function `Σ_m CT(z² P^m) t^m` is algebraic over `ℂ(t)`
(`ct_two_isAlgebraic`).  The proof follows `ct_identity` (`New/LaurentCT.lean`): with the
factorisation `z^r - t A(z) = U(z) V(z)`, only the factor `N = z^{-r} U(z)` contributes to the
coefficient of `z^{-2}`, and the coefficients of `U` are algebraic (`coeff_isAlgebraic`).
-/

@[expose] public section
noncomputable section

namespace SemialgMoments.Laurent

open PowerSeries LaurentPolynomial

local notation "L" => LaurentPolynomial ℂ
local notation "Ω" => AlgebraicClosure (LaurentSeries ℂ)

/-- Every coefficient of the monic factor `U` of `z^r - t A(z)` is algebraic over `ℂ[t]`. -/
theorem coeff_isAlgebraic {r : ℕ} {A : Polynomial ℂ} {U : Polynomial ℂ⟦X⟧} (hU : U.Monic)
    (hUW : U ∣ kernelPoly r A) (k : ℕ) : IsAlgebraic (Polynomial ℂ) (U.coeff k) := by
  let _ : Algebra (Polynomial ℂ) Ω := (ιΩ.comp (algebraMap (Polynomial ℂ) ℂ⟦X⟧)).toAlgebra
  let ιA : ℂ⟦X⟧ →ₐ[Polynomial ℂ] Ω := { ιΩ with commutes' := fun _ => rfl }
  refine (isAlgebraic_algHom_iff ιA ιΩ_injective).1 ?_
  set T := Subalgebra.algebraicClosure (Polynomial ℂ) Ω
  have hroot : ∀ x ∈ (U.map ιΩ).roots, x ∈ T := fun x hx => by
    refine ⟨kernelPoly₀ r A, kernelPoly₀_ne_zero r A, ?_⟩
    have h1 := eval_eq_zero_of_dvd ιΩ hUW hx
    rw [← map_kernelPoly₀, Polynomial.map_map, Polynomial.eval_map] at h1
    rw [Polynomial.aeval_def]; exact h1
  change ιΩ (U.coeff k) ∈ T
  rw [← Polynomial.coeff_map]
  have hm : (U.map ιΩ).Monic := hU.map ιΩ
  by_cases hk : k ≤ (U.map ιΩ).natDegree
  · rw [Polynomial.coeff_eq_esymm_roots_of_splits (IsAlgClosed.splits _) hk, hm.leadingCoeff,
      one_mul]
    refine mul_mem (pow_mem (neg_mem (one_mem _)) _) ?_
    rw [Multiset.esymm]
    refine Subalgebra.multiset_sum_mem _ fun y hy => ?_
    obtain ⟨s, hs, rfl⟩ := Multiset.mem_map.1 hy
    exact Subalgebra.multiset_prod_mem _ fun x hx =>
      hroot x (Multiset.mem_of_le (Multiset.mem_powersetCard.1 hs).1 hx)
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (not_le.1 hk)]
    exact zero_mem _

/-- The `j`-th coefficient (in `z`) of a power series in `t` with polynomial coefficients. -/
def cj (j : ℕ) (y : PowerSeries (Polynomial ℂ)) : ℂ⟦X⟧ := mk fun n => (coeff n y).coeff j

theorem cj_mul (j : ℕ) (y w : PowerSeries (Polynomial ℂ)) :
    cj j (y * w) = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal j, cj p.1 y * cj p.2 w := by
  ext n
  simp only [cj, coeff_mk, coeff_mul, map_sum, Polynomial.finsetSum_coeff, Polynomial.coeff_mul]
  rw [Finset.sum_comm]

theorem cj_one (j : ℕ) : cj j 1 = if j = 0 then 1 else 0 := by
  ext n
  simp only [cj, coeff_mk, coeff_one]
  split_ifs <;> simp_all [Polynomial.coeff_one]

theorem cj_derivative (j : ℕ) (y : PowerSeries (Polynomial ℂ)) :
    cj j (d⁄dX y) = d⁄dX (cj j y) := by
  ext n
  simp only [cj, coeff_mk, coeff_derivative]
  rw [show ((n : Polynomial ℂ) + 1) = Polynomial.C ((n : ℂ) + 1) by simp, Polynomial.coeff_mul_C]

theorem cj_swap (j : ℕ) (p : Polynomial ℂ⟦X⟧) : cj j (swap p) = p.coeff j := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, Polynomial.coeff_add, ← hp, ← hq]
    ext n; simp [cj]
  | monomial n a =>
    ext m
    simp only [cj, coeff_mk, swap, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial,
      ← map_pow, coeff_mul_C, coeff_map, Polynomial.coeff_monomial]
    rw [Polynomial.coeff_C_mul_X_pow]
    by_cases h : n = j
    · subst h; simp
    · simp [h, Ne.symm h]

theorem ct_T_two_ιp (y : PowerSeries (Polynomial ℂ)) : ct (PowerSeries.C (T 2) * ιp y) = 0 := by
  ext n
  rw [coeff_ct, coeff_C_mul, ιp, coeff_map,
    show (T 2 : L) = Polynomial.toLaurent (Polynomial.X ^ 2) by simp, ← map_mul, ct_toLaurent,
    Polynomial.coeff_X_pow_mul']
  simp

theorem T_two_mul_invL_coeff (p : Polynomial ℂ) : (T 2 * invL p).coeff 0 = p.coeff 2 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, mul_add, Polynomial.coeff_add, ← hp, ← hq]; rfl
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, invL, Polynomial.coe_eval₂RingHom,
      Polynomial.eval₂_C, Polynomial.eval₂_X, T_pow, mul_left_comm, ← T_add, ct_C_mul_T,
      Polynomial.coeff_C_mul_X_pow]
    by_cases h : n = 2
    · subst h; simp
    · have h1 : (2 : ℤ) + -(n : ℤ) ≠ 0 := by omega
      simp [h1, Ne.symm h]

theorem ct_T_two_ιm (y : PowerSeries (Polynomial ℂ)) :
    ct (PowerSeries.C (T 2) * ιm y) = cj 2 y := by
  ext n
  rw [coeff_ct, coeff_C_mul, ιm, coeff_map, T_two_mul_invL_coeff]
  simp [cj]

/-- **The weighted identity.** -/
theorem ct_two_identity (r : ℕ) (A : Polynomial ℂ) (U V : Polynomial ℂ⟦X⟧)
    (hUd : U.natDegree = r) (hUc : U.map (constantCoeff (R := ℂ)) = Polynomial.X ^ r)
    (hF : kernelPoly r A = U * V) (hV : V.map (constantCoeff (R := ℂ)) = 1) :
    (mk fun m => (T 2 * (T (-(r : ℤ)) * Polynomial.toLaurent A) ^ (m + 1)).coeff 0) =
      -cj 2 (d⁄dX (swap (Polynomial.reflect r U)) *
        invOfUnit (swap (Polynomial.reflect r U)) 1) := by
  set P : L := T (-(r : ℤ)) * Polynomial.toLaurent A
  set Φ : PowerSeries L := 1 - X * PowerSeries.C P
  set sR := swap (Polynomial.reflect r U)
  set sV := swap V
  set N := ιm sR
  set Vt := ιp sV
  have hTT : PowerSeries.C (T (-(r : ℤ))) * PowerSeries.C (T (r : ℤ)) = (1 : PowerSeries L) := by
    rw [← map_mul, ← T_add]; simp
  have hΦ : Φ = N * Vt := by
    have h1 := congrArg (fun F => PowerSeries.C (T (-(r : ℤ))) * Ψ F) hF
    rw [Ψ_kernelPoly, ← mul_assoc, hTT, one_mul, map_mul Ψ U V, ← mul_assoc, Ψ_reflect r U hUd.le,
      Ψ_eq] at h1
    exact h1
  have hcR : constantCoeff sR = ((1 : (Polynomial ℂ)ˣ) : Polynomial ℂ) := by
    rw [constantCoeff_swap, ← Polynomial.reflect_map, hUc, Polynomial.reflect_monomial,
      Polynomial.revAt_le le_rfl, Nat.sub_self, pow_zero, Units.val_one]
  have hcV : constantCoeff sV = ((1 : (Polynomial ℂ)ˣ) : Polynomial ℂ) := by
    rw [constantCoeff_swap, hV, Units.val_one]
  set iR := invOfUnit sR 1
  set iV := invOfUnit sV 1
  have hR1 : sR * iR = 1 := mul_invOfUnit _ _ hcR
  have hV1 : sV * iV = 1 := mul_invOfUnit _ _ hcV
  have hN1 : N * ιm iR = 1 := by rw [← map_mul, hR1, map_one]
  have hVt1 : Vt * ιp iV = 1 := by rw [← map_mul, hV1, map_one]
  have hY : mk (fun m => P ^ m) = ιm iR * ιp iV := by
    have h1 : Φ * mk (fun m => P ^ m) = 1 := one_sub_mul_mk P
    have h2 : Φ * (ιm iR * ιp iV) = 1 := by
      rw [hΦ]; linear_combination (Vt * ιp iV) * hN1 + hVt1
    calc mk (fun m => P ^ m) = (Φ * (ιm iR * ιp iV)) * mk (fun m => P ^ m) := by rw [h2, one_mul]
      _ = (ιm iR * ιp iV) * (Φ * mk (fun m => P ^ m)) := by ring
      _ = ιm iR * ιp iV := by rw [h1, mul_one]
  have hD : d⁄dX Φ = -PowerSeries.C P := by
    simp [Φ, Derivation.leibniz]
  have hDΦ : d⁄dX Φ = N * d⁄dX Vt + Vt * d⁄dX N := by
    rw [hΦ, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  have key : -(PowerSeries.C P * mk (fun m => P ^ m)) =
      d⁄dX N * ιm iR + d⁄dX Vt * ιp iV := by
    rw [← neg_mul, ← hD, hDΦ, hY]
    linear_combination (d⁄dX Vt * ιp iV) * hN1 + (d⁄dX N * ιm iR) * hVt1
  have h1 : ct (PowerSeries.C (T 2) * (PowerSeries.C P * mk (fun m => P ^ m))) =
      mk fun m => (T 2 * P ^ (m + 1)).coeff 0 := by
    ext n; rw [coeff_ct, coeff_C_mul, coeff_C_mul, coeff_mk, coeff_mk, pow_succ']
  have h2 : ct (PowerSeries.C (T 2) * (d⁄dX N * ιm iR)) = cj 2 (d⁄dX sR * iR) := by
    rw [show d⁄dX N = ιm (d⁄dX sR) from derivative_map _ _, ← map_mul, ct_T_two_ιm]
  have h3 : ct (PowerSeries.C (T 2) * (d⁄dX Vt * ιp iV)) = 0 := by
    rw [show d⁄dX Vt = ιp (d⁄dX sV) from derivative_map _ _, ← map_mul, ct_T_two_ιp]
  have h5 := congrArg (fun F => ct (PowerSeries.C (T 2) * F)) key
  simp only [mul_neg, map_neg, mul_add, map_add, h1, h2, h3, add_zero] at h5
  rw [← h5, neg_neg]

local notation "𝒜" => Subalgebra.algebraicClosure (Polynomial ℂ) ℂ⟦X⟧

theorem cj_inv_mem {y : PowerSeries (Polynomial ℂ)} (hy : ∀ j, cj j y ∈ 𝒜) (hy0 : cj 0 y = 1)
    {w : PowerSeries (Polynomial ℂ)} (hw : y * w = 1) (j : ℕ) : cj j w ∈ 𝒜 := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    have h := congrArg (cj j) hw
    rw [cj_mul, cj_one, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ', Nat.sub_zero, hy0, one_mul] at h
    rw [eq_sub_of_add_eq' h]
    refine sub_mem (by split_ifs <;> simp) (sum_mem fun k hk => mul_mem (hy _) (ih _ ?_))
    rw [Finset.mem_range] at hk
    omega

/-- **`Σ_m CT(z² P^m) t^m` is algebraic** for `P = z^{-r} A(z)`. -/
theorem ct_two_isAlgebraic (r : ℕ) (A : Polynomial ℂ) :
    IsAlgebraic (Polynomial ℂ)
      (mk fun m => (T 2 * (T (-(r : ℤ)) * Polynomial.toLaurent A) ^ m).coeff 0) := by
  obtain ⟨U, V, hU, hUd, hUc, hF, hV⟩ := exists_factor r A
  have hid := ct_two_identity r A U V hUd hUc hF hV
  set sR := swap (Polynomial.reflect r U)
  have hcR : constantCoeff sR = ((1 : (Polynomial ℂ)ˣ) : Polynomial ℂ) := by
    rw [constantCoeff_swap, ← Polynomial.reflect_map, hUc, Polynomial.reflect_monomial,
      Polynomial.revAt_le le_rfl, Nat.sub_self, pow_zero, Units.val_one]
  have hsR : ∀ j, cj j sR ∈ 𝒜 := fun j => by
    rw [cj_swap, Polynomial.coeff_reflect]
    exact coeff_isAlgebraic hU ⟨V, hF⟩ _
  have hsR0 : cj 0 sR = 1 := by
    rw [cj_swap, Polynomial.coeff_reflect, Polynomial.revAt_le (Nat.zero_le _), Nat.sub_zero,
      ← hUd, hU.coeff_natDegree]
  have hiR := cj_inv_mem hsR hsR0 (mul_invOfUnit _ _ hcR)
  have hdsR : ∀ j, cj j (d⁄dX sR) ∈ 𝒜 := fun j => by
    rw [cj_derivative]; exact PS.alg_derivative (hsR j)
  have h2 : cj 2 (d⁄dX sR * invOfUnit sR 1) ∈ 𝒜 := by
    rw [cj_mul]; exact sum_mem fun p _ => mul_mem (hdsR _) (hiR _)
  have hsplit : (mk fun m => (T 2 * (T (-(r : ℤ)) * Polynomial.toLaurent A) ^ m).coeff 0) =
      X * mk fun m => (T 2 * (T (-(r : ℤ)) * Polynomial.toLaurent A) ^ (m + 1)).coeff 0 := by
    ext n
    rcases n with _ | n
    · simp
    · rw [coeff_succ_X_mul, coeff_mk, coeff_mk]
  rw [hsplit, hid]
  exact (PS.alg_X ℂ).mul (neg_mem h2)

end SemialgMoments.Laurent

end
