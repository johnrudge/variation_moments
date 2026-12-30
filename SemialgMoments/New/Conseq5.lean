module

public import SemialgMoments.New.ConseqBase
public import Mathlib.RingTheory.LaurentSeries

/-!
# Proposition 5: linear independence of moment generating functions modulo algebraic functions

`prop5`: if `Σ_i A_i(t) G_i(t)` with polynomials `A_i` of degree `≤ D` is algebraic, where `G_i` are
the moment generating functions of non-constant polynomials on polytope unions (of any dimensions),
then it is a polynomial of degree `< D`. `prop5_rational`: the version for `R_i ∈ ℂ(t)`.
-/

open MeasureTheory Set Filter Problem26
open scoped RatFunc

@[expose] public section
noncomputable section

namespace SemialgMoments

/-- The moment generating function `G(t) = Σ_m (∫_A f^m h) t^m`. -/
def momSeries {n : ℕ} (A : Set (Fin n → ℝ)) (f h : MvPolynomial (Fin n) ℂ) : PowerSeries ℂ :=
  PowerSeries.mk fun m => ∫ x in A, evR f x ^ m * evR h x

/-- The coefficient of `t^(m+D)` in `a(t) G(t)`, for `deg a ≤ D`. -/
theorem coeff_mul_momSeries {n : ℕ} {A : Set (Fin n → ℝ)} (hA : IsPolytopeUnion A)
    (f h : MvPolynomial (Fin n) ℂ) (a : Polynomial ℂ) {D : ℕ} (hD : a.natDegree ≤ D) (m : ℕ) :
    PowerSeries.coeff (m + D) ((a : PowerSeries ℂ) * momSeries A f h) =
      ∫ x in A, evR f x ^ m *
        evR (h * ∑ j ∈ Finset.range (D + 1), MvPolynomial.C (a.coeff j) * f ^ (D - j)) x := by
  have hint : ∀ p : MvPolynomial (Fin n) ℂ, IntegrableOn (evR p) A := fun p =>
    (continuous_evR p).continuousOn.integrableOn_compact hA.isCompact
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    ← Finset.sum_subset (Finset.range_mono (show D + 1 ≤ (m + D).succ by omega)) fun j _ hj => by
      rw [Polynomial.coeff_coe, Polynomial.coeff_eq_zero_of_natDegree_lt, zero_mul]
      simp only [Finset.mem_range] at hj; omega]
  have h1 : ∀ x, evR f x ^ m *
      evR (h * ∑ j ∈ Finset.range (D + 1), MvPolynomial.C (a.coeff j) * f ^ (D - j)) x =
      ∑ j ∈ Finset.range (D + 1), a.coeff j * evR (f ^ (m + D - j) * h) x := fun x => by
    simp only [evR, map_mul, map_sum, map_pow, MvPolynomial.eval_C, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have : m + D - j = m + (D - j) := by have := Finset.mem_range.1 hj; omega
    rw [this, pow_add]; ring
  simp_rw [h1]
  rw [integral_finsetSum _ fun j _ => (hint _).const_mul _]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_const_mul, Polynomial.coeff_coe, momSeries, PowerSeries.coeff_mk]
  simp only [evR, map_mul, map_pow]

/-- **Proposition 5**, with the degree statement. Let `f_i` be non-constant polynomials on finite
unions of polytopes `A_i ⊆ ℝ^{n_i}`, let `h_i` be polynomials and `a_i ∈ ℂ[t]` of degree `≤ D`. If
`Σ_i a_i(t) G_i(t)` is algebraic over `ℂ(t)`, then it is a polynomial of degree `< D`
(so it is `0` if `D = 0`). -/
theorem prop5 {r : ℕ} {n : Fin r → ℕ} {A : ∀ i, Set (Fin (n i) → ℝ)}
    (hA : ∀ i, IsPolytopeUnion (A i)) (f h : ∀ i, MvPolynomial (Fin (n i)) ℂ)
    (hf : ∀ i c, f i ≠ MvPolynomial.C c) (a : Fin r → Polynomial ℂ) {D : ℕ}
    (hD : ∀ i, (a i).natDegree ≤ D)
    (halg : IsAlgebraic (Polynomial ℂ) (∑ i, (a i : PowerSeries ℂ) * momSeries (A i) (f i) (h i))) :
    ∃ p : Polynomial ℂ, p.degree < D ∧
      ∑ i, (a i : PowerSeries ℂ) * momSeries (A i) (f i) (h i) = p := by
  set F := ∑ i, (a i : PowerSeries ℂ) * momSeries (A i) (f i) (h i)
  have h1 := alg_ii_family hA f (fun i => h i * ∑ j ∈ Finset.range (D + 1),
    MvPolynomial.C ((a i).coeff j) * f i ^ (D - j)) hf
  have h2 : ∀ m : ℕ, ∑ i, ∫ x in A i, evR (f i) x ^ m * evR (h i * ∑ j ∈ Finset.range (D + 1),
      MvPolynomial.C ((a i).coeff j) * f i ^ (D - j)) x = PowerSeries.coeff (m + D) F := fun m => by
    simp only [F, map_sum]
    exact Finset.sum_congr rfl fun i _ => (coeff_mul_momSeries (hA i) _ _ _ (hD i) m).symm
  simp_rw [h2] at h1
  have h3 := PowerSeries.eq_X_pow_mul_shift_add_trunc D F
  have h4 : ∀ m, PowerSeries.coeff (m + D) F = 0 := by
    by_contra hcon
    push Not at hcon
    refine h1 hcon (PS.alg_of_mul (φ := PowerSeries.X ^ D) (pow_ne_zero _ PowerSeries.X_ne_zero)
      ((PS.alg_X ℂ).pow D) ?_)
    rw [show PowerSeries.X ^ D * PowerSeries.mk (fun m => PowerSeries.coeff (m + D) F) =
      F - (PowerSeries.trunc D F : PowerSeries ℂ) from eq_sub_of_add_eq h3.symm]
    exact halg.sub (PS.alg_coe _)
  refine ⟨PowerSeries.trunc D F, PowerSeries.degree_trunc_lt _ _, ?_⟩
  ext m
  rw [Polynomial.coeff_coe, PowerSeries.coeff_trunc]
  split_ifs with hm
  · rfl
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (not_lt.1 hm); exact h4 k

open scoped LaurentSeries in
/-- **Proposition 5** for rational functions `R_i ∈ ℂ(t)` (in the field of Laurent series): if
`Σ_i R_i G_i` is algebraic over `ℂ(t)`, then it is rational. More precisely, if `Q ≠ 0` is a common
denominator, `Q R_i = a_i ∈ ℂ[t]` with `deg a_i ≤ D`, then `Q Σ_i R_i G_i` is a polynomial of degree
`< D`. -/
theorem prop5_rational {r : ℕ} {n : Fin r → ℕ} {A : ∀ i, Set (Fin (n i) → ℝ)}
    (hA : ∀ i, IsPolytopeUnion (A i)) (f h : ∀ i, MvPolynomial (Fin (n i)) ℂ)
    (hf : ∀ i c, f i ≠ MvPolynomial.C c) (R : Fin r → RatFunc ℂ)
    (halg : IsAlgebraic (RatFunc ℂ)
      (∑ i, (R i : ℂ⸨X⸩) * (momSeries (A i) (f i) (h i) : ℂ⸨X⸩))) :
    (∃ ρ : RatFunc ℂ, ∑ i, (R i : ℂ⸨X⸩) * (momSeries (A i) (f i) (h i) : ℂ⸨X⸩) = ρ) ∧
    ∀ (Q : Polynomial ℂ) (a : Fin r → Polynomial ℂ) (D : ℕ), Q ≠ 0 →
      (∀ i, algebraMap (Polynomial ℂ) (RatFunc ℂ) Q * R i = algebraMap _ _ (a i)) →
      (∀ i, (a i).natDegree ≤ D) → ∃ p : Polynomial ℂ, p.degree < D ∧
        ∑ i, (R i : ℂ⸨X⸩) * (momSeries (A i) (f i) (h i) : ℂ⸨X⸩) =
          ((algebraMap _ _ p / algebraMap _ _ Q : RatFunc ℂ) : ℂ⸨X⸩) := by
  have key : ∀ (Q : Polynomial ℂ) (a : Fin r → Polynomial ℂ) (D : ℕ), Q ≠ 0 →
      (∀ i, algebraMap (Polynomial ℂ) (RatFunc ℂ) Q * R i = algebraMap _ _ (a i)) →
      (∀ i, (a i).natDegree ≤ D) → ∃ p : Polynomial ℂ, p.degree < D ∧
        ∑ i, (R i : ℂ⸨X⸩) * (momSeries (A i) (f i) (h i) : ℂ⸨X⸩) =
          ((algebraMap _ _ p / algebraMap _ _ Q : RatFunc ℂ) : ℂ⸨X⸩) := by
    intro Q a D hQ ha hD
    have hcoe : ∀ p : Polynomial ℂ, ((p : PowerSeries ℂ) : ℂ⸨X⸩) =
        algebraMap (RatFunc ℂ) ℂ⸨X⸩ (algebraMap _ _ p) := fun p => RatFunc.coe_coe p
    have hQ' : algebraMap (RatFunc ℂ) ℂ⸨X⸩ (algebraMap _ _ Q) ≠ 0 := by
      rw [Ne, map_eq_zero_iff _ (algebraMap (RatFunc ℂ) ℂ⸨X⸩).injective]
      exact RatFunc.algebraMap_ne_zero hQ
    have h1 : ((∑ i, (a i : PowerSeries ℂ) * momSeries (A i) (f i) (h i) : PowerSeries ℂ) : ℂ⸨X⸩) =
        algebraMap (RatFunc ℂ) ℂ⸨X⸩ (algebraMap _ _ Q) *
          ∑ i, (R i : ℂ⸨X⸩) * (momSeries (A i) (f i) (h i) : ℂ⸨X⸩) := by
      rw [map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul, hcoe, ← ha, map_mul, mul_assoc]
    have h2 : IsAlgebraic (Polynomial ℂ) (∑ i, (a i : PowerSeries ℂ) * momSeries (A i) (f i) (h i)) := by
      rw [← isAlgebraic_algebraMap_iff (A := ℂ⸨X⸩) HahnSeries.ofPowerSeries_injective,
        IsFractionRing.isAlgebraic_iff (Polynomial ℂ) (RatFunc ℂ) ℂ⸨X⸩]
      refine Eq.subst (motive := IsAlgebraic (RatFunc ℂ)) h1.symm ?_
      exact (isAlgebraic_algebraMap _).mul halg
    obtain ⟨p, hp, h3⟩ := prop5 hA f h hf a hD h2
    refine ⟨p, hp, ?_⟩
    rw [h3, hcoe] at h1
    rw [map_div₀, h1, mul_div_cancel_left₀ _ hQ']
  refine ⟨?_, key⟩
  classical
  obtain ⟨Q, hQ⟩ := IsLocalization.exist_integer_multiples_of_finset
    (nonZeroDivisors (Polynomial ℂ)) (Finset.univ.image R)
  choose a ha using fun i => hQ (R i) (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  obtain ⟨p, -, h⟩ := key Q a (Finset.univ.sup fun i => (a i).natDegree)
    (nonZeroDivisors.coe_ne_zero Q) (fun i => by rw [ha, Algebra.smul_def])
    fun i => Finset.le_sup (f := fun i => (a i).natDegree) (Finset.mem_univ i)
  exact ⟨_, h⟩

end SemialgMoments

end
