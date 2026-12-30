module

public import SemialgMoments.New.BinomNec

/-!
# Sufficiency: explicit realisations of `π^r (2m choose m)^k` and `π^r C_m^k` for `r ≥ k`
-/

open MeasureTheory Set Filter Topology Real
open OAI.NumberTheory.Transcendence

@[expose] public section
noncomputable section

namespace SemialgMoments

/-- The arcsine-type density `(√y √(1-y))⁻¹` on `(0,1)`. -/
def arcD (y : ℝ) : ℂ := if 0 < y ∧ y < 1 then (((√y * √(1 - y))⁻¹ : ℝ) : ℂ) else 0

/-- The Catalan density `2 √(1-y) / √y` on `(0,1)`. -/
def catD (y : ℝ) : ℂ := if 0 < y ∧ y < 1 then ((2 * √(1 - y) / √y : ℝ) : ℂ) else 0

/-- The Cauchy density `(1+y²)⁻¹`, of mass `π`. -/
def cauD (y : ℝ) : ℂ := (((1 + y ^ 2)⁻¹ : ℝ) : ℂ)

/-- The realising pair: `f = ∏_{i<k} 4 x_i`. -/
def bF (n k : ℕ) (x : Fin n → ℝ) : ℂ := ∏ i : Fin n, if (i : ℕ) < k then ((4 * x i : ℝ) : ℂ) else 1

/-- The realising pair: `g = ∏_{i<k} D(x_i) ∏_{i≥k} (1+x_i²)⁻¹`. -/
def bG (n k : ℕ) (D : ℝ → ℂ) (x : Fin n → ℝ) : ℂ :=
  ∏ i : Fin n, if (i : ℕ) < k then D (x i) else cauD (x i)

theorem sa_arcD {n : ℕ} (i : Fin n) : Geo.SA ∅ (fun x : Fin n → ℝ => arcD (x i)) := by
  unfold arcD; sadef

theorem sa_catD {n : ℕ} (i : Fin n) : Geo.SA ∅ (fun x : Fin n → ℝ => catD (x i)) := by
  unfold catD; sadef

theorem sa_bF (n k : ℕ) : Geo.SA ∅ (bF n k) := by
  unfold bF
  refine Geo.SA.prod fun i _ => ?_
  by_cases h : (i : ℕ) < k
  · simp only [h, ↓reduceIte]; sadef
  · simp only [h, ↓reduceIte]; sadef

theorem sa_bG (n k : ℕ) {D : ℝ → ℂ} (hD : ∀ i : Fin n, Geo.SA ∅ (fun x : Fin n → ℝ => D (x i))) :
    Geo.SA ∅ (bG n k D) := by
  unfold bG
  refine Geo.SA.prod fun i _ => ?_
  by_cases h : (i : ℕ) < k
  · simp only [h, ↓reduceIte]; exact hD i
  · simp only [h, ↓reduceIte]; unfold cauD; sadef

/-! ## One-dimensional integrals -/

theorem one_dim {c b : ℝ} (hc : 0 ≤ c) (hb : 0 < b) {D : ℝ → ℂ}
    (hD : ∀ y, D y = if 0 < y ∧ y < 1 then ((bWt c b y : ℝ) : ℂ) else 0) (m : ℕ) :
    Integrable (fun y : ℝ => ((4 * y : ℝ) : ℂ) ^ m * D y) ∧
      ∫ y : ℝ, ((4 * y : ℝ) : ℂ) ^ m * D y =
        ((c * 4 ^ (m : ℝ) * (Gamma (m + 1 / 2) * Gamma b / Gamma (m + 1 / 2 + b)) : ℝ) : ℂ) := by
  have hs : -(1 / 2 : ℝ) < m := by have := m.cast_nonneg (α := ℝ); linarith
  have heq : (fun y : ℝ => ((4 * y : ℝ) : ℂ) ^ m * D y) =
      (Ioo (0 : ℝ) 1).indicator fun y => ((bWt c b y * clamp4 y ^ (m : ℝ) : ℝ) : ℂ) := by
    funext y
    by_cases hy : y ∈ Ioo (0 : ℝ) 1
    · have hy' : 0 < y ∧ y < 1 := hy
      rw [indicator_of_mem hy, hD, clamp4_of_mem hy, Real.rpow_natCast]
      simp only [hy', and_self, ↓reduceIte]
      push_cast; ring
    · have hy' : ¬(0 < y ∧ y < 1) := hy
      rw [indicator_of_notMem hy, hD]
      simp only [hy', ↓reduceIte, mul_zero]
  have hI := (integrable_bNu_iff hc).1 (integrable_clamp4_rpow hc hb hs)
  rw [heq]
  refine ⟨(integrable_indicator_iff measurableSet_Ioo).2 hI.ofReal, ?_⟩
  rw [integral_indicator measurableSet_Ioo, integral_complex_ofReal,
    ← integral_clamp4_rpow hc hb hs, integral_bNu hc]
  rfl

theorem arcD_eq (y : ℝ) :
    arcD y = if 0 < y ∧ y < 1 then ((bWt 1 (1 / 2) y : ℝ) : ℂ) else 0 := by
  unfold arcD
  split_ifs with h
  · congr 1
    have h1 : 0 < 1 - y := by linarith [h.2]
    rw [bWt, rBeta, one_mul, show (1 / 2 : ℝ) - 1 = -(1 / 2) by norm_num,
      Real.rpow_neg h.1.le, Real.rpow_neg h1.le, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow,
      mul_inv]
  · rfl

theorem catD_eq (y : ℝ) :
    catD y = if 0 < y ∧ y < 1 then ((bWt 2 (3 / 2) y : ℝ) : ℂ) else 0 := by
  unfold catD
  split_ifs with h
  · congr 1
    rw [bWt, rBeta, show (1 / 2 : ℝ) - 1 = -(1 / 2) by norm_num, show (3 / 2 : ℝ) - 1 = 1 / 2 by
      norm_num, Real.rpow_neg h.1.le, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
    ring
  · rfl

theorem cauD_integrable : Integrable cauD :=
  integrable_inv_one_add_sq.ofReal

theorem cauD_integral : ∫ y, cauD y = (Real.pi : ℂ) := by
  simp only [cauD]
  rw [integral_complex_ofReal, integral_univ_inv_one_add_sq]

/-! ## The product -/

theorem bF_pow_mul_bG (n k : ℕ) (D : ℝ → ℂ) (m : ℕ) (x : Fin n → ℝ) :
    bF n k x ^ m * bG n k D x = ∏ i : Fin n,
      (fun (j : ℕ) (y : ℝ) => if j < k then ((4 * y : ℝ) : ℂ) ^ m * D y else cauD y) i (x i) := by
  rw [bF, bG, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases h : (i : ℕ) < k <;> simp [h]

theorem exists_pair {n k : ℕ} (hkn : k ≤ n) {D : ℝ → ℂ}
    (hD : ∀ i : Fin n, Geo.SA ∅ (fun x : Fin n → ℝ => D (x i))) {A : ℕ → ℂ}
    (hA : ∀ m, Integrable (fun y : ℝ => ((4 * y : ℝ) : ℂ) ^ m * D y) ∧
      ∫ y : ℝ, ((4 * y : ℝ) : ℂ) ^ m * D y = A m) :
    ∃ P : SemialgPair, ∀ m, P.moment m = (Real.pi : ℂ) ^ (n - k) * A m ^ k := by
  set ψ : ℕ → ℕ → ℝ → ℂ := fun m j y =>
    if j < k then ((4 * y : ℝ) : ℂ) ^ m * D y else cauD y with hψ
  have hψi : ∀ m j, Integrable (ψ m j) := fun m j => by
    by_cases h : j < k
    · simp only [hψ, h, ↓reduceIte]; exact (hA m).1
    · simp only [hψ, h, ↓reduceIte]; exact cauD_integrable
  have hψI : ∀ m j, ∫ y, ψ m j y = if j < k then A m else (Real.pi : ℂ) := fun m j => by
    by_cases h : j < k
    · simp only [hψ, h, ↓reduceIte]; exact (hA m).2
    · simp only [hψ, h, ↓reduceIte]; exact cauD_integral
  have hfg : ∀ m, (fun x => bF n k x ^ m * bG n k D x) = fun x => ∏ i : Fin n, ψ m i (x i) :=
    fun m => funext fun x => bF_pow_mul_bG n k D m x
  let P : SemialgPair :=
    { r := 1
      N := fun _ => n
      f := fun _ => bF n k
      g := fun _ => bG n k D
      semialg_f := fun _ => semialgFun_iff.2 (sa_bF n k)
      semialg_g := fun _ => semialgFun_iff.2 (sa_bG n k hD)
      integrable := fun _ m => by
        rw [hfg m]
        exact Integrable.fintype_prod (μ := fun _ => volume) (f := fun (i : Fin n) => ψ m i)
          fun i => hψi m i }
  refine ⟨P, fun m => ?_⟩
  simp only [SemialgPair.moment, P, Finset.univ_unique, Finset.sum_singleton]
  rw [hfg m, integral_fintype_prod_volume_eq_prod (f := fun (i : Fin n) => ψ m i)]
  simp only [hψI]
  obtain ⟨d, rfl⟩ : ∃ d, n = k + d := ⟨n - k, by omega⟩
  rw [Fin.prod_univ_eq_prod_range (fun j => if j < k then A m else (Real.pi : ℂ)),
    Finset.prod_range_add, show k + d - k = d by omega]
  have e1 : ∏ j ∈ Finset.range k, (if j < k then A m else (Real.pi : ℂ)) = A m ^ k := by
    rw [Finset.prod_congr rfl (g := fun _ => A m) fun j hj => by simp [Finset.mem_range.1 hj]]
    simp
  have e2 : ∏ j ∈ Finset.range d, (if k + j < k then A m else (Real.pi : ℂ)) =
      (Real.pi : ℂ) ^ d := by
    rw [Finset.prod_congr rfl (g := fun _ => (Real.pi : ℂ)) fun j _ => by simp]
    simp
  rw [e1, e2, mul_comm]

/-- **Sufficiency for binomial powers.** -/
theorem binom_pow_moment {r k : ℕ} (hkr : k ≤ r) :
    ∃ P : SemialgPair, ∀ m : ℕ, P.moment m = (Real.pi : ℂ) ^ r * (((2 * m).choose m : ℕ) : ℂ) ^ k := by
  obtain ⟨P, hP⟩ := exists_pair hkr sa_arcD (A := fun m => (Real.pi : ℂ) * ((2 * m).choose m : ℕ))
    fun m => by
      obtain ⟨h1, h2⟩ := one_dim zero_le_one (by norm_num : (0 : ℝ) < 1 / 2) arcD_eq m
      refine ⟨h1, ?_⟩
      rw [h2, binom_gamma]; push_cast; ring
  refine ⟨P, fun m => ?_⟩
  rw [hP, mul_pow, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hkr]

/-- **Sufficiency for Catalan powers.** -/
theorem catalan_pow_moment {r k : ℕ} (hkr : k ≤ r) :
    ∃ P : SemialgPair, ∀ m : ℕ, P.moment m = (Real.pi : ℂ) ^ r * ((catalan m : ℕ) : ℂ) ^ k := by
  obtain ⟨P, hP⟩ := exists_pair hkr sa_catD (A := fun m => (Real.pi : ℂ) * (catalan m : ℕ))
    fun m => by
      obtain ⟨h1, h2⟩ := one_dim zero_le_two (by norm_num : (0 : ℝ) < 3 / 2) catD_eq m
      refine ⟨h1, ?_⟩
      rw [h2, catalan_gamma]; push_cast; ring
  refine ⟨P, fun m => ?_⟩
  rw [hP, mul_pow, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hkr]

/-! ## The characterisations -/

/-- **Binomial powers.** For `k ≥ 1`, `π^r (2m choose m)^k` is the moment sequence of a
semialgebraic pair iff `r ≥ k`. -/
theorem binom_pow_moment_iff {r k : ℕ} (hk : 1 ≤ k) :
    (∃ P : SemialgPair, ∀ m : ℕ,
      P.moment m = (Real.pi : ℂ) ^ r * (((2 * m).choose m : ℕ) : ℂ) ^ k) ↔ k ≤ r := by
  refine ⟨fun ⟨P, hP⟩ => ?_, binom_pow_moment⟩
  by_contra h
  exact binom_pow_not_moment hk (by omega) P hP

/-- **Catalan powers.** For `k ≥ 1`, `π^r C_m^k` is the moment sequence of a semialgebraic pair
iff `r ≥ k`. -/
theorem catalan_pow_moment_iff {r k : ℕ} (hk : 1 ≤ k) :
    (∃ P : SemialgPair, ∀ m : ℕ,
      P.moment m = (Real.pi : ℂ) ^ r * ((catalan m : ℕ) : ℂ) ^ k) ↔ k ≤ r := by
  refine ⟨fun ⟨P, hP⟩ => ?_, catalan_pow_moment⟩
  by_contra h
  exact catalan_pow_not_moment hk (by omega) P hP

end SemialgMoments

end
