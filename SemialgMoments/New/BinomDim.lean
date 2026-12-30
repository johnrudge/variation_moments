module

public import SemialgMoments.New.BinomSuff
public import SemialgMoments.New.ArithVarDefs

/-!
# Corollary `binom` of the variation manuscript, in terms of presentations

For `X_m = C(2m,m)` or the Catalan number `C(2m,m)/(m+1)`, and `k ≥ 1`:

1. if `r < k`, `π^r X_m^k` has no presentation in any number of variables: `mdim = ⊤`
   (`binom_mdim_top`, `catalan_mdim_top`);
2. if `r ≥ k`, `mdim(π^r X_m^k) ≤ r` (`binom_mdim_le`, `catalan_mdim_le`).

Part (1) restates `binom_pow_not_moment` (`New/BinomNec.lean`, via `mellin_period`).  The upper
bound in (2) is the explicit pair of `New/BinomSuff.lean`, whose number of variables is tracked
here (`exists_pair_dim`).

The lower bound `mdim(π^r X_m^k) ≥ r` in (2) needs Theorem C (the leading Mellin coefficient lies
in `𝒮_{n-k}`), since `mellin_period` gives only membership in the period ring.  It is in
`New/BinomLevel.lean`, conditional on `DensHyp` and `MassHyp`.
-/

open MeasureTheory Set Filter Topology Real
open OAI.NumberTheory.Transcendence

@[expose] public section
noncomputable section

namespace SemialgMoments

/-- `exists_pair` of `New/BinomSuff.lean`, recording that the pair has `n` variables. -/
theorem exists_pair_dim {n k : ℕ} (hkn : k ≤ n) {D : ℝ → ℂ}
    (hD : ∀ i : Fin n, Geo.SA ∅ (fun x : Fin n → ℝ => D (x i))) {A : ℕ → ℂ}
    (hA : ∀ m, Integrable (fun y : ℝ => ((4 * y : ℝ) : ℂ) ^ m * D y) ∧
      ∫ y : ℝ, ((4 * y : ℝ) : ℂ) ^ m * D y = A m) :
    ∃ P : SemialgPair, (∀ i, P.N i ≤ n) ∧
      ∀ m, P.moment m = (Real.pi : ℂ) ^ (n - k) * A m ^ k := by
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
  refine ⟨P, fun _ => le_rfl, fun m => ?_⟩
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

/-- The explicit pair for `π^r C(2m,m)^k` has `r` variables. -/
theorem binom_pow_pres {r k : ℕ} (hkr : k ≤ r) :
    ArithVar.HasPres r (fun m => (Real.pi : ℂ) ^ r * (((2 * m).choose m : ℕ) : ℂ) ^ k) := by
  obtain ⟨P, hN, hP⟩ := exists_pair_dim hkr sa_arcD
    (A := fun m => (Real.pi : ℂ) * ((2 * m).choose m : ℕ)) fun m => by
      obtain ⟨h1, h2⟩ := one_dim zero_le_one (by norm_num : (0 : ℝ) < 1 / 2) arcD_eq m
      refine ⟨h1, ?_⟩
      rw [h2, binom_gamma]; push_cast; ring
  refine ⟨P, hN, fun m => ?_⟩
  rw [hP, mul_pow, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hkr]

/-- The explicit pair for `π^r C_m^k` has `r` variables. -/
theorem catalan_pow_pres {r k : ℕ} (hkr : k ≤ r) :
    ArithVar.HasPres r (fun m => (Real.pi : ℂ) ^ r * ((catalan m : ℕ) : ℂ) ^ k) := by
  obtain ⟨P, hN, hP⟩ := exists_pair_dim hkr sa_catD
    (A := fun m => (Real.pi : ℂ) * (catalan m : ℕ)) fun m => by
      obtain ⟨h1, h2⟩ := one_dim zero_le_two (by norm_num : (0 : ℝ) < 3 / 2) catD_eq m
      refine ⟨h1, ?_⟩
      rw [h2, catalan_gamma]; push_cast; ring
  refine ⟨P, hN, fun m => ?_⟩
  rw [hP, mul_pow, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hkr]

/-- **Corollary `binom`(2), upper bound.** -/
theorem binom_mdim_le {r k : ℕ} (hkr : k ≤ r) :
    ArithVar.mdim (fun m => (Real.pi : ℂ) ^ r * (((2 * m).choose m : ℕ) : ℂ) ^ k) ≤ r :=
  iInf₂_le r (binom_pow_pres hkr)

theorem catalan_mdim_le {r k : ℕ} (hkr : k ≤ r) :
    ArithVar.mdim (fun m => (Real.pi : ℂ) ^ r * ((catalan m : ℕ) : ℂ) ^ k) ≤ r :=
  iInf₂_le r (catalan_pow_pres hkr)

/-- **Corollary `binom`(1).**  For `r < k`, `π^r C(2m,m)^k` has no presentation. -/
theorem binom_mdim_top {r k : ℕ} (hk : 1 ≤ k) (hrk : r < k) :
    ArithVar.mdim (fun m => (Real.pi : ℂ) ^ r * (((2 * m).choose m : ℕ) : ℂ) ^ k) = ⊤ := by
  refine le_antisymm le_top (le_iInf₂ fun n hn => ?_)
  obtain ⟨P, -, hP⟩ := hn
  exact absurd hP (binom_pow_not_moment hk hrk P)

theorem catalan_mdim_top {r k : ℕ} (hk : 1 ≤ k) (hrk : r < k) :
    ArithVar.mdim (fun m => (Real.pi : ℂ) ^ r * ((catalan m : ℕ) : ℂ) ^ k) = ⊤ := by
  refine le_antisymm le_top (le_iInf₂ fun n hn => ?_)
  obtain ⟨P, -, hP⟩ := hn
  exact absurd hP (catalan_pow_not_moment hk hrk P)

end SemialgMoments
