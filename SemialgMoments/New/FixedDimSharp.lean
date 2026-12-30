module

public import SemialgMoments.New.BridgeTwo
public import SemialgMoments.New.ConseqBase
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Survey Claim 10.4 (fixed dimension): the first row cannot be lowered

For every `n ≥ 0` there is a one-term semialgebraic pair in exactly `n + 1` real variables whose
transform is `H(s) = π^{n+1}/s`: take

`f(x) = (x₀ - i)/(x₀ + i)`,  `g(x) = ∏_i 1/(1 + x_i²)`  on `ℝ^{n+1}`.

The observable is the Cayley transform of the first coordinate, so `∫ f^m g = 0` for `m ≥ 1`
(the integrand is an exact derivative in `x₀`) and `∫ g = π^{n+1}`.  The pair has no atoms.

Consequences, all unconditional:

* `sharpPair_moment`, `sharpPair_momentStar`, `sharpPair_algebraicGerm`: the pair.
* `exists_pair_pi_pow`: `π^k/s` is realised with `k` variables (the upper bound in the survey's
  remark after "Why neither bound can be lowered").
* `fixedDimension_first_row_sharp`: in `FixedDimensionStatement` the space `π𝒮_{n-1}` cannot be
  replaced by `π𝒮_{n-2}` for any `n ≥ 1`; equivalently, the hypothesis `IsPolyData` cannot be
  dropped from `FixedDimensionPolyStatement`.
* `fixedDimension_dim_guard`: the hypothesis "at most `n` variables" cannot be dropped from
  `FixedDimensionStatement`: with `n + 1` variables the conclusion for `n` fails.
* `fixedDimension_pi_pow_exact`: conditional on Claim 10.4, `π^k/s` needs exactly `k` variables.
-/

@[expose] public section
noncomputable section

namespace SemialgMoments

open MeasureTheory Problem26 Filter Topology
open OAI.NumberTheory.Transcendence

/-! ## The Cayley transform on the line -/

/-- The Cayley transform `x ↦ (x - i)/(x + i)` of the real line onto the unit circle. -/
def cayley (x : ℝ) : ℂ := ((x : ℂ) - Complex.I) / ((x : ℂ) + Complex.I)

/-- The Cauchy density `1/(1 + x²)`, complex valued. -/
def lor (x : ℝ) : ℂ := (((1 + x ^ 2)⁻¹ : ℝ) : ℂ)

theorem ofReal_add_I_ne_zero (x : ℝ) : (x : ℂ) + Complex.I ≠ 0 := by
  intro h
  have := congrArg Complex.im h
  simp at this

theorem ofReal_sub_I_ne_zero (x : ℝ) : (x : ℂ) - Complex.I ≠ 0 := by
  intro h
  have := congrArg Complex.im h
  simp at this

theorem normSq_ofReal_add_I (x : ℝ) : Complex.normSq ((x : ℂ) + Complex.I) = 1 + x ^ 2 := by
  simp [Complex.normSq_apply]; ring

theorem norm_cayley (x : ℝ) : ‖cayley x‖ = 1 := by
  have h1 : ‖(x : ℂ) - Complex.I‖ = ‖(x : ℂ) + Complex.I‖ := by
    rw [← Complex.norm_conj ((x : ℂ) + Complex.I)]
    simp [sub_eq_add_neg]
  rw [cayley, norm_div, h1, div_self]
  exact norm_ne_zero_iff.2 (ofReal_add_I_ne_zero x)

theorem cayley_injective : Function.Injective cayley := by
  intro x y h
  have hx := ofReal_add_I_ne_zero x
  have hy := ofReal_add_I_ne_zero y
  rw [cayley, cayley, div_eq_div_iff hx hy] at h
  have h2 : (2 * Complex.I) * (x : ℂ) = (2 * Complex.I) * (y : ℂ) := by linear_combination h
  have h3 : (x : ℂ) = y := mul_left_cancel₀ (by simp) h2
  exact_mod_cast h3

theorem lor_eq (x : ℝ) : lor x = (((x : ℂ) - Complex.I) * ((x : ℂ) + Complex.I))⁻¹ := by
  rw [lor]
  push_cast
  congr 1
  ring_nf
  rw [Complex.I_sq]
  ring

theorem continuous_cayley : Continuous cayley := by
  unfold cayley
  exact (Complex.continuous_ofReal.sub continuous_const).div
    (Complex.continuous_ofReal.add continuous_const) ofReal_add_I_ne_zero

theorem integrable_lor : Integrable lor := by
  have := integrable_inv_one_add_sq
  exact this.ofReal

theorem integral_lor : ∫ x, lor x = (Real.pi : ℂ) := by
  have h : ∫ x : ℝ, lor x = ((∫ x : ℝ, (1 + x ^ 2)⁻¹ : ℝ) : ℂ) := integral_ofReal
  rw [h, integral_univ_inv_one_add_sq]

theorem hasDerivAt_cayley (x : ℝ) :
    HasDerivAt cayley (2 * Complex.I / ((x : ℂ) + Complex.I) ^ 2) x := by
  have hx := ofReal_add_I_ne_zero x
  have h1 : HasDerivAt (fun y : ℝ => (y : ℂ) - Complex.I) 1 x :=
    (Complex.ofRealCLM.hasDerivAt (x := x)).sub_const _
  have h2 : HasDerivAt (fun y : ℝ => (y : ℂ) + Complex.I) 1 x :=
    (Complex.ofRealCLM.hasDerivAt (x := x)).add_const _
  have h3 := h1.div h2 hx
  refine h3.congr_deriv ?_
  field_simp
  ring

theorem tendsto_cayley_atTop : Tendsto cayley atTop (𝓝 1) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hb : ∀ᶠ x : ℝ in atTop, ‖cayley x - 1‖ ≤ 2 * x⁻¹ := by
    filter_upwards [eventually_gt_atTop 0] with x hx
    have hne := ofReal_add_I_ne_zero x
    have h1 : cayley x - 1 = -(2 * Complex.I) / ((x : ℂ) + Complex.I) := by
      rw [cayley]; field_simp; ring
    have h2 : x ≤ ‖(x : ℂ) + Complex.I‖ := by
      have := Complex.abs_re_le_norm ((x : ℂ) + Complex.I)
      simp at this
      exact (le_abs_self x).trans this
    rw [h1, norm_div, norm_neg, norm_mul, Complex.norm_I, mul_one, Complex.norm_two,
      div_eq_mul_inv]
    gcongr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) hb ?_
  simpa using (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul 2

theorem tendsto_cayley_atBot : Tendsto cayley atBot (𝓝 1) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hb : ∀ᶠ x : ℝ in atBot, ‖cayley x - 1‖ ≤ 2 * (-x)⁻¹ := by
    filter_upwards [eventually_lt_atBot 0] with x hx
    have hne := ofReal_add_I_ne_zero x
    have h1 : cayley x - 1 = -(2 * Complex.I) / ((x : ℂ) + Complex.I) := by
      rw [cayley]; field_simp; ring
    have h2 : -x ≤ ‖(x : ℂ) + Complex.I‖ := by
      have := Complex.abs_re_le_norm ((x : ℂ) + Complex.I)
      simp at this
      exact (neg_le_abs x).trans this
    rw [h1, norm_div, norm_neg, norm_mul, Complex.norm_I, mul_one, Complex.norm_two,
      div_eq_mul_inv]
    have hx' : 0 < -x := by linarith
    gcongr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) hb ?_
  have : Tendsto (fun x : ℝ => (-x)⁻¹) atBot (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_neg_atBot_atTop
  simpa using this.const_mul 2

theorem integrable_cayley_pow_mul_lor (m : ℕ) : Integrable (fun x => cayley x ^ m * lor x) :=
  integrable_pow_mul (R := 1) continuous_cayley.measurable (fun x => (norm_cayley x).le)
    integrable_lor m

/-- `∫ ((x-i)/(x+i))^m dx/(1+x²) = 0` for `m ≥ 1`: the integrand is the derivative of
`((x-i)/(x+i))^m / (2im)`, which has the same limit at both ends. -/
theorem integral_cayley_pow_mul_lor {m : ℕ} (hm : m ≠ 0) :
    ∫ x, cayley x ^ m * lor x = 0 := by
  have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm
  have hd : ∀ x : ℝ, HasDerivAt (fun y => cayley y ^ m)
      ((2 * Complex.I * m) * (cayley x ^ m * lor x)) x := by
    intro x
    have h := (hasDerivAt_cayley x).pow m
    refine h.congr_deriv ?_
    have hx := ofReal_add_I_ne_zero x
    have hx' := ofReal_sub_I_ne_zero x
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    have hc : cayley x * (((x : ℂ) - Complex.I) * ((x : ℂ) + Complex.I))⁻¹
        = 1 / ((x : ℂ) + Complex.I) ^ 2 := by
      rw [cayley]; field_simp
    rw [lor_eq, Nat.add_sub_cancel, pow_succ (cayley x) k, mul_assoc (cayley x ^ k), hc]
    push_cast
    ring
  have hint : Integrable (fun x : ℝ => (2 * Complex.I * m) * (cayley x ^ m * lor x)) :=
    (integrable_cayley_pow_mul_lor m).const_mul _
  have h := integral_of_hasDerivAt_of_tendsto hd hint
    ((tendsto_cayley_atBot.pow m)) ((tendsto_cayley_atTop.pow m))
  rw [integral_const_mul, one_pow, sub_self] at h
  rcases mul_eq_zero.1 h with h0 | h0
  · exact absurd h0 (by simp [hm'])
  · exact h0

/-! ## The pair in `n + 1` variables -/

/-- The observable: the Cayley transform of the first coordinate. -/
def sharpF (n : ℕ) : (Fin (n + 1) → ℝ) → ℂ := fun x => cayley (x 0)

/-- The density: the product Cauchy density. -/
def sharpG (n : ℕ) : (Fin (n + 1) → ℝ) → ℂ := fun x => ∏ i, lor (x i)

theorem nice_sharp (n : ℕ) : Nice (sharpF n) (sharpG n) 1 where
  sa_f := by
    have hI : Geo.SA ∅ (fun _ : Fin (n + 1) → ℝ => Complex.I) := sa_qbar
      (mem_algebraicClosure_iff.mpr (Complex.isIntegral_I ℚ).isAlgebraic)
    unfold sharpF cayley
    sadef
  sa_g := by
    unfold sharpG lor
    sadef
  bd := fun x => (norm_cayley _).le
  int_g := Integrable.fintype_prod (f := fun (_ : Fin (n + 1)) => lor) fun _ => integrable_lor

theorem mom_sharp (n m : ℕ) :
    mom (sharpF n) (sharpG n) m = if m = 0 then (Real.pi : ℂ) ^ (n + 1) else 0 := by
  have h1 : ∀ x : Fin (n + 1) → ℝ, sharpF n x ^ m * sharpG n x
      = ∏ i, (fun (i : Fin (n + 1)) (t : ℝ) =>
          if i = 0 then cayley t ^ m * lor t else lor t) i (x i) := by
    intro x
    rw [Fin.prod_univ_succ, sharpF, sharpG, Fin.prod_univ_succ]
    simp [Fin.succ_ne_zero, mul_assoc]
  have h2 := integral_fintype_prod_volume_eq_prod (𝕜 := ℂ) (E := fun _ : Fin (n + 1) => ℝ)
    (fun (i : Fin (n + 1)) (t : ℝ) => if i = 0 then cayley t ^ m * lor t else lor t)
  rw [mom, show (fun x => sharpF n x ^ m * sharpG n x) = fun x : Fin (n + 1) → ℝ =>
      ∏ i, (fun (i : Fin (n + 1)) (t : ℝ) =>
          if i = 0 then cayley t ^ m * lor t else lor t) i (x i) from funext h1,
    h2, Fin.prod_univ_succ]
  simp only [ite_true, Fin.succ_ne_zero, ite_false, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, integral_lor]
  by_cases hm : m = 0
  · subst hm
    simp [integral_lor, pow_succ, mul_comm]
  · simp [integral_cayley_pow_mul_lor hm, hm]

/-- **A pair in `n + 1` variables with transform `π^{n+1}/s`.** -/
def sharpPair (n : ℕ) : SemialgPair := (nice_sharp n).pair

theorem sharpPair_N (n : ℕ) (i : Fin (sharpPair n).r) : (sharpPair n).N i = n + 1 := rfl

theorem sharpPair_moment (n m : ℕ) :
    (sharpPair n).moment m = if m = 0 then (Real.pi : ℂ) ^ (n + 1) else 0 := by
  rw [sharpPair, Nice.pair_moment, mom_sharp]

theorem sharpPair_mass (n : ℕ) (a : ℂ) : (sharpPair n).mass {a} = 0 := by
  rw [sharpPair, Nice.pair_mass]
  refine setIntegral_measure_zero _ ?_
  by_cases h : ∃ t : ℝ, cayley t = a
  · obtain ⟨t, rfl⟩ := h
    have hsub : sharpF n ⁻¹' {cayley t} ⊆ {x : Fin (n + 1) → ℝ | x 0 = t} := by
      intro x hx
      exact cayley_injective hx
    refine measure_mono_null hsub ?_
    rw [volume_pi]
    exact Measure.pi_hyperplane (fun _ : Fin (n + 1) => (volume : Measure ℝ)) 0 t
  · have : sharpF n ⁻¹' {a} = ∅ := by
      ext x
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
      exact fun hx => h ⟨x 0, hx⟩
    rw [this, measure_empty]

theorem sharpPair_momentStar (n m : ℕ) :
    (sharpPair n).momentStar m = if m = 0 then (Real.pi : ℂ) ^ (n + 1) else 0 := by
  rw [momentStar_of_atomfree (sharpPair_mass n), sharpPair_moment]

theorem sharpPair_algebraicGerm (n : ℕ) : (sharpPair n).AlgebraicGerm := by
  have h : PowerSeries.mk (sharpPair n).moment
      = PowerSeries.C (algebraMap ℂ ℂ ((Real.pi : ℂ) ^ (n + 1))) := by
    ext m
    rw [PowerSeries.coeff_mk, sharpPair_moment, PowerSeries.coeff_C]
    rfl
  rw [SemialgPair.AlgebraicGerm, h]
  exact PS.alg_C ℂ _

/-! ## Consequences for Claim 10.4 -/

/-- **`π^k/s` is realised in `k` variables** (`k ≥ 1`), by a pair without atoms. -/
theorem exists_pair_pi_pow {k : ℕ} (hk : 1 ≤ k) :
    ∃ P : SemialgPair, (∀ i, P.N i = k) ∧ P.AlgebraicGerm ∧ (∀ a, P.mass {a} = 0) ∧
      ∀ m, P.momentStar m = if m = 0 then (Real.pi : ℂ) ^ k else 0 := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  exact ⟨sharpPair n, sharpPair_N n, sharpPair_algebraicGerm n, sharpPair_mass n,
    sharpPair_momentStar n⟩

/-- **The first row of Claim 10.4 cannot be lowered.**  For every `n ≥ 1` there is a pair in `n`
variables with algebraic (indeed rational) transform for which the conclusion of the *second*
row fails: `M*_0 = π^n` is non-zero when `n = 1`, and is not in `π𝒮_{n-2}` when `n ≥ 2`.  So
`π𝒮_{n-1}` is best possible in `FixedDimensionStatement`, and the hypothesis `IsPolyData` cannot
be dropped from `FixedDimensionPolyStatement`. -/
theorem fixedDimension_first_row_sharp {n : ℕ} (hn : 1 ≤ n) :
    ∃ P : SemialgPair, (∀ i, P.N i ≤ n) ∧ P.AlgebraicGerm ∧
      (∃ y ∈ saSpan (n - 1), P.momentStar 0 = (Real.pi : ℂ) * y) ∧
      ¬ ((n = 1 → P.momentStar 0 = 0) ∧
        (2 ≤ n → ∃ y ∈ saSpan (n - 2), P.momentStar 0 = (Real.pi : ℂ) * y)) := by
  obtain ⟨d, rfl⟩ : ∃ d, n = d + 1 := ⟨n - 1, by omega⟩
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have h0 : (sharpPair d).momentStar 0 = (Real.pi : ℂ) ^ (d + 1) := by
    simp [sharpPair_momentStar]
  refine ⟨sharpPair d, fun i => (sharpPair_N d i).le, sharpPair_algebraicGerm d, ?_, ?_⟩
  · refine ⟨(Real.pi : ℂ) ^ d, ?_, by rw [h0, pow_succ']⟩
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · rw [pow_zero]
      exact Submodule.subset_span ⟨1, ⟨0, le_rfl, fun _ => 1, by sadef, by
        have : IsFiniteMeasure (volume : Measure (Fin 0 → ℝ)) := by
          rw [volume_pi, Measure.pi_of_empty]; infer_instance
        exact integrable_const _, by
        rw [volume_pi, Measure.pi_of_empty, integral_dirac]⟩, by simp⟩
    · exact (pi_pow_mem_saSpan_iff hd).2 (by omega)
  · rintro ⟨h1, h2⟩
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · have := h1 rfl
      rw [h0] at this
      exact pow_ne_zero _ hπ this
    · obtain ⟨y, hy, he⟩ := h2 (by omega)
      rw [h0, pow_succ'] at he
      have hy' : y = (Real.pi : ℂ) ^ d := (mul_left_cancel₀ hπ he).symm
      rw [hy'] at hy
      have := (pi_pow_mem_saSpan_iff hd).1 hy
      omega

/-- **The dimension hypothesis of Claim 10.4 cannot be dropped.**  For every `n ≥ 1` there is a
pair with algebraic transform, in `n + 1` variables, for which `M*_0 ∉ π𝒮_{n-1}`. -/
theorem fixedDimension_dim_guard {n : ℕ} (hn : 1 ≤ n) :
    ∃ P : SemialgPair, (∀ i, P.N i ≤ n + 1) ∧ P.AlgebraicGerm ∧
      ¬ ∃ y ∈ saSpan (n - 1), P.momentStar 0 = (Real.pi : ℂ) * y := by
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  refine ⟨sharpPair n, fun i => (sharpPair_N n i).le, sharpPair_algebraicGerm n, ?_⟩
  rintro ⟨y, hy, he⟩
  simp only [sharpPair_momentStar, ite_true, pow_succ'] at he
  have hy' : y = (Real.pi : ℂ) ^ n := (mul_left_cancel₀ hπ he).symm
  rw [hy'] at hy
  have := (pi_pow_mem_saSpan_iff hn).1 hy
  omega

/-- **Conditional on Claim 10.4, `π^k/s` needs exactly `k` variables** (survey §10, the remark
after "Why neither bound can be lowered", first half).  The realisation in `k` variables is
unconditional (`exists_pair_pi_pow`); only the lower bound uses the claim. -/
theorem fixedDimension_pi_pow_exact (h : FixedDimensionStatement) {n k : ℕ} (hn : 1 ≤ n)
    (hk : 1 ≤ k) :
    (∃ P : SemialgPair, (∀ i, P.N i ≤ n) ∧ P.AlgebraicGerm ∧
      P.momentStar 0 = (Real.pi : ℂ) ^ k) ↔ k ≤ n := by
  constructor
  · rintro ⟨P, hN, halg, h0⟩
    exact fixedDimension_pi_pow_bound h hn hk P hN halg h0
  · intro hkn
    obtain ⟨P, hN, halg, -, hm⟩ := exists_pair_pi_pow hk
    exact ⟨P, fun i => (hN i).le.trans hkn, halg, by simp [hm 0]⟩

end SemialgMoments

end
end
