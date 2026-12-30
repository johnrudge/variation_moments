module

public import SemialgMoments.New.RationalRecurrence
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Analytic.OfScalars
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Nilsson expansions at `0` on the positive real ray

A small self-contained theory of functions `h : ℝ → ℂ` which, for small `t > 0`, are finite sums

```
h(t) = ∑_{j ≤ d} (log t)^j · t^{-K} · φ_j(t^{1/e}),      φ_j holomorphic at 0.
```

## Definitions

* `taylorCoeff f k` — the `k`-th Taylor coefficient of `f` at `0`.
* `nilssonSum e d K φ t` — the sum above.
* `HasNilsson h e d K φ` — `h` equals `nilssonSum e d K φ` on a right-neighbourhood of `0`,
  with `0 < e` and every `φ j` analytic at `0`.
* `nilCoeff e φ m` — the coefficient of `t^(m-K) (log t)^0`, i.e. the Taylor coefficient of
  `φ 0` of index `e * m`.

## Results

* `HasNilsson.unique` — **uniqueness of the expansion**: two sets of Nilsson data for the same
  function (same `e d K`) have coefficient functions with the same germs at `0`.
* `HasNilsson.add`, `HasNilsson.smul`, `HasNilsson.congr`, `HasNilsson.shift`.
* `nilCoeff_add`, `nilCoeff_smul`, `nilCoeff_congr`, `HasNilsson.nilCoeff_unique`.
* `nilCoeff_of_pole`, `nilCoeff_of_analytic` — if `h(t) = t^{-b} f(t)` with `f` analytic at `0`
  then the log-free integer-exponent coefficients are the Taylor coefficients of `f`, shifted.
* `eventualLinRec_nilCoeff_of_rational` — if `h` is a rational function of `t`, then
  `nilCoeff e φ` satisfies a linear recurrence (`RatRec.EventualLinRec`).
* `hasNilsson_log`, `hasNilsson_sqrt`, `nilCoeff_log` — sanity examples.

The auxiliary predicate `HasTaylor f c` (`f z = ∑ c_n z^n` near `0`) carries the power-series
bookkeeping; `HasTaylor.unique`, `HasTaylor.pow_mul`, `HasTaylor.comp_pow` are the facts used.

Everything here is unconditional.
-/

@[expose] public section
noncomputable section

namespace SemialgMoments.BranchClaim

open Filter Topology Finset SemialgMoments.RatRec

/-! ## A. Taylor coefficients -/

/-- Taylor coefficient at 0. -/
def taylorCoeff (f : ℂ → ℂ) (k : ℕ) : ℂ := iteratedDeriv k f 0 / (k.factorial : ℂ)

/-- `f z = ∑ c_n z^n` for `z` near `0`. -/
def HasTaylor (f : ℂ → ℂ) (c : ℕ → ℂ) : Prop :=
  ∀ᶠ z in 𝓝 (0 : ℂ), HasSum (fun n => z ^ n * c n) (f z)

variable {f g : ℂ → ℂ} {c c' : ℕ → ℂ}

theorem hasTaylor_iff :
    HasTaylor f c ↔ HasFPowerSeriesAt f (FormalMultilinearSeries.ofScalars ℂ c) 0 := by
  rw [hasFPowerSeriesAt_iff]
  simp only [HasTaylor, FormalMultilinearSeries.coeff_ofScalars, zero_add, smul_eq_mul]

theorem HasTaylor.analyticAt (h : HasTaylor f c) : AnalyticAt ℂ f 0 := ⟨_, hasTaylor_iff.1 h⟩

theorem HasTaylor.unique (h : HasTaylor f c) (h' : HasTaylor f c') : c = c' :=
  FormalMultilinearSeries.ofScalars_series_injective ℂ ℂ
    ((hasTaylor_iff.1 h).eq_formalMultilinearSeries (hasTaylor_iff.1 h'))

theorem hasTaylor_of_analyticAt (hf : AnalyticAt ℂ f 0) : HasTaylor f (taylorCoeff f) :=
  hasTaylor_iff.2 hf.hasFPowerSeriesAt

theorem HasTaylor.taylorCoeff_eq (h : HasTaylor f c) (k : ℕ) : taylorCoeff f k = c k :=
  congrFun ((hasTaylor_of_analyticAt h.analyticAt).unique h) k

theorem HasTaylor.congr (h : HasTaylor f c) (hfg : f =ᶠ[𝓝 0] g) : HasTaylor g c := by
  filter_upwards [h, hfg] with z hz hz'
  rwa [← hz']

theorem taylorCoeff_congr (hfg : f =ᶠ[𝓝 0] g) (k : ℕ) : taylorCoeff f k = taylorCoeff g k := by
  unfold taylorCoeff
  rw [hfg.iteratedDeriv_eq]

theorem HasTaylor.add (h : HasTaylor f c) (h' : HasTaylor g c') :
    HasTaylor (fun z => f z + g z) (fun n => c n + c' n) := by
  filter_upwards [h, h'] with z hz hz'
  simpa only [mul_add] using hz.add hz'

theorem HasTaylor.const_mul (a : ℂ) (h : HasTaylor f c) :
    HasTaylor (fun z => a * f z) (fun n => a * c n) := by
  filter_upwards [h] with z hz
  have := hz.mul_left a
  simpa only [mul_left_comm] using this

theorem HasTaylor.sum {ι : Type*} (s : Finset ι) {F : ι → ℂ → ℂ} {C : ι → ℕ → ℂ}
    (h : ∀ i ∈ s, HasTaylor (F i) (C i)) :
    HasTaylor (fun z => ∑ i ∈ s, F i z) (fun n => ∑ i ∈ s, C i n) := by
  have := (eventually_all_finset s).2 h
  filter_upwards [this] with z hz
  simpa only [Finset.mul_sum] using hasSum_sum hz

/-- Taylor coefficients of `z ↦ z^N * f z` are those of `f` shifted by `N`. -/
theorem HasTaylor.pow_mul (N : ℕ) (h : HasTaylor f c) :
    HasTaylor (fun z => z ^ N * f z) (fun k => if N ≤ k then c (k - N) else 0) := by
  filter_upwards [h] with z hz
  have h1 := hz.mul_left (z ^ N)
  have hinj : Function.Injective (fun n : ℕ => n + N) := add_left_injective N
  rw [← hinj.hasSum_iff]
  · convert h1 using 2 with n
    simp only [Function.comp_apply, Nat.le_add_left, ite_true, Nat.add_sub_cancel, pow_add]
    ring
  · intro k hk
    have : ¬ N ≤ k := fun hNk => hk ⟨k - N, by simp only; omega⟩
    simp [this]

/-- Taylor coefficients of `z ↦ f (z^e)`. -/
theorem HasTaylor.comp_pow {e : ℕ} (he : 0 < e) (h : HasTaylor f c) :
    HasTaylor (fun z => f (z ^ e)) (fun k => if e ∣ k then c (k / e) else 0) := by
  have ht : Tendsto (fun z : ℂ => z ^ e) (𝓝 0) (𝓝 0) := by
    have := (continuous_pow e (M := ℂ)).tendsto 0
    simpa [he.ne'] using this
  filter_upwards [ht.eventually h] with z hz
  have hinj : Function.Injective (fun n : ℕ => e * n) :=
    fun a b hab => Nat.eq_of_mul_eq_mul_left he hab
  rw [← hinj.hasSum_iff]
  · convert hz using 2 with n
    simp only [Function.comp_apply, dvd_mul_right, ite_true, Nat.mul_div_cancel_left _ he]
    rw [_root_.pow_mul]
  · intro k hk
    have : ¬ e ∣ k := fun ⟨n, hn⟩ => hk ⟨n, hn.symm⟩
    simp [this]

theorem hasTaylor_polynomial (A : Polynomial ℂ) : HasTaylor (fun z => A.eval z) A.coeff := by
  refine Eventually.of_forall fun z => ?_
  change HasSum _ (A.eval z)
  rw [Polynomial.eval_eq_sum_range]
  have : HasSum (fun n => z ^ n * A.coeff n)
      (∑ n ∈ range (A.natDegree + 1), z ^ n * A.coeff n) :=
    hasSum_sum_of_ne_finset_zero (fun n hn => by
      rw [A.coeff_eq_zero_of_natDegree_lt (by simpa using hn), mul_zero])
  simpa only [mul_comm] using this

/-! ## B. Nilsson expansions -/

/-- Σ_{j ≤ d} (log t)^j · t^{-K} · φ_j(t^{1/e}) -/
def nilssonSum (e d K : ℕ) (φ : Fin (d + 1) → ℂ → ℂ) (t : ℝ) : ℂ :=
  ∑ j : Fin (d + 1),
    ((Real.log t : ℝ) : ℂ) ^ (j : ℕ) * ((t : ℂ) ^ K)⁻¹ * φ j ((t ^ ((e : ℝ)⁻¹) : ℝ) : ℂ)

/-- `h` has, near `0⁺`, the Nilsson expansion with ramification `e`, log-degree ≤ d, pole order
≤ K and coefficient functions `φ_j` holomorphic at 0. -/
structure HasNilsson (h : ℝ → ℂ) (e d K : ℕ) (φ : Fin (d + 1) → ℂ → ℂ) : Prop where
  pos : 0 < e
  analytic : ∀ j, AnalyticAt ℂ (φ j) 0
  eq : ∀ᶠ t in 𝓝[>] (0 : ℝ), h t = nilssonSum e d K φ t

/-- The coefficient of `t^(m-K) (log t)^0`: the Taylor coefficient of `φ 0` of index `e*m`. -/
def nilCoeff (e : ℕ) {d : ℕ} (φ : Fin (d + 1) → ℂ → ℂ) (m : ℕ) : ℂ := taylorCoeff (φ 0) (e * m)

variable {h h' : ℝ → ℂ} {e d K : ℕ} {φ ψ : Fin (d + 1) → ℂ → ℂ}

theorem HasNilsson.congr (H : HasNilsson h e d K φ) (hh : h =ᶠ[𝓝[>] 0] h') :
    HasNilsson h' e d K φ :=
  ⟨H.pos, H.analytic, by filter_upwards [H.eq, hh] with t ht ht'; rw [← ht', ht]⟩

theorem nilssonSum_add (t : ℝ) :
    nilssonSum e d K (φ + ψ) t = nilssonSum e d K φ t + nilssonSum e d K ψ t := by
  simp only [nilssonSum, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem nilssonSum_smul (a : ℂ) (t : ℝ) :
    nilssonSum e d K (a • φ) t = a * nilssonSum e d K φ t := by
  simp only [nilssonSum, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem HasNilsson.add (H : HasNilsson h e d K φ) (H' : HasNilsson h' e d K ψ) :
    HasNilsson (fun t => h t + h' t) e d K (φ + ψ) :=
  ⟨H.pos, fun j => (H.analytic j).add (H'.analytic j), by
    filter_upwards [H.eq, H'.eq] with t ht ht'
    rw [nilssonSum_add, ht, ht']⟩

theorem HasNilsson.smul (a : ℂ) (H : HasNilsson h e d K φ) :
    HasNilsson (fun t => a * h t) e d K (a • φ) :=
  ⟨H.pos, fun j => analyticAt_const.mul (H.analytic j), by
    filter_upwards [H.eq] with t ht
    rw [nilssonSum_smul, ht]⟩

/-! ### Uniqueness -/

theorem tendsto_mul_log_pow (j : ℕ) :
    Tendsto (fun u : ℝ => u * Real.log u ^ j) (𝓝[>] 0) (𝓝 0) := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp only [pow_zero, mul_one]
    exact tendsto_id.mono_left nhdsWithin_le_nhds
  · have hr : (0 : ℝ) < ((j : ℝ))⁻¹ := by positivity
    have := (tendsto_log_mul_rpow_nhdsGT_zero hr).pow j
    rw [zero_pow hj.ne'] at this
    refine this.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with u hu
    have hu0 : (0 : ℝ) < u := hu
    rw [mul_pow, Real.rpow_inv_natCast_pow hu0.le hj.ne', mul_comm]

theorem tendsto_inv_log_pow (k : ℕ) :
    Tendsto (fun u : ℝ => (Real.log u ^ k)⁻¹) (𝓝[>] 0) (𝓝 (if k = 0 then 1 else 0)) := by
  by_cases hk : k = 0
  · subst hk
    simp
  · rw [ite_eq_right hk]
    have h1 : Tendsto (fun u : ℝ => |Real.log u|) (𝓝[>] 0) atTop :=
      tendsto_abs_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
    have h2 := (tendsto_pow_atTop hk).comp h1
    have h3 := tendsto_inv_atTop_zero.comp h2
    rw [tendsto_zero_iff_abs_tendsto_zero]
    refine h3.congr fun u => ?_
    simp [abs_inv, abs_pow]

/-- **The analytic core of uniqueness**: a relation `∑_j (log u)^j χ_j(u) = 0` on a real
right-neighbourhood of `0`, with the `χ_j` analytic at `0`, forces every `χ_j` to vanish near
`0`. -/
theorem eventually_eq_zero_of_log_sum {d : ℕ} {χ : Fin (d + 1) → ℂ → ℂ}
    (hχ : ∀ j, AnalyticAt ℂ (χ j) 0)
    (h0 : ∀ᶠ u in 𝓝[>] (0 : ℝ),
      ∑ j : Fin (d + 1), ((Real.log u : ℝ) : ℂ) ^ (j : ℕ) * χ j (u : ℂ) = 0) :
    ∀ j, ∀ᶠ z in 𝓝 (0 : ℂ), χ j z = 0 := by
  classical
  by_contra hne
  push Not at hne
  have hfac : ∀ j, ∃ (n : ℕ) (g : ℂ → ℂ), ContinuousAt g 0 ∧
      (∀ᶠ z in 𝓝 (0 : ℂ), χ j z = z ^ n * g z) ∧
      ((¬ ∀ᶠ z in 𝓝 (0 : ℂ), χ j z = 0) → g 0 ≠ 0) ∧
      ((∀ᶠ z in 𝓝 (0 : ℂ), χ j z = 0) → ∀ z, g z = 0) := by
    intro j
    by_cases hj : ∀ᶠ z in 𝓝 (0 : ℂ), χ j z = 0
    · exact ⟨0, fun _ => 0, continuousAt_const, by simpa using hj, fun h => absurd hj h,
        fun _ _ => rfl⟩
    · obtain ⟨n, g, hg, hg0, heq⟩ := (hχ j).exists_eventuallyEq_pow_smul_nonzero_iff.2 hj
      exact ⟨n, g, hg.continuousAt, by simpa using heq, fun _ => hg0, fun h => absurd h hj⟩
  choose n g hgc hgeq hgne hgz using hfac
  set S : Finset (Fin (d + 1)) :=
    Finset.univ.filter fun j => ¬ ∀ᶠ z in 𝓝 (0 : ℂ), χ j z = 0 with hS
  have hSne : S.Nonempty := by
    obtain ⟨j, hj⟩ := hne
    exact ⟨j, by simp [hS, hj]⟩
  obtain ⟨J, hJS, hJmin⟩ := S.exists_min_image (fun j => toLex (n j, d - (j : ℕ))) hSne
  have hJ : ¬ ∀ᶠ z in 𝓝 (0 : ℂ), χ J z = 0 := (Finset.mem_filter.1 hJS).2
  have hcoe : Tendsto (fun u : ℝ => (u : ℂ)) (𝓝[>] 0) (𝓝 0) :=
    (Complex.continuous_ofReal.tendsto' 0 0 rfl).mono_left nhdsWithin_le_nhds
  have hpos : ∀ᶠ u in 𝓝[>] (0 : ℝ), 0 < u := self_mem_nhdsWithin
  have hlog : ∀ᶠ u in 𝓝[>] (0 : ℝ), Real.log u ≠ 0 :=
    (Real.tendsto_log_nhdsGT_zero.eventually (eventually_lt_atBot 0)).mono fun _ h => h.ne
  have hall : ∀ᶠ u : ℝ in 𝓝[>] (0 : ℝ), ∀ j, χ j (u : ℂ) = (u : ℂ) ^ n j * g j (u : ℂ) :=
    eventually_all.2 fun j => hcoe.eventually (hgeq j)
  let T : Fin (d + 1) → ℝ → ℂ := fun j u =>
    ((Real.log u : ℝ) : ℂ) ^ (j : ℕ) * ((u : ℂ) ^ n j * g j (u : ℂ)) /
      (((Real.log u : ℝ) : ℂ) ^ (J : ℕ) * (u : ℂ) ^ n J)
  have hsum0 : ∀ᶠ u in 𝓝[>] (0 : ℝ), ∑ j, T j u = 0 := by
    filter_upwards [h0, hall] with u hu hall
    have : ∑ j, T j u = (∑ j : Fin (d + 1), ((Real.log u : ℝ) : ℂ) ^ (j : ℕ) * χ j (u : ℂ)) /
        (((Real.log u : ℝ) : ℂ) ^ (J : ℕ) * (u : ℂ) ^ n J) := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun j _ => by rw [hall j]
    rw [this, hu, zero_div]
  have hcast : ∀ (F : ℝ → ℝ) (a : ℝ), Tendsto F (𝓝[>] 0) (𝓝 a) →
      Tendsto (fun u => ((F u : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 (a : ℂ)) := fun F a hF =>
    (Complex.continuous_ofReal.tendsto a).comp hF
  have hT : ∀ j, Tendsto (T j) (𝓝[>] 0) (𝓝 (if j = J then g J 0 else 0)) := by
    intro j
    have hgj : Tendsto (fun u : ℝ => g j (u : ℂ)) (𝓝[>] 0) (𝓝 (g j 0)) :=
      (hgc j).tendsto.comp hcoe
    by_cases hjJ : j = J
    · subst hjJ
      rw [ite_eq_left rfl]
      refine hgj.congr' ?_
      filter_upwards [hpos, hlog] with u hu hl
      have hu' : (u : ℂ) ≠ 0 := by exact_mod_cast hu.ne'
      have hl' : ((Real.log u : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hl
      simp only [T]
      field_simp
    rw [ite_eq_right hjJ]
    by_cases hjS : j ∈ S
    swap
    · have hz : ∀ z, g j z = 0 := hgz j (by simpa [hS] using hjS)
      simp only [T, hz, mul_zero, zero_div]
      exact tendsto_const_nhds
    have hmin := hJmin j hjS
    rw [Prod.Lex.toLex_le_toLex] at hmin
    change n J < n j ∨ n J = n j ∧ d - (J : ℕ) ≤ d - (j : ℕ) at hmin
    rcases hmin with hlt | ⟨heq, hle⟩
    · obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_lt hlt
      have h1 := hcast _ _ (((continuous_pow r).tendsto (0 : ℝ)).mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi 0)))
      have h2 := hcast _ _ (tendsto_mul_log_pow (j : ℕ))
      have h3 := hcast _ _ (tendsto_inv_log_pow (J : ℕ))
      have h4 := ((h1.mul h2).mul h3).mul hgj
      simp only [Complex.ofReal_zero, mul_zero, zero_mul] at h4
      refine h4.congr' ?_
      filter_upwards [hpos, hlog] with u hu hl
      have hu' : (u : ℂ) ≠ 0 := by exact_mod_cast hu.ne'
      have hl' : ((Real.log u : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hl
      simp only [T, hr]
      push_cast
      field_simp
      ring
    · have hjlt : (j : ℕ) < J := by
        have h1 := j.2
        have h2 := J.2
        have h3 : (j : ℕ) ≠ J := fun h => hjJ (Fin.ext h)
        omega
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt hjlt
      have h3 := hcast _ _ (tendsto_inv_log_pow (k + 1))
      have h4 := h3.mul hgj
      simp only [Nat.succ_ne_zero, ite_false, Complex.ofReal_zero, zero_mul] at h4
      refine h4.congr' ?_
      filter_upwards [hpos, hlog] with u hu hl
      have hu' : (u : ℂ) ≠ 0 := by exact_mod_cast hu.ne'
      have hl' : ((Real.log u : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hl
      simp only [T, hk, ← heq]
      push_cast
      field_simp
      ring
  have hlim := tendsto_finsetSum Finset.univ fun j _ => hT j
  rw [Finset.sum_ite_eq' Finset.univ J, ite_eq_left (Finset.mem_univ _)] at hlim
  have := tendsto_nhds_unique (hlim.congr' hsum0) tendsto_const_nhds
  exact hgne J hJ this

/-- **Uniqueness of the Nilsson expansion.** -/
theorem HasNilsson.unique (H : HasNilsson h e d K φ) (H' : HasNilsson h e d K ψ) :
    ∀ j, φ j =ᶠ[𝓝 0] ψ j := by
  have he := H.pos
  have hpowt : Tendsto (fun u : ℝ => u ^ e) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have := ((continuous_pow e).tendsto (0 : ℝ)).mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi 0))
      simpa [he.ne'] using this
    · filter_upwards [self_mem_nhdsWithin] with u hu using pow_pos hu e
  have key := eventually_eq_zero_of_log_sum
    (χ := fun j z => (e : ℂ) ^ (j : ℕ) * (φ j z - ψ j z))
    (fun j => analyticAt_const.mul ((H.analytic j).sub (H'.analytic j))) ?_
  · intro j
    filter_upwards [key j] with z hz
    have he' : ((e : ℂ)) ^ (j : ℕ) ≠ 0 := pow_ne_zero _ (by exact_mod_cast he.ne')
    exact sub_eq_zero.1 ((mul_eq_zero.1 hz).resolve_left he')
  · filter_upwards [hpowt.eventually H.eq, hpowt.eventually H'.eq, self_mem_nhdsWithin]
      with u h1 h2 hu
    have hu0 : (0 : ℝ) < u := hu
    have h3 := h1.symm.trans h2
    simp only [nilssonSum, Real.pow_rpow_inv_natCast hu0.le he.ne', Real.log_pow] at h3
    rw [← sub_eq_zero, ← Finset.sum_sub_distrib] at h3
    have hK : (((u ^ e : ℝ) : ℂ) ^ K) ≠ 0 :=
      pow_ne_zero _ (by exact_mod_cast (pow_pos hu0 e).ne')
    have : ∑ j : Fin (d + 1), ((Real.log u : ℝ) : ℂ) ^ (j : ℕ) *
        ((e : ℂ) ^ (j : ℕ) * (φ j (u : ℂ) - ψ j (u : ℂ))) = (((u ^ e : ℝ) : ℂ) ^ K) * 0 := by
      rw [← h3, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hc : ((↑e * Real.log u : ℝ) : ℂ) = (e : ℂ) * ((Real.log u : ℝ) : ℂ) := by
        push_cast
        rfl
      rw [hc, mul_pow]
      generalize ((u ^ e : ℝ) : ℂ) ^ K = X at hK
      field_simp
    rw [this, mul_zero]

/-! ### The log-free coefficients -/

theorem nilCoeff_congr (hφψ : φ 0 =ᶠ[𝓝 0] ψ 0) (m : ℕ) : nilCoeff e φ m = nilCoeff e ψ m :=
  taylorCoeff_congr hφψ _

theorem nilCoeff_add (hφ : AnalyticAt ℂ (φ 0) 0) (hψ : AnalyticAt ℂ (ψ 0) 0) (m : ℕ) :
    nilCoeff e (φ + ψ) m = nilCoeff e φ m + nilCoeff e ψ m :=
  ((hasTaylor_of_analyticAt hφ).add (hasTaylor_of_analyticAt hψ)).taylorCoeff_eq _

theorem nilCoeff_smul (a : ℂ) (hφ : AnalyticAt ℂ (φ 0) 0) (m : ℕ) :
    nilCoeff e (a • φ) m = a * nilCoeff e φ m :=
  ((hasTaylor_of_analyticAt hφ).const_mul a).taylorCoeff_eq _

/-- The log-free coefficients depend only on the function. -/
theorem HasNilsson.nilCoeff_unique (H : HasNilsson h e d K φ) (H' : HasNilsson h e d K ψ)
    (m : ℕ) : nilCoeff e φ m = nilCoeff e ψ m :=
  nilCoeff_congr (H.unique H' 0) m

/-- Raising the pole order: multiply every `φ j` by `u^(e*p)`. -/
theorem HasNilsson.shift (p : ℕ) (H : HasNilsson h e d K φ) :
    HasNilsson h e d (K + p) (fun j u => u ^ (e * p) * φ j u) := by
  refine ⟨H.pos, fun j => ((analyticAt_id.pow _).mul (H.analytic j)), ?_⟩
  filter_upwards [H.eq, self_mem_nhdsWithin] with t ht ht0
  have ht0 : (0 : ℝ) < t := ht0
  rw [ht]
  unfold nilssonSum
  refine Finset.sum_congr rfl fun j _ => ?_
  have h1 : (((t ^ ((e : ℝ)⁻¹) : ℝ) : ℂ)) ^ (e * p) = (t : ℂ) ^ p := by
    rw [pow_mul, ← Complex.ofReal_pow, Real.rpow_inv_natCast_pow ht0.le H.pos.ne']
  have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast ht0.ne'
  beta_reduce
  rw [h1, pow_add]
  field_simp

theorem nilCoeff_of_pole_aux (hf : AnalyticAt ℂ f 0) {b p q : ℕ} (hpq : K + p = b + q)
    (hh : ∀ᶠ t in 𝓝[>] (0 : ℝ), h t = ((t : ℂ) ^ b)⁻¹ * f t) (H : HasNilsson h e d K φ)
    (m : ℕ) :
    nilCoeff e φ m = if q ≤ m + p then taylorCoeff f (m + p - q) else 0 := by
  classical
  have he := H.pos
  obtain ⟨ψ, hψ⟩ : ∃ ψ : Fin (d + 1) → ℂ → ℂ,
      ∀ j, ψ j = if j = 0 then (fun u => u ^ (e * q) * f (u ^ e)) else 0 := ⟨_, fun _ => rfl⟩
  have hfT := (hasTaylor_of_analyticAt hf).comp_pow he
  have Hψ : HasNilsson h e d (K + p) ψ := by
    refine ⟨he, fun j => ?_, ?_⟩
    · rw [hψ]
      by_cases hj : j = 0
      · rw [ite_eq_left hj]
        exact (analyticAt_id.pow _).mul hfT.analyticAt
      · rw [ite_eq_right hj]
        exact analyticAt_const
    · filter_upwards [hh, self_mem_nhdsWithin] with t ht ht0
      have ht0 : (0 : ℝ) < t := ht0
      have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast ht0.ne'
      rw [ht, nilssonSum, Finset.sum_eq_single 0]
      · rw [hψ, ite_eq_left rfl]
        simp only [Fin.val_zero, pow_zero, one_mul]
        have h1 : (((t ^ ((e : ℝ)⁻¹) : ℝ) : ℂ)) ^ e = (t : ℂ) := by
          rw [← Complex.ofReal_pow, Real.rpow_inv_natCast_pow ht0.le he.ne']
        rw [pow_mul, h1, hpq, pow_add]
        field_simp
      · intro j _ hj
        rw [hψ, ite_eq_right hj]
        simp
      · simp
  have huniq := (H.shift p).unique Hψ 0
  rw [hψ, ite_eq_left rfl] at huniq
  have h1 := (hasTaylor_of_analyticAt (H.analytic 0)).pow_mul (e * p)
  have h2 := hfT.pow_mul (e * q)
  have h4 := congrFun ((h1.congr huniq).unique h2) (e * (m + p))
  have e1 : e * p ≤ e * (m + p) := Nat.mul_le_mul_left _ (by omega)
  have e2 : e * (m + p) - e * p = e * m := by
    rw [← Nat.mul_sub]
    congr 1
    omega
  rw [ite_eq_left e1, e2] at h4
  rw [nilCoeff, h4]
  by_cases hq : q ≤ m + p
  · rw [ite_eq_left hq, ite_eq_left (Nat.mul_le_mul_left _ hq), ← Nat.mul_sub, ite_eq_left (dvd_mul_right _ _),
      Nat.mul_div_cancel_left _ he]
  · rw [ite_eq_right hq, ite_eq_right]
    intro hle
    exact hq (Nat.le_of_mul_le_mul_left hle he)

/-- **Log-free coefficients of a function with a pole.**  If `h(t) = t^{-b} f(t)` near `0⁺`
with `f` analytic at `0`, the coefficient of `t^(m-K)` in any Nilsson expansion of `h` is the
Taylor coefficient of `f` of index `m + b - K` (and `0` if that is negative). -/
theorem nilCoeff_of_pole (hf : AnalyticAt ℂ f 0) (b : ℕ)
    (hh : ∀ᶠ t in 𝓝[>] (0 : ℝ), h t = ((t : ℂ) ^ b)⁻¹ * f t) (H : HasNilsson h e d K φ)
    (m : ℕ) :
    nilCoeff e φ m =
      if 0 ≤ (m : ℤ) + b - K then taylorCoeff f ((m : ℤ) + b - K).toNat else 0 := by
  rw [nilCoeff_of_pole_aux hf (p := b - K) (q := K - b) (by omega) hh H m]
  by_cases hc : K - b ≤ m + (b - K)
  · rw [ite_eq_left hc, ite_eq_left (by omega)]
    congr 1
    omega
  · rw [ite_eq_right hc, ite_eq_right (by omega)]

/-- The case `b = 0`: `h` is the restriction of a function analytic at `0`. -/
theorem nilCoeff_of_analytic (hf : AnalyticAt ℂ f 0)
    (hh : ∀ᶠ t in 𝓝[>] (0 : ℝ), h t = f t) (H : HasNilsson h e d K φ) (m : ℕ) :
    nilCoeff e φ m = if K ≤ m then taylorCoeff f (m - K) else 0 := by
  rw [nilCoeff_of_pole_aux hf (b := 0) (p := 0) (q := K) (by omega)
    (by simpa using hh) H m]
  rfl

/-! ## C. Rational functions -/

/-- `EventualLinRec` is invariant under index shifts and changes of finitely many terms. -/
theorem eventualLinRec_of_shift {a c : ℕ → ℂ} (ha : EventualLinRec a) (s₁ s₂ N₀ : ℕ)
    (hac : ∀ n, N₀ ≤ n → c (n + s₁) = a (n + s₂)) : EventualLinRec c := by
  obtain ⟨D, q, ⟨i₀, hi₀, hq⟩, N, hDN, hrec⟩ := eventualLinRec_range ha
  refine eventualLinRec_of_range (N := N + N₀ + D + s₁ + 1) hi₀ hq (by omega) fun n hn => ?_
  rw [← hrec (n - s₁ + s₂) (by omega)]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ D := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  have := hac (n - i - s₁) (by omega)
  rw [show n - i - s₁ + s₁ = n - i by omega,
    show n - i - s₁ + s₂ = n - s₁ + s₂ - i by omega] at this
  rw [this]

theorem analyticAt_polynomial_div (A B₁ : Polynomial ℂ) (hB : B₁.eval 0 ≠ 0) :
    AnalyticAt ℂ (fun z => A.eval z / B₁.eval z) 0 :=
  (A.differentiable.analyticAt 0).div (B₁.differentiable.analyticAt 0) hB

/-- The Taylor coefficients of a rational function regular at `0` satisfy a linear
recurrence. -/
theorem eventualLinRec_taylorCoeff_div (A B₁ : Polynomial ℂ) (hB : B₁.eval 0 ≠ 0) :
    EventualLinRec (taylorCoeff fun z => A.eval z / B₁.eval z) := by
  have hf := analyticAt_polynomial_div A B₁ hB
  set f : ℂ → ℂ := fun z => A.eval z / B₁.eval z with hfdef
  have hne : ∀ᶠ z in 𝓝 (0 : ℂ), B₁.eval z ≠ 0 := B₁.continuous.continuousAt.eventually_ne hB
  have h1 : HasTaylor (fun z => ∑ i ∈ range (B₁.natDegree + 1), B₁.coeff i * (z ^ i * f z))
      (fun n => ∑ i ∈ range (B₁.natDegree + 1),
        B₁.coeff i * (if i ≤ n then taylorCoeff f (n - i) else 0)) :=
    HasTaylor.sum _ fun i _ => ((hasTaylor_of_analyticAt hf).pow_mul i).const_mul _
  have h2 := h1.congr (g := fun z => A.eval z) (by
    filter_upwards [hne] with z hz
    simp only [← mul_assoc, ← Finset.sum_mul, ← Polynomial.eval_eq_sum_range, hfdef]
    field_simp)
  have h3 := h2.unique (hasTaylor_polynomial A)
  refine eventualLinRec_of_range (i₀ := 0) (d := B₁.natDegree) (q := B₁.coeff)
    (N := B₁.natDegree + A.natDegree + 1) (Nat.zero_le _)
    (by rwa [Polynomial.coeff_zero_eq_eval_zero]) (by omega) fun n hn => ?_
  have h4 := congrFun h3 n
  rw [A.coeff_eq_zero_of_natDegree_lt (by omega)] at h4
  rw [← h4]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ B₁.natDegree := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  rw [ite_eq_left (by omega)]

/-- **A rational function has log-free Nilsson coefficients satisfying a linear recurrence.** -/
theorem eventualLinRec_nilCoeff_of_rational {A B : Polynomial ℂ} (hB : B ≠ 0)
    (hh : ∀ᶠ t in 𝓝[>] (0 : ℝ), h t = A.eval (t : ℂ) / B.eval (t : ℂ))
    (H : HasNilsson h e d K φ) : EventualLinRec (nilCoeff e φ) := by
  obtain ⟨B₁, hBeq, hnd⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd B hB 0
  obtain ⟨b, hb⟩ : ∃ b : ℕ, b = B.rootMultiplicity 0 := ⟨_, rfl⟩
  rw [← hb] at hBeq
  have hB₁ : B₁.eval 0 ≠ 0 := fun h0 => hnd (Polynomial.dvd_iff_isRoot.2 h0)
  have hev : ∀ z : ℂ, B.eval z = z ^ b * B₁.eval z := fun z => by
    rw [hBeq]
    simp
  have hf := analyticAt_polynomial_div A B₁ hB₁
  have hh' : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      h t = ((t : ℂ) ^ b)⁻¹ * (A.eval (t : ℂ) / B₁.eval (t : ℂ)) := by
    filter_upwards [hh] with t ht
    rw [ht, hev, div_eq_mul_inv, mul_inv]
    ring
  refine eventualLinRec_of_shift (eventualLinRec_taylorCoeff_div A B₁ hB₁) K b 0 fun n _ => ?_
  rw [nilCoeff_of_pole hf b hh' H, ite_eq_left (by push_cast; omega)]
  congr 1
  push_cast
  omega

/-! ## D. Sanity examples -/

/-- Logarithms are covered: `log t` has Nilsson data `φ₀ = 0`, `φ₁ = 1`. -/
theorem hasNilsson_log :
    HasNilsson (fun t => ((Real.log t : ℝ) : ℂ)) 1 1 0 ![0, 1] := by
  refine ⟨one_pos, fun j => ?_, Eventually.of_forall fun t => ?_⟩
  · fin_cases j
    · exact analyticAt_const
    · exact analyticAt_const
  · simp [nilssonSum, Fin.sum_univ_two]

/-- The log-free coefficients of `log t` vanish. -/
theorem nilCoeff_log (m : ℕ) : nilCoeff 1 (![0, 1] : Fin 2 → ℂ → ℂ) m = 0 := by
  have h0 : HasTaylor (fun _ : ℂ => (0 : ℂ)) (fun _ => 0) :=
    Eventually.of_forall fun z => by simp
  exact h0.taylorCoeff_eq _

/-- Ramification is covered: `√t` has Nilsson data `e = 2`, `φ₀ = id`. -/
theorem hasNilsson_sqrt :
    HasNilsson (fun t => ((Real.sqrt t : ℝ) : ℂ)) 2 0 0 ![fun u => u] := by
  refine ⟨two_pos, fun j => ?_, Eventually.of_forall fun t => ?_⟩
  · fin_cases j
    exact analyticAt_id
  · simp [nilssonSum, Real.sqrt_eq_rpow]

/-- The coefficient of `t^m` in `√t` vanishes: `√t` has no integer-exponent terms. -/
theorem nilCoeff_sqrt (m : ℕ) : nilCoeff 2 (![fun u => u] : Fin 1 → ℂ → ℂ) m = 0 := by
  have h1 := ((hasTaylor_polynomial Polynomial.X).congr (g := fun u => u)
    (Eventually.of_forall fun z => by simp)).taylorCoeff_eq (2 * m)
  rw [nilCoeff]
  refine h1.trans ?_
  rw [Polynomial.coeff_X, ite_eq_right (by omega)]

end SemialgMoments.BranchClaim

end
end

#print axioms SemialgMoments.BranchClaim.HasNilsson.unique
#print axioms SemialgMoments.BranchClaim.HasNilsson.nilCoeff_unique
#print axioms SemialgMoments.BranchClaim.nilCoeff_of_pole
#print axioms SemialgMoments.BranchClaim.nilCoeff_of_analytic
#print axioms SemialgMoments.BranchClaim.eventualLinRec_nilCoeff_of_rational
#print axioms SemialgMoments.BranchClaim.hasNilsson_log
#print axioms SemialgMoments.BranchClaim.hasNilsson_sqrt
