module

public import SemialgMoments.New.PowerSeriesEval
public import SemialgMoments.New.Transform
public import Mathlib.Algebra.Polynomial.Reverse
public import Mathlib.Algebra.Polynomial.Roots

/-!
# Rational germs, linear recurrences, and the logarithmic tail

The classical lemma: **the coefficients of a rational power series satisfy a linear
recurrence**.  If `Q · f = P` with `P, Q` polynomials and `Q ≠ 0`, then every coefficient of
`f` past `deg P` is annihilated by `Q`:

```
∑_{i+j = n} q_i c_j = 0    for n > deg P.
```

No hypothesis on `Q(0)` is needed for this direction; `Q(0) ≠ 0` is what makes the relation a
*recurrence* solvable for `c_n`, but the vanishing statement is the useful one.

Consequently a sequence satisfying **no** linear recurrence cannot be the coefficient sequence
of a rational germ, and the basic such sequence is the logarithmic one:

```
c_k = C λ^k / k   (C ≠ 0, λ ≠ 0)   ⟹   ∑_k c_k t^k = -C log(1 - λt)   is not rational.
```

## Contents

* `EventualLinRec c` — some nonzero polynomial `Q` annihilates `c` from some index on.
* `eventualLinRec_of_mul_eq` — **the classical lemma**, formal power series form.
* `not_eventualLinRec_log` — **the logarithmic tail satisfies no linear recurrence.**
  The proof is the Lagrange-interpolation one: writing `b_i = q_i C / λ^i`, the recurrence
  says `∑_i b_i/(n - i) = 0` for all large `n`; clearing denominators gives a polynomial with
  infinitely many roots, hence zero, and evaluating it at `i` gives `b_i = 0`.
* `not_rational_log` — the two combined: a sequence with a logarithmic tail is not the
  coefficient sequence of a rational power series.
* `eventualLinRec_of_rationalAtInfty` — the analytic bridge.  If `H(s) = ∑_{k} c_k s^{-k}` for
  large `s`, with the series absolutely convergent, and `H` is `RationalAtInfty`
  (`New/Transform.lean`), then `c` satisfies a linear recurrence.  The reversed polynomials
  `reflect m q` turn the germ at infinity into a germ at the origin, and the identity theorem
  `PSEval.eq_zero_of_eval_eq_zero_punctured` of `New/PowerSeriesEval.lean` promotes the
  functional identity to a formal one.
* `not_rationalAtInfty_of_log_tail` — **the statement used elsewhere**: a transform whose
  expansion at infinity has coefficients `C λ^k / k` from some point on, with `C ≠ 0` and
  `λ ≠ 0`, is not rational.

Everything here is unconditional: there is no hypothesis in the house `GreenHyp`/`FullHyp`
sense, hence nothing to guard.
-/

@[expose] public section
noncomputable section

namespace SemialgMoments.RatRec

open Finset

/-! ## A. The definition -/

/-- **A sequence satisfies a linear recurrence eventually** when some nonzero polynomial `Q`
annihilates it from some index on: `∑_{i+j=n} q_i c_j = 0` for `n ≥ N`.  Since `q_i = 0` for
`i > deg Q`, this is the relation `q_0 c_n + q_1 c_{n-1} + ⋯ + q_d c_{n-d} = 0`. -/
def EventualLinRec (c : ℕ → ℂ) : Prop :=
  ∃ Q : Polynomial ℂ, Q ≠ 0 ∧ ∃ N : ℕ, ∀ n, N ≤ n →
    ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, Q.coeff p.1 * c p.2 = 0

theorem EventualLinRec.congr {c c' : ℕ → ℂ} (h : EventualLinRec c) (hcc : ∀ n, c n = c' n) :
    EventualLinRec c' := by
  obtain ⟨Q, hQ, N, hN⟩ := h
  exact ⟨Q, hQ, N, fun n hn => by
    rw [← hN n hn]; exact Finset.sum_congr rfl fun p _ => by rw [hcc]⟩

/-! ## B. The classical lemma -/

/-- **The coefficients of a rational power series satisfy a linear recurrence.**

If `Q · f = P` as formal power series, with `P, Q` polynomials and `Q ≠ 0`, then
`∑_{i+j=n} q_i c_j = 0` for every `n > deg P`, where `c_j = coeff j f`.

This is the whole content of the classical statement: the `n`-th coefficient of `Q · f` is the
convolution `∑_{i+j=n} q_i c_j`, and the `n`-th coefficient of a polynomial of degree `< n`
vanishes. -/
theorem coeff_convolution_eq_zero {Q P : Polynomial ℂ} {f : PowerSeries ℂ}
    (h : (Q : PowerSeries ℂ) * f = (P : PowerSeries ℂ)) {n : ℕ} (hn : P.natDegree < n) :
    ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, Q.coeff p.1 * PowerSeries.coeff p.2 f = 0 := by
  have h1 : PowerSeries.coeff n ((Q : PowerSeries ℂ) * f)
      = PowerSeries.coeff n (P : PowerSeries ℂ) := by rw [h]
  rw [PowerSeries.coeff_mul, Polynomial.coeff_coe,
    P.coeff_eq_zero_of_natDegree_lt hn] at h1
  rw [← h1]
  exact Finset.sum_congr rfl fun p _ => by rw [Polynomial.coeff_coe]

/-- `Q · f = P` with `Q ≠ 0` makes the coefficients of `f` satisfy a linear recurrence. -/
theorem eventualLinRec_of_mul_eq {Q P : Polynomial ℂ} (hQ : Q ≠ 0) {f : PowerSeries ℂ}
    (h : (Q : PowerSeries ℂ) * f = (P : PowerSeries ℂ)) :
    EventualLinRec fun n => PowerSeries.coeff n f :=
  ⟨Q, hQ, P.natDegree + 1, fun _ hn => coeff_convolution_eq_zero h (by omega)⟩

/-! ## C. The logarithmic tail satisfies no linear recurrence -/

/-- The Lagrange basis product `∏_{k ≤ d, k ≠ i} (X - k)`. -/
private def lagr (d i : ℕ) : Polynomial ℂ :=
  ∏ k ∈ (range (d + 1)).erase i, (Polynomial.X - Polynomial.C (k : ℂ))

private theorem lagr_eval (d i : ℕ) (x : ℂ) :
    (lagr d i).eval x = ∏ k ∈ (range (d + 1)).erase i, (x - (k : ℂ)) := by
  rw [lagr, Polynomial.eval_prod]
  exact Finset.prod_congr rfl fun k _ => by simp

/-- **A sequence with a logarithmic tail `C λ^k / k` satisfies no linear recurrence.**

The hypothesis only constrains `c` from `k₀` on; the values below `k₀` are arbitrary, so this
really is a statement about the tail.  With `C ≠ 0` and `λ ≠ 0` the series `∑ c_k t^k` has the
logarithmic singularity `-C log(1 - λ t)`, and `not_rational_log` turns this into
non-rationality. -/
theorem not_eventualLinRec_log {c : ℕ → ℂ} {C lam : ℂ} {k₀ : ℕ}
    (hC : C ≠ 0) (hlam : lam ≠ 0)
    (hc : ∀ k, k₀ ≤ k → c k = C * lam ^ k / (k : ℂ)) :
    ¬ EventualLinRec c := by
  rintro ⟨Q, hQ, N, hrec⟩
  obtain ⟨d, hd⟩ : ∃ d : ℕ, Q.natDegree ≤ d := ⟨Q.natDegree, le_rfl⟩
  set b : ℕ → ℂ := fun i => Q.coeff i * C / lam ^ i with hbdef
  set F : Polynomial ℂ := ∑ i ∈ range (d + 1), Polynomial.C (b i) * lagr d i with hF
  have hFeval : ∀ x : ℂ, F.eval x = ∑ i ∈ range (d + 1),
      b i * ∏ k ∈ (range (d + 1)).erase i, (x - (k : ℂ)) := by
    intro x
    rw [hF, Polynomial.eval_finsetSum]
    exact Finset.sum_congr rfl fun i _ => by rw [Polynomial.eval_mul, Polynomial.eval_C,
      lagr_eval]
  -- the recurrence, rewritten as `∑ b i / (n - i) = 0`
  obtain ⟨M, hMN, hMd⟩ : ∃ M : ℕ, N ≤ M ∧ d + k₀ + 1 ≤ M :=
    ⟨max N (d + k₀ + 1), le_max_left _ _, le_max_right _ _⟩
  have key : ∀ n : ℕ, M ≤ n → ∑ i ∈ range (d + 1), b i / ((n : ℂ) - (i : ℂ)) = 0 := by
    intro n hn
    have hnN : N ≤ n := le_trans hMN hn
    have hnd : d + k₀ + 1 ≤ n := le_trans hMd hn
    have h0 := hrec n hnN
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h0
    -- drop the terms with index above `deg Q`
    have hdn : d + 1 ≤ n + 1 := by omega
    have hsub : range (d + 1) ⊆ range (n + 1) := fun x hx =>
      Finset.mem_range.2 (lt_of_lt_of_le (Finset.mem_range.1 hx) hdn)
    have hdrop : ∀ i ∈ range (n + 1), i ∉ range (d + 1) → Q.coeff i * c (n - i) = 0 := by
      intro i _ hi
      rw [Finset.mem_range, Nat.lt_succ_iff, not_le] at hi
      rw [Q.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hd hi), zero_mul]
    have h1 : ∑ i ∈ range (d + 1), Q.coeff i * c (n - i) = 0 := by
      rw [Finset.sum_subset hsub hdrop]
      exact h0
    -- each surviving term is `lam ^ n * (b i / (n - i))`
    have h2 : ∀ i ∈ range (d + 1),
        Q.coeff i * c (n - i) = lam ^ n * (b i / ((n : ℂ) - (i : ℂ))) := by
      intro i hi
      rw [Finset.mem_range, Nat.lt_succ_iff] at hi
      have hik : k₀ ≤ n - i := by omega
      have hin : i ≤ n := by omega
      have hcast : ((n - i : ℕ) : ℂ) = (n : ℂ) - (i : ℂ) := by
        rw [Nat.cast_sub hin]
      have hpow : lam ^ (n - i) = lam ^ n / lam ^ i := by
        rw [eq_div_iff (pow_ne_zero i hlam), ← pow_add]
        congr 1
        omega
      rw [hc _ hik, hcast, hpow, hbdef]
      ring
    rw [Finset.sum_congr rfl h2, ← Finset.mul_sum] at h1
    exact (mul_eq_zero.1 h1).resolve_left (pow_ne_zero n hlam)
  -- hence `F` vanishes at every large natural number
  have hroot : ∀ n : ℕ, M ≤ n → F.eval (n : ℂ) = 0 := by
    intro n hn
    have hnd : d + k₀ + 1 ≤ n := le_trans hMd hn
    have hne : ∀ k ∈ range (d + 1), ((n : ℂ) - (k : ℂ)) ≠ 0 := by
      intro k hk
      rw [Finset.mem_range, Nat.lt_succ_iff] at hk
      rw [sub_ne_zero]
      intro hkn
      have hnk : n = k := by exact_mod_cast hkn
      omega
    have hprodne : (∏ k ∈ range (d + 1), ((n : ℂ) - (k : ℂ))) ≠ 0 :=
      Finset.prod_ne_zero_iff.2 hne
    rw [hFeval]
    have hterm : ∀ i ∈ range (d + 1),
        b i * ∏ k ∈ (range (d + 1)).erase i, ((n : ℂ) - (k : ℂ))
          = (∏ k ∈ range (d + 1), ((n : ℂ) - (k : ℂ))) * (b i / ((n : ℂ) - (i : ℂ))) := by
      intro i hi
      have hni : ((n : ℂ) - (i : ℂ)) ≠ 0 := hne i hi
      have hsplit : ((n : ℂ) - (i : ℂ)) * ∏ k ∈ (range (d + 1)).erase i, ((n : ℂ) - (k : ℂ))
          = ∏ k ∈ range (d + 1), ((n : ℂ) - (k : ℂ)) :=
        Finset.mul_prod_erase (range (d + 1)) (fun k : ℕ => (n : ℂ) - (k : ℂ)) hi
      rw [← hsplit]
      field_simp
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, key n hn, mul_zero]
  -- infinitely many roots, so `F = 0`
  have hFzero : F = 0 := by
    refine Polynomial.eq_zero_of_infinite_isRoot F ?_
    refine Set.infinite_of_injective_forall_mem
      (f := fun n : ℕ => ((n + M : ℕ) : ℂ)) ?_ ?_
    · intro a₁ a₂ h
      dsimp only at h
      have h2 : (a₁ + M : ℕ) = (a₂ + M : ℕ) := by exact_mod_cast h
      omega
    · intro n
      exact hroot (n + M) (by omega)
  -- evaluate at `j` to kill each coefficient
  have hbzero : ∀ j ∈ range (d + 1), b j = 0 := by
    intro j hj
    have h0 : (0 : ℂ) = ∑ i ∈ range (d + 1),
        b i * ∏ k ∈ (range (d + 1)).erase i, ((j : ℂ) - (k : ℂ)) := by
      rw [← hFeval, hFzero, Polynomial.eval_zero]
    rw [Finset.sum_eq_single j] at h0
    · have hprodne : (∏ k ∈ (range (d + 1)).erase j, ((j : ℂ) - (k : ℂ))) ≠ 0 := by
        refine Finset.prod_ne_zero_iff.2 fun k hk => ?_
        have hkj : k ≠ j := (Finset.mem_erase.1 hk).1
        rw [sub_ne_zero]
        intro hjk
        exact hkj (by exact_mod_cast hjk.symm)
      exact (mul_eq_zero.1 h0.symm).resolve_right hprodne
    · intro i _ hij
      have hj' : j ∈ (range (d + 1)).erase i := Finset.mem_erase.2 ⟨fun h => hij h.symm, hj⟩
      rw [Finset.prod_eq_zero hj' (by rw [sub_self]), mul_zero]
    · intro h; exact absurd hj h
  refine hQ (Polynomial.ext fun n => ?_)
  rw [Polynomial.coeff_zero]
  by_cases hn : n ≤ d
  · have h := hbzero n (Finset.mem_range.2 (by omega))
    rw [hbdef] at h
    simp only [div_eq_zero_iff, pow_eq_zero_iff', hlam, false_and, or_false] at h
    exact (mul_eq_zero.1 h).resolve_right hC
  · exact Q.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hd (by omega))

/-- **A logarithmic tail is not the coefficient sequence of a rational power series.**  If
`Q · f = P` with `Q ≠ 0` and the coefficients of `f` are `C λ^k / k` from some point on, with
`C ≠ 0` and `λ ≠ 0`, we have a contradiction. -/
theorem not_rational_log {Q P : Polynomial ℂ} (hQ : Q ≠ 0) {f : PowerSeries ℂ}
    (h : (Q : PowerSeries ℂ) * f = (P : PowerSeries ℂ))
    {C lam : ℂ} {k₀ : ℕ} (hC : C ≠ 0) (hlam : lam ≠ 0)
    (hc : ∀ k, k₀ ≤ k → PowerSeries.coeff k f = C * lam ^ k / (k : ℂ)) : False :=
  not_eventualLinRec_log hC hlam hc (eventualLinRec_of_mul_eq hQ h)


/-! ### The recurrence in its familiar shape

`EventualLinRec` is stated as a convolution so that it reads off the product of power series.
These two lemmas say it is exactly the usual `∑_{i ≤ d} q_i c_{n-i} = 0`. -/

/-- **Reading the convolution as a recurrence.**  `EventualLinRec c` gives an order `d`, not all
of whose coefficients vanish, with `∑_{i ≤ d} q_i c_{n-i} = 0` for all large `n`. -/
theorem eventualLinRec_range {c : ℕ → ℂ} (h : EventualLinRec c) :
    ∃ (d : ℕ) (q : ℕ → ℂ), (∃ i, i ≤ d ∧ q i ≠ 0) ∧
      ∃ N, d < N ∧ ∀ n, N ≤ n → ∑ i ∈ range (d + 1), q i * c (n - i) = 0 := by
  obtain ⟨Q, hQ, N, hN⟩ := h
  refine ⟨Q.natDegree, Q.coeff, ⟨Q.natDegree, le_rfl, ?_⟩,
    max N (Q.natDegree + 1), ?_, fun n hn => ?_⟩
  · exact fun h0 => hQ (Polynomial.leadingCoeff_eq_zero.1 h0)
  · exact lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _)
  · have hnN : N ≤ n := le_trans (le_max_left _ _) hn
    have hnd : Q.natDegree + 1 ≤ n := le_trans (le_max_right _ _) hn
    have h0 := hN n hnN
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h0
    have hsub : range (Q.natDegree + 1) ⊆ range (n + 1) := fun x hx =>
      Finset.mem_range.2 (lt_of_lt_of_le (Finset.mem_range.1 hx) (by omega))
    have hdrop : ∀ i ∈ range (n + 1), i ∉ range (Q.natDegree + 1) →
        Q.coeff i * c (n - i) = 0 := by
      intro i _ hi
      rw [Finset.mem_range, Nat.lt_succ_iff, not_le] at hi
      rw [Q.coeff_eq_zero_of_natDegree_lt hi, zero_mul]
    rw [Finset.sum_subset hsub hdrop]
    exact h0

/-- **The converse**: a genuine linear recurrence gives `EventualLinRec`. -/
theorem eventualLinRec_of_range {c : ℕ → ℂ} {d N : ℕ} {q : ℕ → ℂ} {i₀ : ℕ} (hi₀ : i₀ ≤ d)
    (hq : q i₀ ≠ 0) (hN : d < N)
    (h : ∀ n, N ≤ n → ∑ i ∈ range (d + 1), q i * c (n - i) = 0) : EventualLinRec c := by
  set Q : Polynomial ℂ := ∑ i ∈ range (d + 1), Polynomial.monomial i (q i) with hQdef
  have hcoeff : ∀ j, Q.coeff j = if j ≤ d then q j else 0 := by
    intro j
    rw [hQdef, Polynomial.finsetSum_coeff]
    by_cases hj : j ≤ d
    · rw [ite_eq_left hj, Finset.sum_eq_single j]
      · rw [Polynomial.coeff_monomial, ite_eq_left rfl]
      · intro i _ hij
        rw [Polynomial.coeff_monomial, ite_eq_right hij]
      · intro hj'
        exact absurd (Finset.mem_range.2 (by omega)) hj'
    · rw [ite_eq_right hj]
      refine Finset.sum_eq_zero fun i hi => ?_
      rw [Finset.mem_range, Nat.lt_succ_iff] at hi
      rw [Polynomial.coeff_monomial, ite_eq_right (by omega)]
  refine ⟨Q, ?_, N, fun n hn => ?_⟩
  · intro h0
    refine hq ?_
    have := hcoeff i₀
    rw [h0, Polynomial.coeff_zero, ite_eq_left hi₀] at this
    exact this.symm
  · rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    have hsub : range (d + 1) ⊆ range (n + 1) := fun x hx =>
      Finset.mem_range.2 (lt_of_lt_of_le (Finset.mem_range.1 hx) (by omega))
    have hdrop : ∀ i ∈ range (n + 1), i ∉ range (d + 1) → Q.coeff i * c (n - i) = 0 := by
      intro i _ hi
      rw [Finset.mem_range, Nat.lt_succ_iff, not_le] at hi
      rw [hcoeff, ite_eq_right (by omega), zero_mul]
    rw [← Finset.sum_subset hsub hdrop, ← h n hn]
    exact Finset.sum_congr rfl fun i hi => by
      rw [hcoeff, ite_eq_left (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))]

/-- **An eventually zero sequence satisfies a linear recurrence** (`Q = 1`): the coefficient
sequence of a polynomial. -/
theorem eventualLinRec_of_eventually_zero {c : ℕ → ℂ} {N : ℕ} (h : ∀ n, N ≤ n → c n = 0) :
    EventualLinRec c := by
  refine ⟨1, one_ne_zero, N, fun n hn => ?_⟩
  rw [Finset.sum_eq_single (0, n)]
  · rw [Polynomial.coeff_one, ite_eq_left rfl, one_mul, h n hn]
  · rintro ⟨i, j⟩ hij hne
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij
    have hi : i ≠ 0 := by
      rintro rfl
      exact hne (by simp_all)
    rw [Polynomial.coeff_one, ite_eq_right hi, zero_mul]
  · intro h0
    exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.2 (by omega)) h0

/-! ### Cross-checks -/

/-- **The geometric sequence does satisfy a recurrence**, with `Q = 1 - λX`: this is the
coefficient sequence of `1/(1 - λt)`, and it fixes the index convention of `EventualLinRec`. -/
theorem eventualLinRec_geom (lam : ℂ) : EventualLinRec fun k => lam ^ k := by
  refine eventualLinRec_of_range (d := 1) (N := 2) (i₀ := 0)
    (q := fun i => if i = 0 then (1 : ℂ) else -lam)
    (by norm_num) (by norm_num) (by norm_num) fun n hn => ?_
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  rw [Finset.sum_range_succ, Finset.sum_range_one]
  show (1 : ℂ) * lam ^ (m + 2 - 0) + (-lam) * lam ^ (m + 2 - 1) = 0
  rw [show m + 2 - 0 = m + 2 from rfl, show m + 2 - 1 = m + 1 from rfl, pow_succ]
  ring

/-- **The harmonic sequence `1/k` satisfies no linear recurrence** (`λ = C = 1`): the
coefficient sequence of `-log(1 - t)`. -/
theorem not_eventualLinRec_harmonic : ¬ EventualLinRec fun k : ℕ => ((k : ℂ))⁻¹ :=
  not_eventualLinRec_log (C := 1) (lam := 1) (k₀ := 1) one_ne_zero one_ne_zero
    fun k _ => by rw [one_pow, mul_one, one_div]

/-! ## D. The analytic bridge

`RationalAtInfty H` of `New/Transform.lean` says `q(s) H(s) = p(s)` for large `s`.  Reversing
the polynomials turns this into `Q(t) G(t) = P(t)` for small `t ≠ 0`, where `G(t) = H(1/t)`,
and the identity theorem makes it a formal identity.
-/

open PSEval

private theorem absConv_mono {f : PowerSeries ℂ} {r ρ : ℝ} (h : AbsConv f ρ) (hr : 0 ≤ r)
    (hrρ : r ≤ ρ) : AbsConv f r := by
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) h
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr hrρ n) (norm_nonneg _)

private theorem absConv_sub {f g : PowerSeries ℂ} {ρ : ℝ} (hf : AbsConv f ρ)
    (hg : AbsConv g ρ) (hρ : 0 ≤ ρ) : AbsConv (f - g) ρ := by
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
    (Summable.add hf hg)
  have h1 : ‖PowerSeries.coeff n (f - g)‖
      ≤ ‖PowerSeries.coeff n f‖ + ‖PowerSeries.coeff n g‖ := by
    rw [map_sub]
    exact norm_sub_le _ _
  calc ‖PowerSeries.coeff n (f - g)‖ * ρ ^ n
      ≤ (‖PowerSeries.coeff n f‖ + ‖PowerSeries.coeff n g‖) * ρ ^ n :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = _ := by ring

private theorem eval_sub {f g : PowerSeries ℂ} {ρ : ℝ} {t : ℂ} (hf : AbsConv f ρ)
    (hg : AbsConv g ρ) (hρ : 0 ≤ ρ) (ht : ‖t‖ ≤ ρ) :
    eval (f - g) t = eval f t - eval g t := by
  refine (hasSum_eval (absConv_sub hf hg hρ) ht).unique ?_
  refine ((hasSum_eval hf ht).sub (hasSum_eval hg ht)).congr_fun fun n => ?_
  rw [map_sub, sub_mul]

/-- The reversed polynomial `reflect m q` evaluated at `t ≠ 0` is `t^m q(1/t)`. -/
theorem eval_reflect {q : Polynomial ℂ} {m : ℕ} (hq : q.natDegree ≤ m) {t : ℂ} (ht : t ≠ 0) :
    (q.reflect m).eval t = t ^ m * q.eval t⁻¹ := by
  have : Invertible t⁻¹ := invertibleOfNonzero (inv_ne_zero ht)
  have h := Polynomial.eval₂_reflect_mul_pow (RingHom.id ℂ) t⁻¹ m q hq
  have hinv : (⅟(t⁻¹) : ℂ) = t := by rw [invOf_eq_inv, inv_inv]
  simp only [hinv, Polynomial.eval₂_id] at h
  rw [← h, inv_pow]
  field_simp

/-- `reflect m q` is nonzero when `q` is, provided `m` is at least the degree. -/
theorem reflect_ne_zero {q : Polynomial ℂ} {m : ℕ} (hq : q.natDegree ≤ m) (h0 : q ≠ 0) :
    q.reflect m ≠ 0 := by
  intro h
  refine h0 (Polynomial.leadingCoeff_eq_zero.1 ?_)
  have := congrArg (fun p : Polynomial ℂ => p.coeff (m - q.natDegree)) h
  simp only [Polynomial.coeff_reflect, Polynomial.coeff_zero] at this
  rwa [Polynomial.revAt_le (by omega), Nat.sub_sub_self hq] at this

/-- **The analytic bridge.**  If `H(s) = ∑_k c_k s^{-k}` for `‖s‖ ≥ ρ⁻¹`, the series being
absolutely convergent on `‖t‖ ≤ ρ`, and `H` is rational at infinity, then `c` satisfies a
linear recurrence. -/
theorem eventualLinRec_of_rationalAtInfty {H : ℂ → ℂ} {φ : PowerSeries ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    (hconv : AbsConv φ ρ)
    (hexp : ∀ s : ℂ, ρ⁻¹ ≤ ‖s‖ → H s = eval φ s⁻¹)
    (hrat : RationalAtInfty H) : EventualLinRec fun n => PowerSeries.coeff n φ := by
  obtain ⟨p, q, hq, R, hR⟩ := hrat
  set m := max p.natDegree q.natDegree with hm
  set Qr := q.reflect m with hQr
  set Pr := p.reflect m with hPr
  set r : ℝ := min ρ (1 / (max R 0 + 1)) with hr
  have hRpos : (0 : ℝ) < max R 0 + 1 := by positivity
  have hrpos : 0 < r := lt_min hρ (by positivity)
  have hrρ : r ≤ ρ := min_le_left _ _
  -- the functional identity, on a punctured disc at the origin
  have hzero : (Qr : PowerSeries ℂ) * φ - (Pr : PowerSeries ℂ) = 0 := by
    refine eq_zero_of_eval_eq_zero_punctured hrpos
      (absConv_sub (AbsConv.mul hrpos.le (AbsConv.polynomial hrpos.le Qr)
        (absConv_mono hconv hrpos.le hrρ)) (AbsConv.polynomial hrpos.le Pr) hrpos.le) ?_
    intro t ht0 ht
    have htnorm : 0 < ‖t‖ := norm_pos_iff.2 ht0
    have hs : ρ⁻¹ ≤ ‖t⁻¹‖ := by
      rw [norm_inv]
      rw [inv_le_inv₀ hρ htnorm]
      exact le_of_lt (lt_of_lt_of_le ht hrρ)
    have hsR : R < ‖t⁻¹‖ := by
      rw [norm_inv]
      have h1 : ‖t‖ < 1 / (max R 0 + 1) := lt_of_lt_of_le ht (min_le_right _ _)
      have h2 : max R 0 + 1 < ‖t‖⁻¹ := by
        rw [lt_inv_comm₀ hRpos htnorm]
        rwa [one_div] at h1
      have h3 : R ≤ max R 0 := le_max_left _ _
      linarith
    have h1 := hR _ hsR
    rw [hexp _ hs, inv_inv] at h1
    rw [eval_sub (AbsConv.mul hrpos.le (AbsConv.polynomial hrpos.le Qr) (absConv_mono hconv hrpos.le hrρ))
      (AbsConv.polynomial hrpos.le Pr) hrpos.le ht.le,
      eval_mul hrpos.le (AbsConv.polynomial hrpos.le Qr) (absConv_mono hconv hrpos.le hrρ) ht.le,
      eval_polynomial hrpos.le _ ht.le, eval_polynomial hrpos.le _ ht.le,
      hQr, hPr, eval_reflect (le_max_right _ _) ht0, eval_reflect (le_max_left _ _) ht0,
      mul_assoc, h1, sub_self]
  have hmul : (Qr : PowerSeries ℂ) * φ = (Pr : PowerSeries ℂ) := sub_eq_zero.1 hzero
  exact eventualLinRec_of_mul_eq (reflect_ne_zero (le_max_right _ _) hq) hmul

/-- **A transform with a logarithmic tail is not rational at infinity.**

If `H(s) = ∑_k c_k s^{-k}` for large `s` and `c_k = C λ^k / k` from some point on, with
`C ≠ 0` and `λ ≠ 0`, then `H` is not rational.  This is the step the oval reduction needs:
coefficients proportional to `λ^k / k` are a logarithmic tail, and `H'` would have a simple
pole with nonzero residue. -/
theorem not_rationalAtInfty_of_log_tail {H : ℂ → ℂ} {φ : PowerSeries ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    (hconv : AbsConv φ ρ)
    (hexp : ∀ s : ℂ, ρ⁻¹ ≤ ‖s‖ → H s = eval φ s⁻¹)
    {C lam : ℂ} {k₀ : ℕ} (hC : C ≠ 0) (hlam : lam ≠ 0)
    (hc : ∀ k, k₀ ≤ k → PowerSeries.coeff k φ = C * lam ^ k / (k : ℂ)) :
    ¬ RationalAtInfty H := fun hrat =>
  not_eventualLinRec_log hC hlam hc (eventualLinRec_of_rationalAtInfty hρ hconv hexp hrat)

end SemialgMoments.RatRec

end
end

#print axioms SemialgMoments.RatRec.coeff_convolution_eq_zero
#print axioms SemialgMoments.RatRec.eventualLinRec_of_mul_eq
#print axioms SemialgMoments.RatRec.not_eventualLinRec_log
#print axioms SemialgMoments.RatRec.not_rational_log
#print axioms SemialgMoments.RatRec.eventualLinRec_range
#print axioms SemialgMoments.RatRec.eventualLinRec_of_range
#print axioms SemialgMoments.RatRec.eventualLinRec_of_eventually_zero
#print axioms SemialgMoments.RatRec.eventualLinRec_geom
#print axioms SemialgMoments.RatRec.not_eventualLinRec_harmonic
#print axioms SemialgMoments.RatRec.eval_reflect
#print axioms SemialgMoments.RatRec.reflect_ne_zero
#print axioms SemialgMoments.RatRec.eventualLinRec_of_rationalAtInfty
#print axioms SemialgMoments.RatRec.not_rationalAtInfty_of_log_tail
