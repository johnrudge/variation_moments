module

public import SemialgMoments.New.OvalMoment

/-!
# The sixfold oval: the last quartic is not a witness (survey Claim 8.2, oval half)

`notes/quadrature/three_levels_dec18.md`, §2 argues `δ_rat(Ω_{2h}) ≥ 5`.  Its trace arithmetic
(§2.1–§2.3) reduces a degree-four polynomial with rational transform to a single *exact witness
candidate*, equation (6):

  `f = (z+b)²((z+b)(w+e) - 2)`, `w = z̄`,

all of whose positive moments would have to vanish.  §2.4 then excludes (6) by computing
moments; the note delegates the `h = 3` computation to a script and an earlier audit of this
repository had the `h ≥ 4` second moment only numerically.  This file makes §2.4 exact.

## What is proved (all unconditional)

* `integral_lastQ_pow` — every power moment of (6) on every `Ω_{2h}` as a finite sum of the
  exact mixed moments `mu` of `New/OvalMoment.lean`.
* `integral_lastQ_one … integral_lastQ_four` — **the first four moments on the sixfold oval, in
  closed form** as polynomials in `b, e, d`.
* `lastQ_certificate` — the elimination: with `4be = 2 - 3d²` the moments 2, 3, 4 become
  `a₂X + c₂`, `a₃X + c₃`, `a₄X² + b₄X + c₄` in `X = b⁶`; the two resultants in `d` have gcd `d`
  resp. `d²`, with an explicit Bézout identity.  (The note: "their numerators have gcd one".)
* `lastQ_not_witness_three`, `not_isWitness_lastQuartic` — **(6) is not a witness on `O_d`**
  for `0 < |d| ≤ 1` and all complex `b, e`; `lastQ_conj_not_witness_three` for the candidate
  with `z` and `z̄` exchanged.
* `integral_lastQ_two_of_first`, `quartic_D_neg`, `lastQ_not_witness_of_ne` — for **every
  harmonic `2h ≥ 8`**: once the first moment vanishes (`b ≠ 0`) the second moment is
  `-π b⁴ (27d⁴ - 28d² - 4)/16`, which is nonzero for `|d| ≤ 1`.
* `lastQ_not_witness_four`, `lastQ_not_witness_five` — (6) is not a witness on `Ω_8`, `Ω_10`
  (`b = 0` included, via the exact `h`-th moment).
* `integral_quadCoord_pow_pos`, `quadCoord_not_eventually_zero` — the moments of order `6j` of
  the quadratic coordinate `z + c z̄²` are positive for all `j`: the positivity invoked in
  `cubic_traces_dec18.md` §4.3 and in the shifted-square case of §2.3.

## Guards

* `lastQ_zero_witness_disc`: at `d = 0` (the disc, `ovalH_zero`) the candidate with `b = 0`
  **is** a witness, so the hypothesis `d ≠ 0` cannot be dropped.
* For `b ≠ 0` and `2h ≥ 8` no hypothesis on `d` beyond `|d| ≤ 1` is needed, the disc included.

## What is not proved

The reduction to (6): the trace identity (4), the integrality condition (5), the pole-order
tables on the genus-two normalisation, the cubic count, and the leading-form theorem
(`LeadingFormClaim`).  For `2h ≥ 12` with `b = 0` the note's monotonicity argument for the
`h`-th moment is not formalised (the cases `h = 3, 4, 5` are done by exact computation).  No
hypothesis standing in for the reduction is introduced: given the theorems here, any such
hypothesis would be equivalent to `δ_rat(O_d) ≥ 5` itself, hence could not be shown non-vacuous.
-/

@[expose] public section
noncomputable section

namespace SemialgMoments.Oval

open MeasureTheory Set Complex

theorem mu3_0_0 (d : ℝ) : mu 3 d 0 0 = 1 := by
  simp [mu, fourierCoef, Finset.sum_range_succ, Nat.choose]
  try ring

theorem mu3_1_1 (d : ℝ) : mu 3 d 1 1 = (1/4) * d ^ 2 + (1/2) := by
  simp [mu, fourierCoef, Finset.sum_range_succ, Nat.choose]
  try ring

theorem mu3_2_2 (d : ℝ) : mu 3 d 2 2 = (1/2) * d ^ 2 + (1/3) := by
  simp [mu, fourierCoef, Finset.sum_range_succ, Nat.choose]
  try ring

theorem mu3_3_3 (d : ℝ) : mu 3 d 3 3 = (3/32) * d ^ 4 + (3/4) * d ^ 2 + (1/4) := by
  simp [mu, fourierCoef, Finset.sum_range_succ, Nat.choose]
  try ring

theorem mu3_4_4 (d : ℝ) : mu 3 d 4 4 = (3/8) * d ^ 4 + 1 * d ^ 2 + (1/5) := by
  simp [mu, fourierCoef, Finset.sum_range_succ, Nat.choose]
  try ring

theorem mu3_6_0 (d : ℝ) : mu 3 d 6 0 = (3/8) * d ^ 3 + (1/2) * d ^ 1 := by
  simp [mu, fourierCoef, Finset.sum_range_succ, Nat.choose]
  try ring

theorem mu3_7_1 (d : ℝ) : mu 3 d 7 1 = (1/16) * d ^ 5 + (3/4) * d ^ 3 + (1/2) * d ^ 1 := by
  simp [mu, fourierCoef, Finset.sum_range_succ, Nat.choose]
  try ring

theorem mu3_8_2 (d : ℝ) : mu 3 d 8 2 = (5/16) * d ^ 5 + (5/4) * d ^ 3 + (1/2) * d ^ 1 := by
  simp [mu, fourierCoef, Finset.sum_range_succ, Nat.choose]
  try ring

theorem mu3_9_3 (d : ℝ) : mu 3 d 9 3 = (5/128) * d ^ 7 + (15/16) * d ^ 5 + (15/8) * d ^ 3 + (1/2) * d ^ 1 := by
  simp [mu, fourierCoef, Finset.sum_range_succ, Nat.choose]
  try ring

theorem mu3_10_4 (d : ℝ) : mu 3 d 10 4 = (35/128) * d ^ 7 + (35/16) * d ^ 5 + (21/8) * d ^ 3 + (1/2) * d ^ 1 := by
  simp [mu, fourierCoef, Finset.sum_range_succ, Nat.choose]
  try ring

theorem mu3_12_0 (d : ℝ) : mu 3 d 12 0 = (15/64) * d ^ 6 + (5/4) * d ^ 4 + (3/4) * d ^ 2 := by
  simp [mu, fourierCoef, Finset.sum_range_succ, Nat.choose]
  try ring

theorem mu1_0_0 (d : ℝ) : mu 1 d 0 0 = 1 := by
  simp [mu, fourierCoef, Finset.sum_range_succ, Nat.choose]
  try ring

theorem mu1_1_1 (d : ℝ) : mu 1 d 1 1 = (1/4) * d ^ 2 + (1/2) := by
  simp [mu, fourierCoef, Finset.sum_range_succ, Nat.choose]
  try ring

theorem mu1_2_2 (d : ℝ) : mu 1 d 2 2 = (1/2) * d ^ 2 + (1/3) := by
  simp [mu, fourierCoef, Finset.sum_range_succ, Nat.choose]
  try ring

/-! ### The last quartic and the expansion of its powers -/

/-- The exact witness candidate (6) of `three_levels_dec18.md`, §2.3:
`f = (z+b)²((z+b)(w+e) - 2)` with `w = z̄`. -/
def lastQ (b e z : ℂ) : ℂ := (z + b) ^ 2 * ((z + b) * ((starRingEnd ℂ) z + e) - 2)

/-- The coefficient of `z^i w^j` contributed by the `k`-th binomial term of `f^m`. -/
def lastQCoef (b e : ℂ) (m k i j : ℕ) : ℂ :=
  (m.choose k : ℂ) * (-2) ^ (m - k) * ((2 * m + k).choose i : ℂ) * (k.choose j : ℂ)
    * b ^ (2 * m + k - i) * e ^ (k - j)

theorem lastQ_pow (b e z : ℂ) (m : ℕ) :
    lastQ b e z ^ m = ∑ k ∈ Finset.range (m + 1), ∑ i ∈ Finset.range (2 * m + k + 1),
      ∑ j ∈ Finset.range (k + 1), lastQCoef b e m k i j * (z ^ i * (starRingEnd ℂ) z ^ j) := by
  set w := (starRingEnd ℂ) z with hw
  have h0 : lastQ b e z = (z + b) ^ 3 * (w + e) + (-2) * (z + b) ^ 2 := by
    rw [lastQ]; ring
  rw [h0, add_pow]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkm : k ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
  have hpow : (z + b) ^ (2 * m + k) = ((z + b) ^ 3) ^ k * ((z + b) ^ 2) ^ (m - k) := by
    rw [← pow_mul, ← pow_mul, ← pow_add]; congr 1; omega
  calc ((z + b) ^ 3 * (w + e)) ^ k * ((-2) * (z + b) ^ 2) ^ (m - k) * (m.choose k : ℂ)
      = (m.choose k : ℂ) * (-2) ^ (m - k) * ((z + b) ^ (2 * m + k) * (w + e) ^ k) := by
        rw [hpow, mul_pow, mul_pow]; ring
    _ = (m.choose k : ℂ) * (-2) ^ (m - k) *
          ((∑ i ∈ Finset.range (2 * m + k + 1), z ^ i * b ^ (2 * m + k - i) *
              ((2 * m + k).choose i : ℂ)) *
            (∑ j ∈ Finset.range (k + 1), w ^ j * e ^ (k - j) * (k.choose j : ℂ))) := by
        rw [add_pow, add_pow]
    _ = _ := by
        rw [Finset.sum_mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [lastQCoef]; ring

/-- **Every power moment of the last quartic on `Ω_{2h}`**, as an explicit finite sum of the
exact mixed moments `mu`. -/
theorem integral_lastQ_pow (h : ℕ) {d : ℝ} (hd : |d| ≤ 1) (b e : ℂ) (m : ℕ) :
    ∫ z in ovalH h d, lastQ b e z ^ m
      = Real.pi * ∑ k ∈ Finset.range (m + 1), ∑ i ∈ Finset.range (2 * m + k + 1),
          ∑ j ∈ Finset.range (k + 1), lastQCoef b e m k i j * (mu h d i j : ℂ) := by
  simp_rw [lastQ_pow]
  have hint : ∀ (c : ℂ) (i j : ℕ), IntegrableOn
      (fun z : ℂ => c * (z ^ i * (starRingEnd ℂ) z ^ j)) (ovalH h d) := fun c i j =>
    integrableOn_ovalH h d
      (continuous_const.mul ((continuous_id.pow i).mul (Complex.continuous_conj.pow j)))
  rw [integral_finsetSum _ (fun k _ => integrable_finsetSum _ (fun i _ =>
    integrable_finsetSum _ (fun j _ => hint _ i j)))]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hint _ i j)),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => hint _ i j), Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_const_mul, integral_ovalH_eq_mu h hd]
  ring

/-! ### The first four moments on the sixfold oval, exactly -/

theorem mu3_zero (d : ℝ) {i j : ℕ} (hij : i % 6 ≠ j % 6) : mu 3 d i j = 0 :=
  mu_eq_zero d hij

theorem integral_lastQ_one {d : ℝ} (hd : |d| ≤ 1) (b e : ℂ) :
    ∫ z in ovalH 3 d, lastQ b e z ^ 1
      = Real.pi * (b ^ 2 * (4 * b * e + 3 * d ^ 2 - 2) / 4) := by
  rw [integral_lastQ_pow 3 hd]
  congr 1
  simp [Finset.sum_range_succ, lastQCoef, Nat.choose, mu3_zero, mu3_0_0, mu3_1_1]
  ring

theorem integral_lastQ_two {d : ℝ} (hd : |d| ≤ 1) (b e : ℂ) :
    ∫ z in ovalH 3 d, lastQ b e z ^ 2
      = Real.pi * ((8*b^6*e^2 + 24*b^5*d^2*e + 16*b^5*e + 20*b^4*d^2 - 8*b^4 + 3*d^3*e^2
          + 4*d*e^2) / 8) := by
  rw [integral_lastQ_pow 3 hd]
  congr 1
  simp [Finset.sum_range_succ, lastQCoef, Nat.choose, mu3_zero, mu3_0_0, mu3_1_1, mu3_2_2,
    mu3_6_0]
  ring

theorem integral_lastQ_three {d : ℝ} (hd : |d| ≤ 1) (b e : ℂ) :
    ∫ z in ovalH 3 d, lastQ b e z ^ 3
      = Real.pi * ((128*b^9*e^3 + 864*b^8*d^2*e^2 + 960*b^8*e^2 + 3840*b^7*d^2*e + 1008*b^6*d^4
          - 128*b^6 + 4032*b^3*d^3*e^3 + 5376*b^3*d*e^3 + 864*b^2*d^5*e^2 + 2304*b^2*d^3*e^2
          - 3840*b^2*d*e^2 + 312*b*d^5*e - 864*b*d^3*e + 960*b*d*e + 5*d^7 - 24*d^5 + 48*d^3
          - 64*d) / 128) := by
  rw [integral_lastQ_pow 3 hd]
  congr 1
  simp [Finset.sum_range_succ, lastQCoef, Nat.choose, mu3_zero, mu3_0_0, mu3_1_1, mu3_2_2,
    mu3_3_3, mu3_6_0, mu3_7_1, mu3_8_2, mu3_9_3]
  ring

theorem integral_lastQ_four {d : ℝ} (hd : |d| ≤ 1) (b e : ℂ) :
    ∫ z in ovalH 3 d, lastQ b e z ^ 4
      = Real.pi * ((64*b^12*e^4 + 768*b^11*d^2*e^3 + 1024*b^11*e^3 + 8448*b^10*d^2*e^2
          + 1536*b^10*e^2 + 5280*b^9*d^4*e + 7680*b^9*d^2*e - 768*b^9*e + 3960*b^8*d^4
          - 1728*b^8*d^2 + 64*b^8 + 22176*b^6*d^3*e^4 + 29568*b^6*d*e^4 + 12672*b^5*d^5*e^3
          + 63360*b^5*d^3*e^3 - 16896*b^5*d*e^3 + 27720*b^4*d^5*e^2 - 21600*b^4*d^3*e^2
          + 2880*b^4*d*e^2 + 2200*b^3*d^7*e - 3360*b^3*d^5*e + 768*b^3*d^3*e - 256*b^3*d*e
          + 55*b^2*d^7 - 168*b^2*d^5 + 144*b^2*d^3 + 64*b^2*d + 15*d^6*e^4 + 80*d^4*e^4
          + 48*d^2*e^4) / 64) := by
  rw [integral_lastQ_pow 3 hd]
  congr 1
  simp [Finset.sum_range_succ, lastQCoef, Nat.choose, mu3_zero, mu3_0_0, mu3_1_1, mu3_2_2,
    mu3_3_3, mu3_4_4, mu3_6_0, mu3_7_1, mu3_8_2, mu3_9_3, mu3_10_4, mu3_12_0]
  ring

/-! ### The last quartic is not a witness on the sixfold oval -/

/-- The elimination behind §2.4 for `b ≠ 0`, as a polynomial certificate: with
`4be = 2 - 3d²` (first moment) the second, third and fourth moments become
`a₂X + c₂ = 0`, `a₃X + c₃ = 0`, `a₄X² + b₄X + c₄ = 0` in `X = b⁶`, and the two resultants in `d`
are coprime up to a power of `d`. -/
theorem lastQ_certificate {d : ℝ} (hd0 : d ≠ 0) (b e : ℂ)
    (h1 : 4 * b * e + 3 * (d:ℂ) ^ 2 - 2 = 0)
    (h2 : 8*b^6*e^2 + 24*b^5*(d:ℂ)^2*e + 16*b^5*e + 20*b^4*(d:ℂ)^2 - 8*b^4 + 3*(d:ℂ)^3*e^2
        + 4*(d:ℂ)*e^2 = 0)
    (h3 : 128*b^9*e^3 + 864*b^8*(d:ℂ)^2*e^2 + 960*b^8*e^2 + 3840*b^7*(d:ℂ)^2*e
        + 1008*b^6*(d:ℂ)^4 - 128*b^6 + 4032*b^3*(d:ℂ)^3*e^3 + 5376*b^3*(d:ℂ)*e^3
        + 864*b^2*(d:ℂ)^5*e^2 + 2304*b^2*(d:ℂ)^3*e^2 - 3840*b^2*(d:ℂ)*e^2 + 312*b*(d:ℂ)^5*e
        - 864*b*(d:ℂ)^3*e + 960*b*(d:ℂ)*e + 5*(d:ℂ)^7 - 24*(d:ℂ)^5 + 48*(d:ℂ)^3 - 64*(d:ℂ) = 0)
    (h4 : 64*b^12*e^4 + 768*b^11*(d:ℂ)^2*e^3 + 1024*b^11*e^3 + 8448*b^10*(d:ℂ)^2*e^2
        + 1536*b^10*e^2 + 5280*b^9*(d:ℂ)^4*e + 7680*b^9*(d:ℂ)^2*e - 768*b^9*e
        + 3960*b^8*(d:ℂ)^4 - 1728*b^8*(d:ℂ)^2 + 64*b^8 + 22176*b^6*(d:ℂ)^3*e^4
        + 29568*b^6*(d:ℂ)*e^4 + 12672*b^5*(d:ℂ)^5*e^3 + 63360*b^5*(d:ℂ)^3*e^3
        - 16896*b^5*(d:ℂ)*e^3 + 27720*b^4*(d:ℂ)^5*e^2 - 21600*b^4*(d:ℂ)^3*e^2
        + 2880*b^4*(d:ℂ)*e^2 + 2200*b^3*(d:ℂ)^7*e - 3360*b^3*(d:ℂ)^5*e + 768*b^3*(d:ℂ)^3*e
        - 256*b^3*(d:ℂ)*e + 55*b^2*(d:ℂ)^7 - 168*b^2*(d:ℂ)^5 + 144*b^2*(d:ℂ)^3 + 64*b^2*(d:ℂ)
        + 15*(d:ℂ)^6*e^4 + 80*(d:ℂ)^4*e^4 + 48*(d:ℂ)^2*e^4 = 0) : False := by
  have E2 : (-216*(d:ℂ)^4 + 224*(d:ℂ)^2 + 32) * b ^ 6 + (27*(d:ℂ)^7 - 36*(d:ℂ)^3
      + 16*(d:ℂ)) = 0 := by
    linear_combination (16 * b ^ 2) * h2 - (32*b^7*e + 72*b^6*(d:ℂ)^2 + 80*b^6 + 12*b*(d:ℂ)^3*e
        + 16*b*(d:ℂ)*e - 9*(d:ℂ)^5 - 6*(d:ℂ)^3 + 8*(d:ℂ)) * h1
  have E3 : (27648*(d:ℂ)^6 - 119808*(d:ℂ)^4 + 86016*(d:ℂ)^2 + 8192) * b ^ 6 + (-77760*(d:ℂ)^9
      + 99392*(d:ℂ)^7 - 39936*(d:ℂ)^5 - 10752*(d:ℂ)^3 + 8192*(d:ℂ)) = 0 := by
    linear_combination (64 : ℂ) * h3 - (2048*b^8*e^2 + 12288*b^7*(d:ℂ)^2*e + 16384*b^7*e
        - 9216*b^6*(d:ℂ)^4 + 55296*b^6*(d:ℂ)^2 + 8192*b^6 + 64512*b^2*(d:ℂ)^3*e^2
        + 86016*b^2*(d:ℂ)*e^2 - 34560*b*(d:ℂ)^5*e + 4608*b*(d:ℂ)^3*e - 18432*b*(d:ℂ)*e
        + 25920*(d:ℂ)^7 - 15744*(d:ℂ)^5 + 2304*(d:ℂ)^3 + 6144*(d:ℂ)) * h1
  have E4 : (-77760*(d:ℂ)^8 + 244224*(d:ℂ)^6 - 1061376*(d:ℂ)^4 + 804864*(d:ℂ)^2
      + 50176) * (b ^ 6) ^ 2 + (427680*(d:ℂ)^11 - 2931456*(d:ℂ)^9 + 4597248*(d:ℂ)^7
      - 2394624*(d:ℂ)^5 + 225792*(d:ℂ)^3 + 100352*(d:ℂ)) * b ^ 6 + (1215*(d:ℂ)^14
      + 3240*(d:ℂ)^12 - 10152*(d:ℂ)^10 + 5472*(d:ℂ)^8 + 2928*(d:ℂ)^6 - 3328*(d:ℂ)^4
      + 768*(d:ℂ)^2) = 0 := by
    linear_combination (256 * b ^ 4) * h4 - (4096*b^15*e^3 + 46080*b^14*(d:ℂ)^2*e^2
        + 67584*b^14*e^2 - 34560*b^13*(d:ℂ)^4*e + 513024*b^13*(d:ℂ)^2*e + 132096*b^13*e
        + 25920*b^12*(d:ℂ)^6 - 64128*b^12*(d:ℂ)^4 + 648960*b^12*(d:ℂ)^2 + 16896*b^12
        + 1419264*b^9*(d:ℂ)^3*e^3 + 1892352*b^9*(d:ℂ)*e^3 - 253440*b^8*(d:ℂ)^5*e^2
        + 3345408*b^8*(d:ℂ)^3*e^2 - 135168*b^8*(d:ℂ)*e^2 + 190080*b^7*(d:ℂ)^7*e
        - 861696*b^7*(d:ℂ)^5*e + 391680*b^7*(d:ℂ)^3*e + 116736*b^7*(d:ℂ)*e - 142560*b^6*(d:ℂ)^9
        + 882112*b^6*(d:ℂ)^7 - 939648*b^6*(d:ℂ)^5 + 157440*b^6*(d:ℂ)^3 + 41984*b^6*(d:ℂ)
        + 960*b^3*(d:ℂ)^6*e^3 + 5120*b^3*(d:ℂ)^4*e^3 + 3072*b^3*(d:ℂ)^2*e^3
        - 720*b^2*(d:ℂ)^8*e^2 - 3360*b^2*(d:ℂ)^6*e^2 + 256*b^2*(d:ℂ)^4*e^2
        + 1536*b^2*(d:ℂ)^2*e^2 + 540*b*(d:ℂ)^10*e + 2160*b*(d:ℂ)^8*e - 1872*b*(d:ℂ)^6*e
        - 1024*b*(d:ℂ)^4*e + 768*b*(d:ℂ)^2*e - 405*(d:ℂ)^12 - 1350*(d:ℂ)^10 + 2484*(d:ℂ)^8
        - 168*(d:ℂ)^6 - 1088*(d:ℂ)^4 + 384*(d:ℂ)^2) * h1
  have N3 : ((16049664*d^13 - 35652096*d^11 + 27074560*d^9 - 8419328*d^7 - 442368*d^5
      + 409600*d^3 + 131072*d : ℝ) : ℂ) = 0 := by
    push_cast
    linear_combination (-216*(d:ℂ)^4 + 224*(d:ℂ)^2 + 32) * E3 - (27648*(d:ℂ)^6 - 119808*(d:ℂ)^4
        + 86016*(d:ℂ)^2 + 8192) * E2
  have N4 : ((2494229760*d^22 - 19471228416*d^20 + 39479851008*d^18 - 10097270784*d^16
      - 57235341312*d^14 + 77322338304*d^12 - 40370012160*d^10 + 7427981312*d^8 + 682295296*d^6
      - 203816960*d^4 - 37748736*d^2 : ℝ) : ℂ) = 0 := by
    push_cast
    linear_combination (-216*(d:ℂ)^4 + 224*(d:ℂ)^2 + 32) ^ 2 * E4
      - ((-77760*(d:ℂ)^8 + 244224*(d:ℂ)^6 - 1061376*(d:ℂ)^4 + 804864*(d:ℂ)^2
          + 50176) * (-216*(d:ℂ)^4 + 224*(d:ℂ)^2 + 32) * b ^ 6 - (-77760*(d:ℂ)^8
          + 244224*(d:ℂ)^6 - 1061376*(d:ℂ)^4 + 804864*(d:ℂ)^2 + 50176) * (27*(d:ℂ)^7
          - 36*(d:ℂ)^3 + 16*(d:ℂ))
          + (427680*(d:ℂ)^11 - 2931456*(d:ℂ)^9 + 4597248*(d:ℂ)^7 - 2394624*(d:ℂ)^5
              + 225792*(d:ℂ)^3 + 100352*(d:ℂ)) * (-216*(d:ℂ)^4 + 224*(d:ℂ)^2 + 32)) * E2
  have N3r : 16049664*d^13 - 35652096*d^11 + 27074560*d^9 - 8419328*d^7 - 442368*d^5
      + 409600*d^3 + 131072*d = 0 := by exact_mod_cast N3
  have N4r : 2494229760*d^22 - 19471228416*d^20 + 39479851008*d^18 - 10097270784*d^16
      - 57235341312*d^14 + 77322338304*d^12 - 40370012160*d^10 + 7427981312*d^8 + 682295296*d^6
      - 203816960*d^4 - 37748736*d^2 = 0 := by exact_mod_cast N4
  have hd2 : (389104750446672930696374854800885697688972800013004439552 : ℝ) * d ^ 2 = 0 := by
    linear_combination (-539780443069003065512531167080243820426017958554039315*d^18
        + 3946354674055782360673943617406088778963420317706975254*d^16
        - 6587656773518038130957159714634617274672941620605148212*d^14
        - 1085452787261970824749916134034034553842139997224239912*d^12
        + 11859503893682958037717784664222456125347247066431544688*d^10
        - 10859530596851491226704472883424027894342331040901226976*d^8
        + 3342341603065361167505634890089879248660912103177172544*d^6
        + 69242836364105596468291666646422848504399688543894656*d^4
        - 129290317771975495239809939025651212696833785917988864*d^2
        - 12373317356151410613372065459948701844157182095482880) * d * N3r
      + (3473334687911280481412471408073398320736067671952666*d^10
          - 5994587140643707123944341794872531570373659023232534*d^8
          + 2883094454669207717382797827341499785554026685159808*d^6
          - 384497648336333591037407400882646512735330400499280*d^4
          - 295559212436163395352483391379320148125603284923008*d^2
          - 53270663233655045366612493164467333311672819233792) * N4r
  rcases mul_eq_zero.1 hd2 with h | h
  · norm_num at h
  · exact hd0 (pow_eq_zero_iff (two_ne_zero) |>.1 h)

/-- **The last quartic is not an exact witness on the sixfold oval**: for `0 < |d| ≤ 1` and all
complex `b`, `e`, one of the first four moments of `f = (z+b)²((z+b)(z̄+e) - 2)` on
`O_d = {r² < 1 + d cos 6θ}` is nonzero.  This is §2.4 of `three_levels_dec18.md` for `h = 3`,
with every moment computed exactly rather than by the note's script.

The hypothesis `d ≠ 0` is necessary: see `lastQ_zero_witness_disc`. -/
theorem lastQ_not_witness_three {d : ℝ} (hd0 : d ≠ 0) (hd : |d| ≤ 1) (b e : ℂ) :
    ¬ ∀ m : ℕ, 1 ≤ m → m ≤ 4 → ∫ z in SemialgMoments.oval d, lastQ b e z ^ m = 0 := by
  intro hall
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have m1 := hall 1 le_rfl (by norm_num)
  have m2 := hall 2 (by norm_num) (by norm_num)
  have m3 := hall 3 (by norm_num) (by norm_num)
  have m4 := hall 4 (by norm_num) le_rfl
  rw [oval_eq_ovalH] at m1 m2 m3 m4
  rw [integral_lastQ_one hd] at m1
  rw [integral_lastQ_two hd] at m2
  rw [integral_lastQ_three hd] at m3
  rw [integral_lastQ_four hd] at m4
  have k1 := (mul_eq_zero.1 m1).resolve_left hπ
  have k2 := (mul_eq_zero.1 m2).resolve_left hπ
  have k3 := (mul_eq_zero.1 m3).resolve_left hπ
  have k4 := (mul_eq_zero.1 m4).resolve_left hπ
  by_cases hb : b = 0
  · subst hb
    have h3c : ((5 * d ^ 7 - 24 * d ^ 5 + 48 * d ^ 3 - 64 * d : ℝ) : ℂ) = 0 := by
      push_cast
      linear_combination 128 * k3
    have h3r : 5 * d ^ 7 - 24 * d ^ 5 + 48 * d ^ 3 - 64 * d = 0 := by exact_mod_cast h3c
    have ht : d ^ 2 ≤ 1 := by
      have := sq_le_sq' (abs_le.1 hd).1 (abs_le.1 hd).2
      simpa using this
    have hfac : d * (5 * (d ^ 2) ^ 3 - 24 * (d ^ 2) ^ 2 + 48 * d ^ 2 - 64) = 0 := by
      linear_combination h3r
    rcases mul_eq_zero.1 hfac with h | h
    · exact hd0 h
    · nlinarith [sq_nonneg d, sq_nonneg (d ^ 2), pow_le_one₀ (sq_nonneg d) ht (n := 3)]
  · have g1 : 4 * b * e + 3 * (d : ℂ) ^ 2 - 2 = 0 := by
      have hb2 : b ^ 2 ≠ 0 := pow_ne_zero 2 hb
      have : b ^ 2 * (4 * b * e + 3 * (d : ℂ) ^ 2 - 2) = 0 := by linear_combination 4 * k1
      exact (mul_eq_zero.1 this).resolve_left hb2
    exact lastQ_certificate hd0 b e g1 (by linear_combination 8 * k2)
      (by linear_combination 128 * k3) (by linear_combination 64 * k4)

/-- For `b ≠ 0` the hypothesis `d ≠ 0` is not needed on the sixfold oval either: on the disc the
first moment forces `be = 1/2` and the second is then `π b⁴/4`.  So the only common zero of the
moments at `d = 0` is `b = 0` (`lastQ_zero_witness_disc`). -/
theorem lastQ_not_witness_three_of_ne {d : ℝ} (hd : |d| ≤ 1) {b : ℂ} (hb : b ≠ 0) (e : ℂ) :
    ¬ ∀ m : ℕ, 1 ≤ m → m ≤ 4 → ∫ z in SemialgMoments.oval d, lastQ b e z ^ m = 0 := by
  by_cases hd0 : d = 0
  · subst hd0
    intro hall
    have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have m1 := hall 1 le_rfl (by norm_num)
    have m2 := hall 2 (by norm_num) (by norm_num)
    rw [oval_eq_ovalH] at m1 m2
    rw [integral_lastQ_one hd] at m1
    rw [integral_lastQ_two hd] at m2
    have k1 := (mul_eq_zero.1 m1).resolve_left hπ
    have k2 := (mul_eq_zero.1 m2).resolve_left hπ
    simp only [Complex.ofReal_zero] at k1 k2
    have g1 : 4 * b * e - 2 = 0 := by
      have : b ^ 2 * (4 * b * e - 2) = 0 := by linear_combination 4 * k1
      exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero 2 hb)
    have : 2 * b ^ 4 = 0 := by
      linear_combination 8 * k2 - (b ^ 4 * (2 * b * e + 5)) * g1
    exact pow_ne_zero 4 hb ((mul_eq_zero.1 this).resolve_left two_ne_zero)
  · exact lastQ_not_witness_three hd0 hd b e

/-! ### Harmonics `2h ≥ 8` -/

theorem mu_eq_zero_of_lt {h : ℕ} (d : ℝ) {i j : ℕ} (hi : i < 2 * h) (hj : j < 2 * h)
    (hne : i ≠ j) : mu h d i j = 0 :=
  mu_eq_zero d (by rwa [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj])

theorem mu_0_0 {h : ℕ} (hh : 1 ≤ h) (d : ℝ) : mu h d 0 0 = 1 := by
  rw [mu_diag_eq hh, mu1_0_0]

theorem mu_1_1 {h : ℕ} (hh : 1 ≤ h) (d : ℝ) : mu h d 1 1 = (1/4) * d ^ 2 + (1/2) := by
  rw [mu_diag_eq hh, mu1_1_1]

theorem mu_2_2 {h : ℕ} (hh : 1 ≤ h) (d : ℝ) : mu h d 2 2 = (1/2) * d ^ 2 + (1/3) := by
  rw [mu_diag_eq hh, mu1_2_2]

/-- The first moment of the last quartic, for every harmonic `2h ≥ 4`. -/
theorem integral_lastQ_one_gen {h : ℕ} (hh : 2 ≤ h) {d : ℝ} (hd : |d| ≤ 1) (b e : ℂ) :
    ∫ z in ovalH h d, lastQ b e z ^ 1
      = Real.pi * (b ^ 2 * (4 * b * e + 3 * d ^ 2 - 2) / 4) := by
  rw [integral_lastQ_pow h hd]
  congr 1
  have e00 := mu_0_0 (show 1 ≤ h by omega) d
  have e11 := mu_1_1 (show 1 ≤ h by omega) d
  have z : ∀ i j : ℕ, i < 4 → j < 4 → i ≠ j → mu h d i j = 0 := fun i j hi hj hne =>
    mu_eq_zero_of_lt d (by omega) (by omega) hne
  simp [Finset.sum_range_succ, lastQCoef, Nat.choose, e00, e11, z]
  ring

/-- **The second moment of the last quartic for harmonics `2h ≥ 8`**: only the angularly
constant part survives. -/
theorem integral_lastQ_two_gen {h : ℕ} (hh : 4 ≤ h) {d : ℝ} (hd : |d| ≤ 1) (b e : ℂ) :
    ∫ z in ovalH h d, lastQ b e z ^ 2
      = Real.pi * (b ^ 4 * (2 * b ^ 2 * e ^ 2 + 6 * b * d ^ 2 * e + 4 * b * e + 5 * d ^ 2 - 2)
          / 2) := by
  rw [integral_lastQ_pow h hd]
  congr 1
  have e00 := mu_0_0 (show 1 ≤ h by omega) d
  have e11 := mu_1_1 (show 1 ≤ h by omega) d
  have e22 := mu_2_2 (show 1 ≤ h by omega) d
  have z : ∀ i j : ℕ, i < 8 → j < 8 → i ≠ j → mu h d i j = 0 := fun i j hi hj hne =>
    mu_eq_zero_of_lt d (by omega) (by omega) hne
  simp [Finset.sum_range_succ, lastQCoef, Nat.choose, e00, e11, e22, z]
  ring

/-- **The fact the earlier audit had only numerically**: for harmonics `2h ≥ 8`, once the first
moment of the last quartic vanishes (`b ≠ 0`), its second moment is
`-π b⁴ (27d⁴ - 28d² - 4)/16 = π b⁴ D`, `D = (4 + 28d² - 27d⁴)/16`. -/
theorem integral_lastQ_two_of_first {h : ℕ} (hh : 4 ≤ h) {d : ℝ} (hd : |d| ≤ 1) {b : ℂ}
    (hb : b ≠ 0) (e : ℂ) (h1 : ∫ z in ovalH h d, lastQ b e z ^ 1 = 0) :
    ∫ z in ovalH h d, lastQ b e z ^ 2
      = -(Real.pi * b ^ 4 * ((27 * d ^ 4 - 28 * d ^ 2 - 4 : ℝ) : ℂ) / 16) := by
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  rw [integral_lastQ_one_gen (by omega) hd] at h1
  have k1 := (mul_eq_zero.1 h1).resolve_left hπ
  have g1 : 4 * b * e + 3 * (d : ℂ) ^ 2 - 2 = 0 := by
    have : b ^ 2 * (4 * b * e + 3 * (d : ℂ) ^ 2 - 2) = 0 := by linear_combination 4 * k1
    exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero 2 hb)
  rw [integral_lastQ_two_gen hh hd]
  push_cast
  linear_combination (Real.pi * b ^ 4 * (4 * b * e + 9 * (d : ℂ) ^ 2 + 10) / 16) * g1

/-- `27d⁴ - 28d² - 4 < 0` for `|d| ≤ 1`. -/
theorem quartic_D_neg {d : ℝ} (hd : |d| ≤ 1) : 27 * d ^ 4 - 28 * d ^ 2 - 4 < 0 := by
  have ht : d ^ 2 ≤ 1 := by
    have := sq_le_sq' (abs_le.1 hd).1 (abs_le.1 hd).2
    simpa using this
  nlinarith [sq_nonneg d, mul_nonneg (sq_nonneg d) (sub_nonneg.2 ht)]

/-- **For harmonics `2h ≥ 8` the last quartic with `b ≠ 0` is never a witness**: its first two
moments cannot both vanish, for any `|d| ≤ 1` (the disc `d = 0` included). -/
theorem lastQ_not_witness_of_ne {h : ℕ} (hh : 4 ≤ h) {d : ℝ} (hd : |d| ≤ 1) {b : ℂ}
    (hb : b ≠ 0) (e : ℂ) :
    ¬ ((∫ z in ovalH h d, lastQ b e z ^ 1 = 0) ∧ (∫ z in ovalH h d, lastQ b e z ^ 2 = 0)) := by
  rintro ⟨h1, h2⟩
  rw [integral_lastQ_two_of_first hh hd hb e h1] at h2
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hD : ((27 * d ^ 4 - 28 * d ^ 2 - 4 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (quartic_D_neg hd).ne
  have hne : Real.pi * b ^ 4 * ((27 * d ^ 4 - 28 * d ^ 2 - 4 : ℝ) : ℂ) / 16 ≠ 0 :=
    div_ne_zero (mul_ne_zero (mul_ne_zero hπ (pow_ne_zero 4 hb)) hD) (by norm_num)
  exact hne (neg_eq_zero.1 h2)

/-! ### `b = 0` for the harmonics `8` and `10` -/

theorem mu4_8_0 (d : ℝ) : mu 4 d 8 0 = (1/16) * d ^ 5 + (3/4) * d ^ 3 + (1/2) * d ^ 1 := by
  simp [mu, fourierCoef, Finset.sum_range_succ, Nat.choose]
  try ring

theorem mu4_9_1 (d : ℝ) : mu 4 d 9 1 = (5/16) * d ^ 5 + (5/4) * d ^ 3 + (1/2) * d ^ 1 := by
  simp [mu, fourierCoef, Finset.sum_range_succ, Nat.choose]
  try ring

theorem mu4_10_2 (d : ℝ) : mu 4 d 10 2 = (5/128) * d ^ 7 + (15/16) * d ^ 5 + (15/8) * d ^ 3 + (1/2) * d ^ 1 := by
  simp [mu, fourierCoef, Finset.sum_range_succ, Nat.choose]
  try ring

theorem mu4_11_3 (d : ℝ) : mu 4 d 11 3 = (35/128) * d ^ 7 + (35/16) * d ^ 5 + (21/8) * d ^ 3 + (1/2) * d ^ 1 := by
  simp [mu, fourierCoef, Finset.sum_range_succ, Nat.choose]
  try ring

theorem mu4_12_4 (d : ℝ) : mu 4 d 12 4 = (7/256) * d ^ 9 + (35/32) * d ^ 7 + (35/8) * d ^ 5 + (7/2) * d ^ 3 + (1/2) * d ^ 1 := by
  simp [mu, fourierCoef, Finset.sum_range_succ, Nat.choose]
  try ring

theorem mu5_10_0 (d : ℝ) : mu 5 d 10 0 = (5/16) * d ^ 5 + (5/4) * d ^ 3 + (1/2) * d ^ 1 := by
  simp [mu, fourierCoef, Finset.sum_range_succ, Nat.choose]
  try ring

theorem mu5_11_1 (d : ℝ) : mu 5 d 11 1 = (5/128) * d ^ 7 + (15/16) * d ^ 5 + (15/8) * d ^ 3 + (1/2) * d ^ 1 := by
  simp [mu, fourierCoef, Finset.sum_range_succ, Nat.choose]
  try ring

theorem mu5_12_2 (d : ℝ) : mu 5 d 12 2 = (35/128) * d ^ 7 + (35/16) * d ^ 5 + (21/8) * d ^ 3 + (1/2) * d ^ 1 := by
  simp [mu, fourierCoef, Finset.sum_range_succ, Nat.choose]
  try ring

theorem mu5_13_3 (d : ℝ) : mu 5 d 13 3 = (7/256) * d ^ 9 + (35/32) * d ^ 7 + (35/8) * d ^ 5 + (7/2) * d ^ 3 + (1/2) * d ^ 1 := by
  simp [mu, fourierCoef, Finset.sum_range_succ, Nat.choose]
  try ring

theorem mu5_14_4 (d : ℝ) : mu 5 d 14 4 = (63/256) * d ^ 9 + (105/32) * d ^ 7 + (63/8) * d ^ 5 + (9/2) * d ^ 3 + (1/2) * d ^ 1 := by
  simp [mu, fourierCoef, Finset.sum_range_succ, Nat.choose]
  try ring

theorem mu5_15_5 (d : ℝ) : mu 5 d 15 5 = (21/1024) * d ^ 11 + (315/256) * d ^ 9 + (525/64) * d ^ 7 + (105/8) * d ^ 5 + (45/8) * d ^ 3 + (1/2) * d ^ 1 := by
  simp [mu, fourierCoef, Finset.sum_range_succ, Nat.choose]
  try ring

theorem integral_lastQ_zero_four {d : ℝ} (hd : |d| ≤ 1) (e : ℂ) :
    ∫ z in ovalH 4 d, lastQ 0 e z ^ 4
      = Real.pi * ((d * (7 * d ^ 8 - 40 * d ^ 6 + 96 * d ^ 4 - 128 * d ^ 2 + 128) / 256 : ℝ) : ℂ)
      := by
  rw [integral_lastQ_pow 4 hd]
  congr 1
  have z : ∀ i j : ℕ, i % 8 ≠ j % 8 → mu 4 d i j = 0 := fun i j hne => mu_eq_zero d hne
  simp [Finset.sum_range_succ, lastQCoef, Nat.choose, z, mu4_8_0, mu4_9_1, mu4_10_2, mu4_11_3,
    mu4_12_4]
  ring

theorem integral_lastQ_zero_five {d : ℝ} (hd : |d| ≤ 1) (e : ℂ) :
    ∫ z in ovalH 5 d, lastQ 0 e z ^ 5
      = Real.pi * ((d * (21 * d ^ 10 - 140 * d ^ 8 + 400 * d ^ 6 - 640 * d ^ 4 + 640 * d ^ 2
          - 512) / 1024 : ℝ) : ℂ) := by
  rw [integral_lastQ_pow 5 hd]
  congr 1
  have z : ∀ i j : ℕ, i % 10 ≠ j % 10 → mu 5 d i j = 0 := fun i j hne => mu_eq_zero d hne
  simp [Finset.sum_range_succ, lastQCoef, Nat.choose, z, mu5_10_0, mu5_11_1, mu5_12_2, mu5_13_3,
    mu5_14_4, mu5_15_5]
  ring

theorem sq_le_one_of_abs_le {d : ℝ} (hd : |d| ≤ 1) : d ^ 2 ≤ 1 := by
  have := sq_le_sq' (abs_le.1 hd).1 (abs_le.1 hd).2
  simpa using this

/-- **The last quartic is not an exact witness on `Ω_8`**, `0 < |d| ≤ 1`. -/
theorem lastQ_not_witness_four {d : ℝ} (hd0 : d ≠ 0) (hd : |d| ≤ 1) (b e : ℂ) :
    ¬ ∀ m : ℕ, 1 ≤ m → m ≤ 4 → ∫ z in ovalH 4 d, lastQ b e z ^ m = 0 := by
  intro hall
  by_cases hb : b = 0
  · subst hb
    have m4 := hall 4 (by norm_num) le_rfl
    rw [integral_lastQ_zero_four hd] at m4
    have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have k := (mul_eq_zero.1 m4).resolve_left hπ
    have kr : d * (7 * d ^ 8 - 40 * d ^ 6 + 96 * d ^ 4 - 128 * d ^ 2 + 128) / 256 = 0 := by
      exact_mod_cast k
    have ht := sq_le_one_of_abs_le hd
    have hpos : 0 < 7 * d ^ 8 - 40 * d ^ 6 + 96 * d ^ 4 - 128 * d ^ 2 + 128 := by
      have h0 : 0 ≤ d ^ 2 := sq_nonneg d
      have e1 : 7 * d ^ 8 - 40 * d ^ 6 + 96 * d ^ 4 - 128 * d ^ 2 + 128
          = 7 * (d ^ 2) ^ 4 + (d ^ 2) ^ 2 * (96 - 40 * d ^ 2) + 128 * (1 - d ^ 2) := by ring
      rw [e1]
      have : 0 < (d ^ 2) ^ 4 := by positivity
      have h2 : 0 ≤ (d ^ 2) ^ 2 * (96 - 40 * d ^ 2) :=
        mul_nonneg (sq_nonneg _) (by linarith)
      nlinarith
    rcases mul_eq_zero.1 ((div_eq_zero_iff.1 kr).resolve_right (by norm_num)) with h | h
    · exact hd0 h
    · exact hpos.ne' h
  · exact lastQ_not_witness_of_ne (le_refl 4) hd hb e
      ⟨hall 1 le_rfl (by norm_num), hall 2 (by norm_num) (by norm_num)⟩

/-- **The last quartic is not an exact witness on `Ω_10`**, `0 < |d| ≤ 1`. -/
theorem lastQ_not_witness_five {d : ℝ} (hd0 : d ≠ 0) (hd : |d| ≤ 1) (b e : ℂ) :
    ¬ ∀ m : ℕ, 1 ≤ m → m ≤ 5 → ∫ z in ovalH 5 d, lastQ b e z ^ m = 0 := by
  intro hall
  by_cases hb : b = 0
  · subst hb
    have m5 := hall 5 (by norm_num) le_rfl
    rw [integral_lastQ_zero_five hd] at m5
    have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have k := (mul_eq_zero.1 m5).resolve_left hπ
    have kr : d * (21 * d ^ 10 - 140 * d ^ 8 + 400 * d ^ 6 - 640 * d ^ 4 + 640 * d ^ 2 - 512)
        / 1024 = 0 := by exact_mod_cast k
    have ht := sq_le_one_of_abs_le hd
    have hneg : 21 * d ^ 10 - 140 * d ^ 8 + 400 * d ^ 6 - 640 * d ^ 4 + 640 * d ^ 2 - 512 < 0 := by
      have h0 : 0 ≤ d ^ 2 := sq_nonneg d
      set t := d ^ 2 with htdef
      have e1 : 21 * d ^ 10 - 140 * d ^ 8 + 400 * d ^ 6 - 640 * d ^ 4 + 640 * d ^ 2 - 512
          = 21 * t ^ 5 - 140 * t ^ 4 + 400 * t ^ 3 - 640 * t ^ 2 + 640 * t - 512 := by
        rw [htdef]; ring
      rw [e1]
      have t2 : t ^ 2 ≤ t := by nlinarith
      have t3 : t ^ 3 ≤ t ^ 2 := by nlinarith [sq_nonneg t]
      have t4 : t ^ 4 ≤ t ^ 3 := by nlinarith [pow_nonneg h0 3]
      have t5 : t ^ 5 ≤ t ^ 4 := by nlinarith [pow_nonneg h0 4]
      have p4 : 0 ≤ t ^ 4 := pow_nonneg h0 4
      nlinarith
    rcases mul_eq_zero.1 ((div_eq_zero_iff.1 kr).resolve_right (by norm_num)) with h | h
    · exact hd0 h
    · exact hneg.ne h
  · exact lastQ_not_witness_of_ne (by norm_num) hd hb e
      ⟨hall 1 le_rfl (by norm_num), hall 2 (by norm_num) (by norm_num)⟩

/-! ### Guards: the disc, and the exchanged candidate -/

/-- At `d = 0` every oval is the unit disc. -/
theorem ovalH_zero (h : ℕ) : ovalH h 0 = Metric.ball (0 : ℂ) 1 := by
  ext z
  simp only [ovalH, Set.mem_ofPred_eq, zero_mul, add_zero, Metric.mem_ball, dist_zero_right]
  constructor
  · rintro (rfl | hlt)
    · simp
    · by_contra hge
      have h1 : 1 ≤ ‖z‖ := not_lt.1 hge
      have : ‖z‖ ^ (2 * h) ≤ ‖z‖ ^ (2 * h + 2) := pow_le_pow_right₀ h1 (by omega)
      linarith
  · intro hlt
    by_cases h0 : z = 0
    · exact Or.inl h0
    · right
      have hpos : 0 < ‖z‖ := norm_pos_iff.2 h0
      have : ‖z‖ ^ (2 * h + 2) = ‖z‖ ^ (2 * h) * ‖z‖ ^ 2 := by ring
      rw [this]
      have h2 : ‖z‖ ^ 2 < 1 := by nlinarith
      nlinarith [pow_pos hpos (2 * h)]

theorem mu_zero_param {h : ℕ} {i j : ℕ} (hij : i ≠ j) : mu h 0 i j = 0 := by
  rw [mu]
  split_ifs
  · rw [fourierCoef, Finset.sum_eq_zero, zero_div]
    intro n _
    refine Finset.sum_eq_zero fun k hk => ?_
    split_ifs with hc
    · rcases Nat.eq_zero_or_pos n with rfl | hn
      · have hk0 : k = 0 := by simpa using hk
        subst hk0
        exfalso
        apply hij
        have : (i : ℤ) = j := by
          simp at hc
          linarith
        exact_mod_cast this
      · simp [hn.ne']
    · rfl
  · rfl

/-- **Guard: `d ≠ 0` is necessary.**  On the disc (`d = 0`) the candidate with `b = 0`,
`f = z²(z(z̄+e) - 2)`, *is* an exact witness: all its positive moments vanish.  So
`lastQ_not_witness_three` fails at `d = 0`, as it must — the disc has `δ = 1`. -/
theorem lastQ_zero_witness_disc (h : ℕ) (e : ℂ) (m : ℕ) (hm : 1 ≤ m) :
    ∫ z in ovalH h 0, lastQ 0 e z ^ m = 0 := by
  rw [integral_lastQ_pow h (by simp)]
  refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun k hk => Finset.sum_eq_zero fun i hi =>
    Finset.sum_eq_zero fun j hj => ?_)
  have hi' : i ≤ 2 * m + k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  have hj' : j ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  rcases Nat.lt_or_ge i (2 * m + k) with hlt | hge
  · have : (0 : ℂ) ^ (2 * m + k - i) = 0 := zero_pow (by omega)
    simp [lastQCoef, this]
  · rw [mu_zero_param (by omega)]
    simp

theorem conj_mem_ovalH {h : ℕ} {d : ℝ} {z : ℂ} :
    (starRingEnd ℂ) z ∈ ovalH h d ↔ z ∈ ovalH h d := by
  simp only [ovalH, Set.mem_ofPred_eq, map_eq_zero, RCLike.norm_conj]
  rw [← map_pow, Complex.conj_re]

/-- The oval is symmetric under complex conjugation, so the candidate with the roles of `z` and
`z̄` exchanged ("exchange … as necessary" in §2.3) has the same moments. -/
theorem integral_ovalH_comp_conj (h : ℕ) (d : ℝ) (F : ℂ → ℂ) :
    ∫ z in ovalH h d, F ((starRingEnd ℂ) z) = ∫ z in ovalH h d, F z := by
  have hmp : MeasurePreserving (Complex.conjLIE : ℂ → ℂ) volume volume :=
    Complex.conjLIE.measurePreserving
  have h1 := hmp.setIntegral_preimage_emb Complex.conjLIE.toHomeomorph.measurableEmbedding
    F (ovalH h d)
  have hpre : (Complex.conjLIE : ℂ → ℂ) ⁻¹' (ovalH h d) = ovalH h d := by
    ext z
    exact conj_mem_ovalH
  rw [hpre] at h1
  exact h1

/-- The exchanged candidate `(z̄+b)²((z̄+b)(z+e) - 2)` is not a witness on the sixfold oval
either. -/
theorem lastQ_conj_not_witness_three {d : ℝ} (hd0 : d ≠ 0) (hd : |d| ≤ 1) (b e : ℂ) :
    ¬ ∀ m : ℕ, 1 ≤ m → m ≤ 4 →
      ∫ z in SemialgMoments.oval d, lastQ b e ((starRingEnd ℂ) z) ^ m = 0 := by
  intro hall
  refine lastQ_not_witness_three hd0 hd b e fun m h1 h4 => ?_
  rw [oval_eq_ovalH, ← integral_ovalH_comp_conj 3 d (fun z => lastQ b e z ^ m)]
  exact hall m h1 h4

/-! ### The statement in terms of `IsWitness` -/

/-- The coordinate `w = x - iy` as a plane polynomial. -/
def Wpoly : MvPolynomial (Fin 2) ℂ :=
  MvPolynomial.X 0 - MvPolynomial.C Complex.I * MvPolynomial.X 1

theorem evC_Wpoly (z : ℂ) : evC Wpoly z = (starRingEnd ℂ) z := by
  have h1 : ((1 : Fin 2) = 0) = False := by simp
  simp only [evC, Wpoly, map_sub, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C,
    h1, ite_false]
  apply Complex.ext <;> simp

/-- The last quartic (6) of `three_levels_dec18.md` as a plane polynomial. -/
def lastQuartic (b e : ℂ) : MvPolynomial (Fin 2) ℂ :=
  (Zpoly + MvPolynomial.C b) ^ 2 *
    ((Zpoly + MvPolynomial.C b) * (Wpoly + MvPolynomial.C e) - 2)

theorem evC_lastQuartic (b e z : ℂ) : evC (lastQuartic b e) z = lastQ b e z := by
  have hZ : (MvPolynomial.eval fun i : Fin 2 => if i = 0 then (z.re : ℂ) else (z.im : ℂ)) Zpoly
      = z := evC_Zpoly z
  have hW : (MvPolynomial.eval fun i : Fin 2 => if i = 0 then (z.re : ℂ) else (z.im : ℂ)) Wpoly
      = (starRingEnd ℂ) z := evC_Wpoly z
  simp only [lastQuartic, evC, map_mul, map_pow, map_add, map_sub, MvPolynomial.eval_C, hZ, hW,
    lastQ]
  simp

/-- **Survey Claim 8.2, oval half, the final step**: the one quartic that the trace arithmetic
of `three_levels_dec18.md` §2.3 does not exclude is not a witness on `O_d`, `0 < d < 1`. -/
theorem not_isWitness_lastQuartic {d : ℝ} (hd0 : 0 < d) (hd1 : d < 1) (b e : ℂ) :
    ¬ IsWitness (SemialgMoments.oval d) (lastQuartic b e) := by
  rintro ⟨-, hw⟩
  refine lastQ_not_witness_three hd0.ne' (abs_le.2 ⟨by linarith, hd1.le⟩) b e fun m h1 _ => ?_
  have := hw m h1
  simp_rw [evC_lastQuartic] at this
  exact this

/-! ### The quadratic coordinate `z + c z̄²` has no eventually vanishing moments -/

theorem fourierCoef_nonneg (h N : ℕ) (a : ℤ) {d : ℝ} (hd : 0 ≤ d) : 0 ≤ fourierCoef h N a d := by
  rw [fourierCoef]
  refine Finset.sum_nonneg fun n _ => Finset.sum_nonneg fun k _ => ?_
  split_ifs
  · positivity
  · exact le_rfl

theorem mu_nonneg (h : ℕ) {d : ℝ} (hd : 0 ≤ d) (i j : ℕ) : 0 ≤ mu h d i j := by
  rw [mu]
  split_ifs
  · exact div_nonneg (fourierCoef_nonneg h _ _ hd) (Nat.cast_nonneg _)
  · exact le_rfl

theorem one_le_fourierCoef_zero (h N : ℕ) {d : ℝ} (hd : 0 ≤ d) : 1 ≤ fourierCoef h N 0 d := by
  rw [fourierCoef]
  have hterm : ∀ n ∈ Finset.range (N + 1), 0 ≤ ∑ k ∈ Finset.range (n + 1),
      if (0 : ℤ) + 2 * h * (2 * (k : ℤ) - n) = 0 then
        (N.choose n : ℝ) * (n.choose k : ℝ) * (d / 2) ^ n else 0 := by
    intro n _
    refine Finset.sum_nonneg fun k _ => ?_
    split_ifs
    · positivity
    · exact le_rfl
  have h0 := Finset.single_le_sum hterm (Finset.mem_range.2 (Nat.succ_pos N))
  refine le_trans ?_ h0
  simp

/-- The diagonal moments `⟨|z|^{2i}⟩` are positive. -/
theorem mu_diag_pos (h : ℕ) {d : ℝ} (hd : 0 ≤ d) (i : ℕ) : 0 < mu h d i i := by
  rw [mu]
  split_ifs with hp
  · rw [sub_self]
    exact div_pos (lt_of_lt_of_le one_pos (one_le_fourierCoef_zero h _ hd)) (by positivity)
  · omega

/-- **The moments of order `6j` of the quadratic coordinate `g = z + c z̄²` on the sixfold oval
are positive**, for every real `c ≠ 0` and every `0 ≤ d ≤ 1`.  This is the positivity used twice
in the notes (`cubic_traces_dec18.md` §4.3 and the shifted-square case of
`three_levels_dec18.md` §2.3, where `c = ±√(2/d)`): in the expansion of `g^{6j}` only the terms
`z^a z̄^{2(6j-a)}` with `a` even survive, all with nonnegative coefficient and nonnegative
moment, and the diagonal term `a = 4j` is strictly positive. -/
theorem integral_quadCoord_pow_pos {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d ≤ 1) {c : ℝ} (hc : c ≠ 0)
    (j : ℕ) :
    ∃ t : ℝ, 0 < t ∧
      ∫ z in SemialgMoments.oval d, (z + c * (starRingEnd ℂ) z ^ 2) ^ (6 * j) = (t : ℂ) := by
  have hd : |d| ≤ 1 := abs_le.2 ⟨by linarith, hd1⟩
  set n := 6 * j with hn
  set T : ℝ := ∑ a ∈ Finset.range (n + 1),
    (n.choose a : ℝ) * c ^ (n - a) * mu 3 d a (2 * (n - a)) with hT
  have hint : ∀ (k : ℂ) (a b : ℕ), IntegrableOn
      (fun z : ℂ => k * (z ^ a * (starRingEnd ℂ) z ^ b)) (ovalH 3 d) := fun k a b =>
    integrableOn_ovalH 3 d
      (continuous_const.mul ((continuous_id.pow a).mul (Complex.continuous_conj.pow b)))
  have hI : ∫ z in SemialgMoments.oval d, (z + c * (starRingEnd ℂ) z ^ 2) ^ n
      = ((Real.pi * T : ℝ) : ℂ) := by
    rw [oval_eq_ovalH]
    have hexp : ∀ z : ℂ, (z + c * (starRingEnd ℂ) z ^ 2) ^ n
        = ∑ a ∈ Finset.range (n + 1), ((n.choose a : ℂ) * (c : ℂ) ^ (n - a)) *
            (z ^ a * (starRingEnd ℂ) z ^ (2 * (n - a))) := by
      intro z
      rw [add_pow]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [mul_pow, ← pow_mul]; ring
    simp_rw [hexp]
    rw [integral_finsetSum _ (fun a _ => hint _ _ _), hT]
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [integral_const_mul, integral_ovalH_eq_mu 3 hd]
    ring
  refine ⟨Real.pi * T, mul_pos Real.pi_pos ?_, hI⟩
  have hnonneg : ∀ a ∈ Finset.range (n + 1),
      0 ≤ (n.choose a : ℝ) * c ^ (n - a) * mu 3 d a (2 * (n - a)) := by
    intro a ha
    have han : a ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 ha)
    rcases Nat.even_or_odd (n - a) with hev | hodd
    · exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hev.pow_nonneg c)) (mu_nonneg 3 hd0 _ _)
    · rw [mu_eq_zero (h := 3) d (by
        obtain ⟨q, hq⟩ := hodd
        omega), mul_zero]
  have h4 : 4 * j ∈ Finset.range (n + 1) := Finset.mem_range.2 (by omega)
  refine Finset.sum_pos' hnonneg ⟨4 * j, h4, ?_⟩
  have e1 : n - 4 * j = 2 * j := by omega
  rw [e1, show 2 * (2 * j) = 4 * j from by ring]
  refine mul_pos (mul_pos ?_ ?_) (mu_diag_pos 3 hd0 _)
  · exact_mod_cast Nat.choose_pos (by omega)
  · rw [pow_mul]; positivity

/-- In particular the moments of `z + c z̄²` on the sixfold oval do not vanish eventually. -/
theorem quadCoord_not_eventually_zero {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d ≤ 1) {c : ℝ} (hc : c ≠ 0) :
    ¬ ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m →
      ∫ z in SemialgMoments.oval d, (z + c * (starRingEnd ℂ) z ^ 2) ^ m = 0 := by
  rintro ⟨m₀, hm⟩
  obtain ⟨t, ht, heq⟩ := integral_quadCoord_pow_pos hd0 hd1 hc m₀
  rw [hm (6 * m₀) (by omega)] at heq
  exact ht.ne (by exact_mod_cast heq)

end SemialgMoments.Oval

end
end
