module

public import SemialgMoments.New.ArithVarMain

/-!
# Proposition `gap`: the lower bound

For `Δ_q(t) = 2πi A (log(1+t))^q`, continue two branches with difference `Δ_q` to the ray
`s(r) = -1 - r`, i.e. `t = -1/(1+r)`.  There `log(1+t)` continues to `log r - log(1+r) + c` with
`c = 2πi N`, and Corollary `rays`(2) puts `t Δ_q/(2πi)` in `ℐ_{n-1}` as a germ in `r`.  This file
proves the rest of the argument: **if `r ↦ -(1+r)⁻¹ A (log r - log(1+r) + c)^q` lies in `ℐ_m`
(with the mass bound `MassHyp m`), then `q ≤ m` and `A ∈ 𝒮_{m-q}`** (`gap_core`), by Proposition
`moving` applied to the expansion `-A (log r + c)^q + O(r^{1/2})`.  Hence `n ≥ q + 1 + ℓ(A)`
(`gap_lower`).
-/

@[expose] public section
noncomputable section

namespace SemialgMoments.ArithVar

open Complex Filter Topology Set MeasureTheory Asymptotics

/-- The germ `t Δ_q(t)/(2πi)` on the ray `t = -1/(1+r)`. -/
def gapGerm (A c : ℂ) (q : ℕ) (r : ℝ) : ℂ :=
  -((1 + r : ℝ) : ℂ)⁻¹ * A * (((Real.log r : ℝ) : ℂ) - ((Real.log (1 + r) : ℝ) : ℂ) + c) ^ q

theorem norm_pow_sub_pow_le {a b : ℂ} {Y : ℝ} (ha : ‖a‖ ≤ Y) (hb : ‖b‖ ≤ Y) (q : ℕ) :
    ‖a ^ q - b ^ q‖ ≤ q * Y ^ (q - 1) * ‖a - b‖ := by
  have hY : 0 ≤ Y := (norm_nonneg _).trans ha
  rw [← geom_sum₂_mul, norm_mul]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  refine (norm_sum_le _ _).trans ?_
  calc ∑ i ∈ Finset.range q, ‖a ^ i * b ^ (q - 1 - i)‖
      ≤ ∑ _i ∈ Finset.range q, Y ^ (q - 1) := Finset.sum_le_sum fun i hi => by
        rw [norm_mul, norm_pow, norm_pow]
        have hi' : i + (q - 1 - i) = q - 1 := by
          have := Finset.mem_range.1 hi; omega
        calc ‖a‖ ^ i * ‖b‖ ^ (q - 1 - i) ≤ Y ^ i * Y ^ (q - 1 - i) :=
              mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) ha _)
                (pow_le_pow_left₀ (norm_nonneg _) hb _) (by positivity) (by positivity)
          _ = Y ^ (q - 1) := by rw [← pow_add, hi']
    _ = q * Y ^ (q - 1) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

theorem gap_tendsto (q : ℕ) {K : ℝ} (hK : 0 ≤ K) :
    Tendsto (fun r : ℝ => r ^ (1 / 2 : ℝ) * (|Real.log r| + K) ^ q) (𝓝[>] 0) (𝓝 0) := by
  set s : ℝ := 1 / (2 * ((q : ℝ) + 1)) with hs
  have hs0 : 0 < s := by positivity
  have hrs : Tendsto (fun r : ℝ => r ^ s) (𝓝[>] 0) (𝓝 0) := by
    have := (Real.continuousAt_rpow_const 0 s (Or.inr hs0.le)).tendsto
    rw [Real.zero_rpow hs0.ne'] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hg : Tendsto (fun r : ℝ => (|Real.log r| + K) * r ^ s) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun r : ℝ => |Real.log r * r ^ s|) (𝓝[>] 0) (𝓝 0) := by
      simpa using (tendsto_log_mul_rpow_nhdsGT_zero hs0).abs
    have h2 := h1.add (hrs.const_mul K)
    simp only [mul_zero, add_zero] at h2
    refine h2.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (le_of_lt hr) s)]; ring
  have h3 := (hg.pow q).mul hrs
  rw [mul_zero] at h3
  refine h3.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hr0 : 0 < r := hr
  rw [mul_pow, mul_assoc, ← Real.rpow_natCast (r ^ s) q, ← Real.rpow_mul hr0.le,
    ← Real.rpow_add hr0]
  have : s * q + s = 1 / 2 := by rw [hs]; field_simp
  rw [this, mul_comm]

theorem gap_isBigO (A c : ℂ) (q : ℕ) :
    (fun r : ℝ => gapGerm A c q r - (-A) * (((Real.log r : ℝ) : ℂ) + c) ^ q)
      =O[𝓝[>] 0] fun r : ℝ => r ^ (1 / 2 : ℝ) := by
  have ht := gap_tendsto q (K := ‖c‖ + 1) (by positivity)
  refine IsBigO.of_bound (‖A‖ * ((q : ℝ) + 1)) ?_
  filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num),
    ht.eventually (ge_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with r hr hr1 hle
  have hr0 : 0 < r := hr
  set Y : ℝ := |Real.log r| + (‖c‖ + 1) with hY
  have hY1 : 1 ≤ Y := by rw [hY]; linarith [abs_nonneg (Real.log r), norm_nonneg c]
  set X : ℂ := ((Real.log r : ℝ) : ℂ) + c with hX
  set ℓ : ℂ := ((Real.log (1 + r) : ℝ) : ℂ) with hℓ
  have hℓ0 : 0 ≤ Real.log (1 + r) := Real.log_nonneg (by linarith)
  have hℓr : Real.log (1 + r) ≤ r := by linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + r)]
  have hℓn : ‖ℓ‖ ≤ r := by rw [hℓ, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hℓ0]; exact hℓr
  have hXn : ‖X‖ ≤ Y := by
    rw [hX, hY]; refine (norm_add_le _ _).trans ?_
    rw [Complex.norm_real, Real.norm_eq_abs]; linarith
  have hXℓ : ‖X - ℓ‖ ≤ Y := by
    refine (norm_sub_le _ _).trans ?_
    rw [hY] at hXn ⊢
    have : ‖X‖ ≤ |Real.log r| + ‖c‖ := by
      rw [hX]; refine (norm_add_le _ _).trans ?_; rw [Complex.norm_real, Real.norm_eq_abs]
    linarith [hℓn, hr1.2]
  have hinv : ‖((1 + r : ℝ) : ℂ)⁻¹‖ ≤ 1 := by
    rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
    exact inv_le_one_of_one_le₀ (by linarith)
  have hinv1 : ‖((1 + r : ℝ) : ℂ)⁻¹ - 1‖ ≤ r := by
    have e0 : (1 + r)⁻¹ - 1 = -(r / (1 + r)) := by field_simp; ring
    have e : ((1 + r : ℝ) : ℂ)⁻¹ - 1 = (((1 + r)⁻¹ - 1 : ℝ) : ℂ) := by push_cast; ring
    rw [e, Complex.norm_real, Real.norm_eq_abs, e0, abs_neg, abs_of_pos (by positivity)]
    rw [div_le_iff₀ (by linarith)]; nlinarith
  have hkey : gapGerm A c q r - (-A) * X ^ q =
      -A * (((1 + r : ℝ) : ℂ)⁻¹ * ((X - ℓ) ^ q - X ^ q) + (((1 + r : ℝ) : ℂ)⁻¹ - 1) * X ^ q) := by
    simp only [gapGerm, hX, hℓ]; ring
  have hD : ‖((1 + r : ℝ) : ℂ)⁻¹ * ((X - ℓ) ^ q - X ^ q) + (((1 + r : ℝ) : ℂ)⁻¹ - 1) * X ^ q‖
      ≤ ((q : ℝ) + 1) * r * Y ^ q := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_pow]
    have h1 := norm_pow_sub_pow_le hXℓ hXn q
    rw [sub_sub_cancel_left, norm_neg] at h1
    have hYq : Y ^ (q - 1) ≤ Y ^ q := pow_le_pow_right₀ hY1 (Nat.sub_le q 1)
    have hXq : ‖X‖ ^ q ≤ Y ^ q := pow_le_pow_left₀ (norm_nonneg _) hXn q
    have hYp : 0 ≤ Y ^ q := by positivity
    calc ‖((1 + r : ℝ) : ℂ)⁻¹‖ * ‖(X - ℓ) ^ q - X ^ q‖ + ‖((1 + r : ℝ) : ℂ)⁻¹ - 1‖ * ‖X‖ ^ q
        ≤ 1 * (q * Y ^ q * r) + r * Y ^ q := by
          have h' : ‖(X - ℓ) ^ q - X ^ q‖ ≤ q * Y ^ q * r :=
            calc ‖(X - ℓ) ^ q - X ^ q‖ ≤ q * Y ^ (q - 1) * ‖ℓ‖ := h1
              _ ≤ q * Y ^ q * r := by gcongr
          exact add_le_add (mul_le_mul hinv h' (norm_nonneg _) zero_le_one)
            (mul_le_mul hinv1 hXq (by positivity) hr0.le)
      _ = ((q : ℝ) + 1) * r * Y ^ q := by ring
  have hsq : r = r ^ (1 / 2 : ℝ) * r ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_add hr0]; norm_num
  rw [hkey, norm_mul, norm_neg, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hr0.le _)]
  calc ‖A‖ * ‖((1 + r : ℝ) : ℂ)⁻¹ * ((X - ℓ) ^ q - X ^ q) + (((1 + r : ℝ) : ℂ)⁻¹ - 1) * X ^ q‖
      ≤ ‖A‖ * (((q : ℝ) + 1) * r * Y ^ q) := mul_le_mul_of_nonneg_left hD (norm_nonneg _)
    _ = ‖A‖ * ((q : ℝ) + 1) * r ^ (1 / 2 : ℝ) * (r ^ (1 / 2 : ℝ) * Y ^ q) := by
        rw [show ((q : ℝ) + 1) * r * Y ^ q =
          ((q : ℝ) + 1) * (r ^ (1 / 2 : ℝ) * r ^ (1 / 2 : ℝ)) * Y ^ q by rw [← hsq]]
        ring
    _ ≤ ‖A‖ * ((q : ℝ) + 1) * r ^ (1 / 2 : ℝ) * 1 := by
        gcongr
    _ = ‖A‖ * ((q : ℝ) + 1) * r ^ (1 / 2 : ℝ) := mul_one _

/-- **Proposition `gap`, the core of the lower bound.** -/
theorem gap_core {m q : ℕ} {A c : ℂ} (hA : A ≠ 0) (hM : MassHyp m) (h : InI m (gapGerm A c q)) :
    q ≤ m ∧ A ∈ saSpan (m - q) := by
  classical
  obtain ⟨K, hK⟩ := h
  have hMB := hM K _ hK
  set T : Finset (ℚ × ℕ) := (Finset.range (q + 1)).image fun j : ℕ => ((0 : ℚ), j) with hT
  set a : ℚ × ℕ → ℂ := fun p => -A * ((q.choose p.2 : ℕ) : ℂ) * c ^ (q - p.2) with ha
  have hnil : ∀ r : ℝ, nilR T a r = (-A) * (((Real.log r : ℝ) : ℂ) + c) ^ q := fun r => by
    unfold nilR
    rw [hT, Finset.sum_image (fun x _ y _ h => (Prod.mk.inj h).2), add_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [ha, Rat.cast_zero, Real.rpow_zero, Complex.ofReal_one, mul_one]
    ring
  have hexp : (fun r : ℝ => gapGerm A c q r - nilR T a r) =O[𝓝[>] (0 : ℝ)]
      fun r : ℝ => r ^ (((0 : ℚ) : ℝ) + 1 / 2) := by
    simp only [hnil, Rat.cast_zero, zero_add]
    exact gap_isBigO A c q
  have hmem : ((0 : ℚ), q) ∈ T := Finset.mem_image.2 ⟨q, Finset.self_mem_range_succ q, rfl⟩
  obtain ⟨h1, h2⟩ := prop_moving_approx hK hMB T a 0 (by norm_num : (0 : ℝ) < 1 / 2) hexp q hmem
  have haq : a ((0 : ℚ), q) = -A := by simp [ha]
  rw [haq] at h1 h2
  refine ⟨?_, by simpa using (saSpan (m - q)).neg_mem h1⟩
  by_contra hlt
  exact hA (neg_eq_zero.1 (h2 (by omega)))

/-- **Proposition `gap`, lower bound**: if `t Δ_q/(2πi)` on the ray `t = -1/(1+r)` lies in
`ℐ_{n-1}` (Corollary `rays`(2)), then `n ≥ q + 1` and `A ∈ 𝒮_{n-1-q}`, i.e. `n ≥ q + 1 + ℓ(A)`. -/
theorem gap_lower {n q : ℕ} {A c : ℂ} (hA : A ≠ 0) (hn : 1 ≤ n) (hM : MassHyp (n - 1))
    (h : InI (n - 1) (gapGerm A c q)) : q + 1 ≤ n ∧ A ∈ saSpan (n - 1 - q) := by
  obtain ⟨h1, h2⟩ := gap_core hA hM h
  exact ⟨by omega, h2⟩

end SemialgMoments.ArithVar
