module

public import SemialgMoments.ThmE.Analytic.Nilsson
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# The leading term of a Nilsson function

A Nilsson function which is not zero near `Re w = -∞` is bounded below by `κ e^{L Re w}` on every
strip `|Im w| ≤ B`, for `Re w` small (`NRep.lower`). Every Nilsson function is bounded above by
`C e^{-L Re w}` there (`NRep.upper`). This is the leading term argument of Lemma invariants(1).
-/

@[expose] public section
noncomputable section

open Complex Polynomial Filter Topology Metric

namespace SemialgMoments.ThmE.Analytic

/-- Normal form of the coefficients at `q = 0`: `coeff j = q^m b_j` with `b_{j₀}(0) ≠ 0` and
`b_j(0) = 0` to first order for `j > j₀`. -/
theorem normal_form {P : (ℂ → ℂ)[X]} {r : ℝ} (hP : CoeffAn P r) (hr : 0 < r)
    (hne : ¬ ∀ j ∈ Finset.range (P.natDegree + 1), ∀ᶠ q in 𝓝 (0 : ℂ), P.coeff j q = 0) :
    ∃ (m j₀ : ℕ) (b : ℕ → ℂ → ℂ), j₀ ≤ P.natDegree ∧ b j₀ 0 ≠ 0 ∧ (∀ j, ContinuousAt (b j) 0) ∧
      (∀ j, j₀ < j → ∃ cj : ℂ → ℂ, ContinuousAt cj 0 ∧ ∀ q, b j q = q * cj q) ∧
      ∀ᶠ q in 𝓝 (0 : ℂ), ∀ j ∈ Finset.range (P.natDegree + 1), P.coeff j q = q ^ m * b j q := by
  classical
  set T := (Finset.range (P.natDegree + 1)).filter
    (fun j => ¬ ∀ᶠ q in 𝓝 (0 : ℂ), P.coeff j q = 0)
  have hTne : T.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at h
    exact hne fun j hj => not_not.1 (h hj)
  have key : ∀ j, ∃ (n : ℕ) (g : ℂ → ℂ), ContinuousAt g 0 ∧ (j ∈ T → g 0 ≠ 0) ∧
      ∀ᶠ q in 𝓝 (0 : ℂ), P.coeff j q = q ^ n * g q := by
    intro j
    by_cases hj : ∀ᶠ q in 𝓝 (0 : ℂ), P.coeff j q = 0
    · refine ⟨0, 0, continuousAt_const, fun h => absurd hj (Finset.mem_filter.1 h).2, ?_⟩
      filter_upwards [hj] with q hq
      simp [hq]
    · obtain ⟨n, g, hg, hg0, h⟩ :=
        (AnalyticAt.exists_eventuallyEq_pow_smul_nonzero_iff (hP j 0 (mem_ball_self hr))).2 hj
      refine ⟨n, g, hg.continuousAt, fun _ => hg0, ?_⟩
      filter_upwards [h] with q hq
      simpa using hq
  choose n g hgc hg0 hg using key
  obtain ⟨jm, hjmT, hmin⟩ := T.exists_min_image n hTne
  set m := n jm
  set T' := T.filter (fun j => n j = m)
  have hT'ne : T'.Nonempty := ⟨jm, Finset.mem_filter.2 ⟨hjmT, rfl⟩⟩
  obtain ⟨j₀, hj₀, hmax⟩ := T'.exists_max_image id hT'ne
  have hj₀T : j₀ ∈ T := (Finset.mem_filter.1 hj₀).1
  have hnj₀ : n j₀ = m := (Finset.mem_filter.1 hj₀).2
  let b : ℕ → ℂ → ℂ := fun j => if j ∈ T then fun q => q ^ (n j - m) * g j q else 0
  refine ⟨m, j₀, b, ?_, ?_, ?_, ?_, ?_⟩
  · have := (Finset.mem_filter.1 hj₀T).1
    rw [Finset.mem_range] at this
    omega
  · simp only [b, ite_eq_left hj₀T, hnj₀, Nat.sub_self, pow_zero, one_mul]
    exact hg0 j₀ hj₀T
  · intro j
    simp only [b]
    split_ifs
    · exact (continuousAt_id.pow _).mul (hgc j)
    · exact continuousAt_const
  · intro j hj
    by_cases hjT : j ∈ T
    · have hge : m ≤ n j := hmin j hjT
      have hne' : n j ≠ m := fun h => by
        have := hmax j (Finset.mem_filter.2 ⟨hjT, h⟩)
        simp only [id] at this
        omega
      refine ⟨fun q => q ^ (n j - m - 1) * g j q, (continuousAt_id.pow _).mul (hgc j), fun q => ?_⟩
      simp only [b, ite_eq_left hjT]
      rw [show q ^ (n j - m) = q * q ^ (n j - m - 1) by
        rw [← pow_succ']; congr 1; omega]
      ring
    · exact ⟨0, continuousAt_const, fun q => by simp [b, hjT]⟩
  · rw [Filter.eventually_all_finset]
    intro j hj
    by_cases hjT : j ∈ T
    · filter_upwards [hg j] with q hq
      simp only [b, ite_eq_left hjT]
      rw [hq, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' (hmin j hjT)]
    · have : ∀ᶠ q in 𝓝 (0 : ℂ), P.coeff j q = 0 := by
        by_contra h
        exact hjT (Finset.mem_filter.2 ⟨hj, h⟩)
      filter_upwards [this] with q hq
      simp [b, hjT, hq]

theorem norm_q (w : ℂ) (n : ℕ) : ‖cexp (w / n)‖ = Real.exp (w.re / n) := by
  rw [Complex.norm_exp, Complex.div_natCast_re]

theorem norm_q_lt {w : ℂ} {n : ℕ} (hn : 0 < n) {δ : ℝ} (hδ : 0 < δ) (hw : w.re < n * Real.log δ) :
    ‖cexp (w / n)‖ < δ := by
  rw [norm_q, ← Real.exp_log hδ, Real.exp_lt_exp, div_lt_iff₀ (by exact_mod_cast hn)]
  linarith

theorem norm_pref (w : ℂ) (N e : ℕ) :
    ‖cexp (-((N : ℂ) / e) * w)‖ = Real.exp (-((N : ℝ) / e) * w.re) := by
  rw [Complex.norm_exp]
  congr 1
  have : (-((N : ℂ) / e) * w).re = -((N : ℝ) / e) * w.re := by
    rw [show -((N : ℂ) / e) = ((-((N : ℝ) / e) : ℝ) : ℂ) by push_cast; ring, Complex.re_ofReal_mul]
  exact this

/-- `x ↦ e^{x/e} (2|x|)^d` tends to `0` as `x → -∞`. -/
theorem eventually_small (e : ℕ) (he : 0 < e) (d : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ T : ℝ, 0 < T ∧ ∀ x : ℝ, x ≤ -T → Real.exp (x / e) * (2 * |x|) ^ d ≤ ε := by
  have he' : (0 : ℝ) < e := by exact_mod_cast he
  set K : ℝ := (2 * e) ^ d
  have hK : 0 < K := by positivity
  have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero d).eventually
    (gt_mem_nhds (show (0 : ℝ) < ε / K by positivity))
  obtain ⟨Y, hY⟩ := eventually_atTop.1 h
  refine ⟨e * max Y 1, by positivity, fun x hx => ?_⟩
  set y := -x / e
  have hy : max Y 1 ≤ y := by
    rw [le_div_iff₀ he']; linarith
  have hy0 : 0 ≤ y := le_trans (by positivity) hy
  have hxy : x = -(e * y) := by simp only [y]; field_simp
  have habs : |x| = e * y := by rw [hxy, abs_neg, abs_of_nonneg (by positivity)]
  have h1 := hY y (le_trans (le_max_left _ _) hy)
  rw [habs, show x / e = -y by rw [hxy]; field_simp]
  calc Real.exp (-y) * (2 * (e * y)) ^ d = K * (y ^ d * Real.exp (-y)) := by
        simp only [K]; rw [mul_pow, mul_pow, mul_pow]; ring
    _ ≤ K * (ε / K) := by gcongr
    _ = ε := by field_simp

set_option maxHeartbeats 2000000 in
/-- **Lower bound** for a Nilsson function which is not zero near `Re w = -∞`. -/
theorem NRep.lower {u : ℂ → ℂ} (R : NRep u) (hne : ¬ ∃ c : ℝ, ∀ w : ℂ, w.re < c → u w = 0)
    (B : ℝ) : ∃ κ > 0, ∃ L c : ℝ, ∀ w : ℂ, w.re < c → |w.im| ≤ B →
      κ * Real.exp (L * w.re) ≤ ‖u w‖ := by
  classical
  set d := R.PP.natDegree
  have he : (0 : ℝ) < R.ex := by exact_mod_cast R.ex_pos
  -- not all coefficients vanish at `0`
  have hne' : ¬ ∀ j ∈ Finset.range (d + 1), ∀ᶠ q in 𝓝 (0 : ℂ), R.PP.coeff j q = 0 := by
    intro h
    apply hne
    rw [← Filter.eventually_all_finset] at h
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 h
    refine ⟨min R.cut (R.ex * Real.log δ), fun w hw => ?_⟩
    rw [R.spec w (lt_of_lt_of_le hw (min_le_left _ _)), ev_eq_sum]
    have hq : dist (cexp (w / R.ex)) 0 < δ := by
      rw [dist_zero_right]; exact norm_q_lt R.ex_pos hδ (lt_of_lt_of_le hw (min_le_right _ _))
    rw [Finset.sum_eq_zero fun j hj => by rw [hball hq j hj, zero_mul], mul_zero]
  obtain ⟨m, j₀, b, hj₀d, hb0, hbc, hbig, hev⟩ := normal_form R.an R.rad_pos hne'
  choose cj hcjc hcj using hbig
  let c' : ℕ → ℂ → ℂ := fun j => if h : j₀ < j then cj j h else 0
  have hc'c : ∀ j, ContinuousAt (c' j) 0 := fun j => by
    simp only [c']; split_ifs with h
    · exact hcjc j h
    · exact continuousAt_const
  have hbq : ∀ j, j₀ < j → ∀ q, b j q = q * c' j q := fun j h q => by
    simp only [c', dite_eq_left h]; exact hcj j h q
  set β := ‖b j₀ 0‖
  have hβ : 0 < β := norm_pos_iff.2 hb0
  set M : ℝ := ∑ j ∈ Finset.range (d + 1), ((‖b j 0‖ + 1) + (‖c' j 0‖ + 1))
  have hM : 0 ≤ M := Finset.sum_nonneg fun j _ => by positivity
  -- bounds near `q = 0`
  have e1 : ∀ᶠ q in 𝓝 (0 : ℂ), β / 2 ≤ ‖b j₀ q‖ := by
    have := ((hbc j₀).norm).eventually (lt_mem_nhds (show β / 2 < β by linarith))
    filter_upwards [this] with q hq using hq.le
  have e2 : ∀ᶠ q in 𝓝 (0 : ℂ), ∀ j ∈ Finset.range (d + 1), ‖b j q‖ ≤ M ∧ ‖c' j q‖ ≤ M := by
    rw [Filter.eventually_all_finset]
    intro j hj
    have hb := ((hbc j).norm).eventually (gt_mem_nhds (show ‖b j 0‖ < ‖b j 0‖ + 1 by linarith))
    have hc := ((hc'c j).norm).eventually (gt_mem_nhds (show ‖c' j 0‖ < ‖c' j 0‖ + 1 by linarith))
    have hle : (‖b j 0‖ + 1) + (‖c' j 0‖ + 1) ≤ M :=
      Finset.single_le_sum (f := fun j => (‖b j 0‖ + 1) + (‖c' j 0‖ + 1))
        (fun j _ => by positivity) hj
    filter_upwards [hb, hc] with q h1 h2
    exact ⟨by linarith [norm_nonneg (c' j 0)], by linarith [norm_nonneg (b j 0)]⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 ((e1.and e2).and hev)
  -- thresholds in `Re w`
  set ε : ℝ := β / (8 * ((d + 1) * M + 1))
  have hε : 0 < ε := by positivity
  obtain ⟨T, hT, hTsmall⟩ := eventually_small R.ex R.ex_pos d hε
  set A : ℝ := max (max 1 (8 * ((d + 1) * M + 1) / β)) (max T |B|)
  refine ⟨β / 4, by positivity, ((m : ℝ) - R.NN) / R.ex,
    min (min R.cut (R.ex * Real.log δ)) (-A), fun w hw hwB => ?_⟩
  have hw1 : w.re < R.cut := lt_of_lt_of_le hw (le_trans (min_le_left _ _) (min_le_left _ _))
  have hw2 : w.re < R.ex * Real.log δ :=
    lt_of_lt_of_le hw (le_trans (min_le_left _ _) (min_le_right _ _))
  have hw3 : w.re < -A := lt_of_lt_of_le hw (min_le_right _ _)
  set q := cexp (w / R.ex)
  have hqδ : dist q 0 < δ := by rw [dist_zero_right]; exact norm_q_lt R.ex_pos hδ hw2
  obtain ⟨⟨hb₀, hbM⟩, hcoef⟩ := hball hqδ
  have hA1 : 1 ≤ A := le_trans (le_max_left _ _) (le_max_left _ _)
  have hA2 : 8 * ((d + 1) * M + 1) / β ≤ A := le_trans (le_max_right _ _) (le_max_left _ _)
  have hAT : T ≤ A := le_trans (le_max_left _ _) (le_max_right _ _)
  have hAB : |B| ≤ A := le_trans (le_max_right _ _) (le_max_right _ _)
  have hre : A < |w.re| := by rw [abs_of_neg (by linarith)]; linarith
  have hwn : |w.re| ≤ ‖w‖ := Complex.abs_re_le_norm w
  have hw1' : 1 ≤ ‖w‖ := by linarith
  have hwup : ‖w‖ ≤ 2 * |w.re| := by
    have := Complex.norm_le_abs_re_add_abs_im w
    have : |w.im| ≤ |w.re| := le_trans hwB (le_trans (le_abs_self B) (by linarith))
    linarith
  -- the sum
  have hsum : ev R.PP q w = q ^ m * ∑ j ∈ Finset.range (d + 1), b j q * w ^ j := by
    rw [ev_eq_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [hcoef j hj]; ring
  set S := ∑ j ∈ Finset.range (d + 1), b j q * w ^ j
  have hj₀mem : j₀ ∈ Finset.range (d + 1) := Finset.mem_range.2 (Nat.lt_succ_of_le hj₀d)
  have hsplit : S = b j₀ q * w ^ j₀ + ∑ j ∈ (Finset.range (d + 1)).erase j₀, b j q * w ^ j :=
    (Finset.add_sum_erase _ _ hj₀mem).symm
  have hq_small : ‖q‖ * ‖w‖ ^ d ≤ ε := by
    have := hTsmall w.re (by linarith [abs_of_neg (show w.re < 0 by linarith)])
    rw [norm_q]
    calc Real.exp (w.re / R.ex) * ‖w‖ ^ d ≤ Real.exp (w.re / R.ex) * (2 * |w.re|) ^ d := by
          gcongr
      _ ≤ ε := this
  have hterm : ∀ j ∈ (Finset.range (d + 1)).erase j₀,
      ‖b j q * w ^ j‖ ≤ M * ‖w‖ ^ j₀ / ‖w‖ + M * ε := by
    intro j hj
    obtain ⟨hjne, hjr⟩ := Finset.mem_erase.1 hj
    rw [norm_mul, norm_pow]
    rcases lt_or_gt_of_ne hjne with hlt | hgt
    · have h1 : ‖w‖ ^ j * ‖w‖ ≤ ‖w‖ ^ j₀ := by
        rw [← pow_succ]; exact pow_le_pow_right₀ hw1' hlt
      have h2 : ‖w‖ ^ j ≤ ‖w‖ ^ j₀ / ‖w‖ := by
        rw [le_div_iff₀ (by linarith)]; exact h1
      have := (hbM j hjr).1
      have h3 : ‖b j q‖ * ‖w‖ ^ j ≤ M * (‖w‖ ^ j₀ / ‖w‖) :=
        mul_le_mul this h2 (by positivity) hM
      have : 0 ≤ M * ε := by positivity
      linarith [show M * (‖w‖ ^ j₀ / ‖w‖) = M * ‖w‖ ^ j₀ / ‖w‖ by ring]
    · rw [hbq j hgt q, norm_mul]
      have hjd : j ≤ d := Nat.lt_succ_iff.1 (Finset.mem_range.1 hjr)
      have h1 : ‖w‖ ^ j ≤ ‖w‖ ^ d := pow_le_pow_right₀ hw1' hjd
      have h2 := (hbM j hjr).2
      have h3 : ‖q‖ * ‖c' j q‖ * ‖w‖ ^ j ≤ M * (‖q‖ * ‖w‖ ^ d) := by
        calc ‖q‖ * ‖c' j q‖ * ‖w‖ ^ j = ‖c' j q‖ * (‖q‖ * ‖w‖ ^ j) := by ring
          _ ≤ M * (‖q‖ * ‖w‖ ^ d) := by gcongr
      have h4 : M * (‖q‖ * ‖w‖ ^ d) ≤ M * ε := by gcongr
      have : 0 ≤ M * ‖w‖ ^ j₀ / ‖w‖ := by positivity
      linarith
  have hrest : ‖∑ j ∈ (Finset.range (d + 1)).erase j₀, b j q * w ^ j‖ ≤
      (d + 1) * (M * ‖w‖ ^ j₀ / ‖w‖ + M * ε) := by
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    have : (((Finset.range (d + 1)).erase j₀).card : ℝ) ≤ d + 1 := by
      have := Finset.card_erase_le (s := Finset.range (d + 1)) (a := j₀)
      rw [Finset.card_range] at this
      exact_mod_cast this
    exact mul_le_mul_of_nonneg_right this (by positivity)
  have hwj₀ : 1 ≤ ‖w‖ ^ j₀ := one_le_pow₀ hw1'
  have hA2' : 8 * ((d + 1) * M + 1) ≤ β * ‖w‖ := by
    have := (div_le_iff₀ hβ).1 hA2
    nlinarith
  have hS : β / 4 ≤ ‖S‖ := by
    rw [hsplit]
    have h1 : β / 2 * ‖w‖ ^ j₀ ≤ ‖b j₀ q * w ^ j₀‖ := by
      rw [norm_mul, norm_pow]; gcongr
    have h2 : (d + 1) * (M * ‖w‖ ^ j₀ / ‖w‖) ≤ β / 8 * ‖w‖ ^ j₀ := by
      rw [show (d + 1) * (M * ‖w‖ ^ j₀ / ‖w‖) = ((d + 1) * M) * ‖w‖ ^ j₀ / ‖w‖ by ring,
        div_le_iff₀ (by linarith)]
      have : (d + 1) * M * 8 ≤ β * ‖w‖ := by nlinarith
      nlinarith
    have h3 : (d + 1) * (M * ε) ≤ β / 8 := by
      simp only [ε]
      rw [show (d + 1) * (M * (β / (8 * ((d + 1) * M + 1)))) =
        β / 8 * (((d + 1) * M) / ((d + 1) * M + 1)) by field_simp]
      have : ((d + 1) * M) / ((d + 1) * M + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith
      nlinarith
    set x := b j₀ q * w ^ j₀
    set y := ∑ j ∈ (Finset.range (d + 1)).erase j₀, b j q * w ^ j
    have key : ‖x‖ - ‖y‖ ≤ ‖x + y‖ := by
      have := norm_sub_norm_le x (-y)
      simpa [sub_neg_eq_add, norm_neg] using this
    have hr' : ‖y‖ ≤ (d + 1) * (M * ‖w‖ ^ j₀ / ‖w‖) + (d + 1) * (M * ε) := by
      rw [← mul_add]; exact hrest
    have hβ0 : 0 < β := hβ
    nlinarith
  -- assemble
  rw [R.spec w hw1, hsum, norm_mul, norm_mul, norm_pow, norm_pref, norm_q]
  have hexp : Real.exp ((((m : ℝ) - R.NN) / R.ex) * w.re) =
      Real.exp (-((R.NN : ℝ) / R.ex) * w.re) * Real.exp (w.re / R.ex) ^ m := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; field_simp; ring
  rw [hexp]
  have hpos : 0 < Real.exp (-((R.NN : ℝ) / R.ex) * w.re) * Real.exp (w.re / R.ex) ^ m := by
    positivity
  nlinarith

/-- **Upper bound** for a Nilsson function. -/
theorem NRep.upper {u : ℂ → ℂ} (R : NRep u) (B : ℝ) :
    ∃ C L c : ℝ, 0 ≤ C ∧ ∀ w : ℂ, w.re < c → |w.im| ≤ B → ‖u w‖ ≤ C * Real.exp (-L * w.re) := by
  classical
  set d := R.PP.natDegree
  have hcont : ∀ j, ContinuousAt (R.PP.coeff j) 0 := fun j =>
    (R.an j 0 (mem_ball_self R.rad_pos)).continuousAt
  set M : ℝ := ∑ j ∈ Finset.range (d + 1), (‖R.PP.coeff j 0‖ + 1)
  have hM : 0 ≤ M := Finset.sum_nonneg fun j _ => by positivity
  have e2 : ∀ᶠ q in 𝓝 (0 : ℂ), ∀ j ∈ Finset.range (d + 1), ‖R.PP.coeff j q‖ ≤ M := by
    rw [Filter.eventually_all_finset]
    intro j hj
    have hb := ((hcont j).norm).eventually
      (gt_mem_nhds (show ‖R.PP.coeff j 0‖ < ‖R.PP.coeff j 0‖ + 1 by linarith))
    have hle : ‖R.PP.coeff j 0‖ + 1 ≤ M :=
      Finset.single_le_sum (f := fun j => ‖R.PP.coeff j 0‖ + 1) (fun j _ => by positivity) hj
    filter_upwards [hb] with q h1 using by linarith
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 e2
  set A : ℝ := max 1 |B|
  refine ⟨(d + 1) * M * 2 ^ d, (R.NN : ℝ) / R.ex + d,
    min (min R.cut (R.ex * Real.log δ)) (-A), by positivity, fun w hw hwB => ?_⟩
  have hw1 : w.re < R.cut := lt_of_lt_of_le hw (le_trans (min_le_left _ _) (min_le_left _ _))
  have hw2 : w.re < R.ex * Real.log δ :=
    lt_of_lt_of_le hw (le_trans (min_le_left _ _) (min_le_right _ _))
  have hw3 : w.re < -A := lt_of_lt_of_le hw (min_le_right _ _)
  set q := cexp (w / R.ex)
  have hqδ : dist q 0 < δ := by rw [dist_zero_right]; exact norm_q_lt R.ex_pos hδ hw2
  have hcoef := hball hqδ
  have hA1 : 1 ≤ A := le_max_left _ _
  have hAB : |B| ≤ A := le_max_right _ _
  have hre : A < |w.re| := by rw [abs_of_neg (by linarith)]; linarith
  have hwn : |w.re| ≤ ‖w‖ := Complex.abs_re_le_norm w
  have hw1' : 1 ≤ ‖w‖ := by linarith
  have hwup : ‖w‖ ≤ 2 * |w.re| := by
    have := Complex.norm_le_abs_re_add_abs_im w
    have : |w.im| ≤ |w.re| := le_trans hwB (le_trans (le_abs_self B) (by linarith))
    linarith
  have hsum : ‖ev R.PP q w‖ ≤ (d + 1) * M * ‖w‖ ^ d := by
    rw [ev_eq_sum]
    refine (norm_sum_le _ _).trans ?_
    have : ∀ j ∈ Finset.range (d + 1), ‖R.PP.coeff j q * w ^ j‖ ≤ M * ‖w‖ ^ d := by
      intro j hj
      rw [norm_mul, norm_pow]
      exact mul_le_mul (hcoef j hj) (pow_le_pow_right₀ hw1' (Nat.lt_succ_iff.1
        (Finset.mem_range.1 hj))) (by positivity) hM
    refine (Finset.sum_le_sum this).trans ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    push_cast; ring_nf; exact le_rfl
  have hpow : ‖w‖ ^ d ≤ 2 ^ d * Real.exp (-(d : ℝ) * w.re) := by
    have h1 : |w.re| ≤ Real.exp (|w.re|) := by
      have := Real.add_one_le_exp (|w.re|); linarith
    have h2 : ‖w‖ ≤ 2 * Real.exp (|w.re|) := by linarith
    calc ‖w‖ ^ d ≤ (2 * Real.exp (|w.re|)) ^ d := by gcongr
      _ = 2 ^ d * Real.exp (-(d : ℝ) * w.re) := by
        rw [mul_pow, ← Real.exp_nat_mul, abs_of_neg (by linarith)]; ring_nf
  rw [R.spec w hw1, norm_mul, norm_pref]
  have hexp : Real.exp (-((R.NN : ℝ) / R.ex + d) * w.re) =
      Real.exp (-((R.NN : ℝ) / R.ex) * w.re) * Real.exp (-(d : ℝ) * w.re) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hexp]
  have hE : 0 < Real.exp (-((R.NN : ℝ) / R.ex) * w.re) := Real.exp_pos _
  calc Real.exp (-((R.NN : ℝ) / R.ex) * w.re) * ‖ev R.PP q w‖
      ≤ Real.exp (-((R.NN : ℝ) / R.ex) * w.re) * ((d + 1) * M * ‖w‖ ^ d) := by gcongr
    _ ≤ Real.exp (-((R.NN : ℝ) / R.ex) * w.re) *
        ((d + 1) * M * (2 ^ d * Real.exp (-(d : ℝ) * w.re))) := by gcongr
    _ = _ := by ring

end SemialgMoments.ThmE.Analytic
