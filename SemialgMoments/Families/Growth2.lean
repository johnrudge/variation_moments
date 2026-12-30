module

public import SemialgMoments.Families.ThmDUniq

/-!
# Lemma growth (2): uniqueness of expansions

* `log_indep`: if `∑_{j ≤ J} (log s)^j h_j(s) = 0` for small `s > 0`, with every `h_j` holomorphic
  at `0`, then every `h_j` vanishes near `0`.
* `convExp_zero`: an expansion (eqB) of the zero germ has zero coefficients.
* `convExp_unique`: two expansions of the same germ with the same `e` and `k₀` have the same
  coefficients.
-/

@[expose] public section
noncomputable section

namespace SemialgMoments.ArithVar

open Complex Filter Topology Set Finset Problem26

/-- `(log s)⁻¹ → 0` as `s → 0+`. -/
theorem tendsto_log_inv : Tendsto (fun s : ℝ => ((Real.log s : ℝ) : ℂ)⁻¹) (𝓝[>] 0) (𝓝 0) := by
  have h : Tendsto (fun s : ℝ => (Real.log s)⁻¹) (𝓝[>] 0) (𝓝 0) :=
    tendsto_inv_atBot_zero.comp Real.tendsto_log_nhdsGT_zero
  have := (continuous_ofReal.tendsto 0).comp h
  simpa [Function.comp_def] using this

/-- `(log s)^k s → 0` as `s → 0+`. -/
theorem tendsto_log_pow_mul (k : ℕ) :
    Tendsto (fun s : ℝ => (Real.log s) ^ k * s) (𝓝[>] 0) (𝓝 0) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp only [pow_zero, one_mul]
    exact tendsto_id.mono_left nhdsWithin_le_nhds
  have hk' : (0 : ℝ) < 1 / k := by positivity
  have h := (tendsto_log_mul_rpow_nhdsGT_zero hk').pow k
  rw [zero_pow hk.ne'] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
  rw [mul_pow, ← Real.rpow_natCast (s ^ (1 / (k : ℝ))), ← Real.rpow_mul hs.le]
  rw [one_div, inv_mul_cancel₀ (by exact_mod_cast hk.ne'), Real.rpow_one]

theorem tendsto_ofReal_within {f : ℂ → ℂ} (hf : ContinuousAt f 0) :
    Tendsto (fun s : ℝ => f (s : ℂ)) (𝓝[>] 0) (𝓝 (f 0)) := by
  have h1 : Tendsto (fun s : ℝ => (s : ℂ)) (𝓝[>] 0) (𝓝 0) := by
    have := (continuous_ofReal.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    simpa using this
  exact hf.tendsto.comp h1

/-- **The leading step**: the values at `0` vanish. -/
theorem log_step {J : ℕ} {h : ℕ → ℂ → ℂ} (han : ∀ j, AnalyticAt ℂ (h j) 0)
    (hrel : ∀ᶠ s in 𝓝[>] (0 : ℝ), ∑ j ∈ range (J + 1), ((Real.log s : ℝ) : ℂ) ^ j * h j s = 0) :
    ∀ j ≤ J, h j 0 = 0 := by
  by_contra hcon
  push Not at hcon
  set A := (range (J + 1)).filter fun j => h j 0 ≠ 0 with hA
  have hAne : A.Nonempty := by
    obtain ⟨j, hj, hj0⟩ := hcon
    exact ⟨j, mem_filter.2 ⟨Finset.mem_range.2 (by omega), hj0⟩⟩
  set js := A.max' hAne with hjs
  have hjsA : js ∈ A := A.max'_mem hAne
  have hjsJ : js ≤ J := by have := (mem_filter.1 hjsA).1; rw [Finset.mem_range] at this; omega
  have hjs0 : h js 0 ≠ 0 := (mem_filter.1 hjsA).2
  have habove : ∀ j ≤ J, js < j → h j 0 = 0 := by
    intro j hj hlt
    by_contra hne
    have : j ∈ A := mem_filter.2 ⟨Finset.mem_range.2 (by omega), hne⟩
    have := A.le_max' j this
    omega
  set L : ℝ → ℂ := fun s => ((Real.log s : ℝ) : ℂ) with hL
  -- each term divided by `L^js`
  set T : ℕ → ℝ → ℂ := fun j s => L s ^ j * h j s / L s ^ js with hT
  have hlogne : ∀ᶠ s in 𝓝[>] (0 : ℝ), L s ≠ 0 := by
    have : ∀ᶠ s in 𝓝[>] (0 : ℝ), s < 1 :=
      nhdsWithin_le_nhds (Iio_mem_nhds one_pos)
    filter_upwards [this, self_mem_nhdsWithin] with s hs1 (hs0 : 0 < s)
    simp only [hL, ne_eq, ofReal_eq_zero]
    exact (Real.log_neg hs0 hs1).ne
  have hlim : ∀ j ∈ range (J + 1),
      Tendsto (T j) (𝓝[>] 0) (𝓝 (if j = js then h js 0 else 0)) := by
    intro j hj
    have hjJ : j ≤ J := by rw [Finset.mem_range] at hj; omega
    rcases lt_trichotomy j js with hlt | heq | hgt
    · rw [ite_eq_right hlt.ne]
      have h1 : Tendsto (fun s : ℝ => h j (s : ℂ) * (L s)⁻¹ ^ (js - j)) (𝓝[>] 0) (𝓝 (h j 0 * 0)) := by
        refine (tendsto_ofReal_within (han j).continuousAt).mul ?_
        have := tendsto_log_inv.pow (js - j)
        rwa [zero_pow (by omega)] at this
      rw [mul_zero] at h1
      refine h1.congr' ?_
      filter_upwards [hlogne] with s hs
      simp only [hT]
      rw [show L s ^ js = L s ^ j * L s ^ (js - j) by rw [← pow_add, Nat.add_sub_cancel' hlt.le]]
      field_simp
      rw [one_div, inv_pow, mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hs), mul_one]
    · rw [ite_eq_left heq, ← heq]
      refine (tendsto_ofReal_within (han j).continuousAt).congr' ?_
      filter_upwards [hlogne] with s hs
      simp only [hT]
      rw [heq, mul_comm, mul_div_assoc, div_self (pow_ne_zero _ hs), mul_one]
    · rw [ite_eq_right hgt.ne']
      have hz : h j 0 = 0 := habove j hjJ hgt
      have hd : ContinuousAt (dslope (h j) 0) 0 :=
        continuousAt_dslope_same.2 (han j).differentiableAt
      have h1 : Tendsto (fun s : ℝ => (((Real.log s) ^ (j - js) * s : ℝ) : ℂ) * dslope (h j) 0 s)
          (𝓝[>] 0) (𝓝 (((0 : ℝ) : ℂ) * dslope (h j) 0 0)) :=
        ((continuous_ofReal.tendsto 0).comp (tendsto_log_pow_mul (j - js))).mul
          (tendsto_ofReal_within hd)
      rw [ofReal_zero, zero_mul] at h1
      refine h1.congr' ?_
      filter_upwards [hlogne] with s hs
      simp only [hT]
      have hfs : h j s = (s : ℂ) * dslope (h j) 0 s := by
        have := sub_smul_dslope_of_zero hz (s : ℂ)
        rw [sub_zero, smul_eq_mul] at this
        exact this.symm
      rw [hfs, eq_div_iff (pow_ne_zero _ hs)]
      push_cast
      rw [show L s ^ j = L s ^ (j - js) * L s ^ js by rw [← pow_add, Nat.sub_add_cancel hgt.le]]
      simp only [hL]
      ring
  have hsum := tendsto_finsetSum (range (J + 1)) hlim
  rw [Finset.sum_ite_eq' (range (J + 1)) js (fun _ => h js 0),
    ite_eq_left (Finset.mem_range.2 (by omega))] at hsum
  have hzero : Tendsto (fun s => ∑ j ∈ range (J + 1), T j s) (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hrel, hlogne] with s hs hs'
    simp only [hT]
    rw [← Finset.sum_div, hs, zero_div]
  exact hjs0 (tendsto_nhds_unique hsum hzero)

/-- **Independence of the powers of the logarithm.** -/
theorem log_indep {J : ℕ} {h : ℕ → ℂ → ℂ} (han : ∀ j, AnalyticAt ℂ (h j) 0)
    (hrel : ∀ᶠ s in 𝓝[>] (0 : ℝ), ∑ j ∈ range (J + 1), ((Real.log s : ℝ) : ℂ) ^ j * h j s = 0) :
    ∀ j ≤ J, h j =ᶠ[𝓝 0] 0 := by
  set D : ℕ → ℕ → ℂ → ℂ := fun n j => (Function.swap dslope (0 : ℂ))^[n] (h j) with hD
  have hDan : ∀ n j, AnalyticAt ℂ (D n j) 0 := by
    intro n j
    obtain ⟨p, hp⟩ := han j
    exact (hp.has_fpower_series_iterate_dslope_fslope n).analyticAt
  have hclaim : ∀ n, ∀ j ≤ J, D n j 0 = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      refine log_step (hDan n) ?_
      have hfac : ∀ j ≤ J, ∀ s : ℂ, h j s = s ^ n * D n j s := by
        intro j hj s
        have := pow_sub_smul_iterate_dslope_of_zero (f := h j) (a := 0) n
          (fun k hk => ih k hk j hj) s
        rw [sub_zero, smul_eq_mul] at this
        exact this.symm
      filter_upwards [hrel, self_mem_nhdsWithin] with s hs (hs0 : 0 < s)
      have hsn : ((s : ℂ)) ^ n ≠ 0 := pow_ne_zero _ (by exact_mod_cast hs0.ne')
      have : ((s : ℂ)) ^ n * ∑ j ∈ range (J + 1), ((Real.log s : ℝ) : ℂ) ^ j * D n j s = 0 := by
        rw [← hs, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [hfac j (by rw [Finset.mem_range] at hj; omega)]
        ring
      exact (mul_eq_zero.1 this).resolve_left hsn
  intro j hj
  obtain ⟨p, hp⟩ := han j
  by_cases hp0 : p = 0
  · subst hp0; exact hp.eventually_eq_zero
  · exact absurd (hclaim p.order j hj) (hp.iterate_dslope_fslope_ne_zero hp0)

/-- Padding an expansion by zero coefficients. -/
def padG (J : ℕ) (g : ℕ → ℂ → ℂ) : ℕ → ℂ → ℂ := fun j w => if j ≤ J then g j w else 0

theorem padG_an {J : ℕ} {g : ℕ → ℂ → ℂ} (h : ∀ j, AnalyticAt ℂ (g j) 0) (j : ℕ) :
    AnalyticAt ℂ (padG J g j) 0 := by
  by_cases hj : j ≤ J
  · have : padG J g j = g j := by funext w; simp [padG, hj]
    rw [this]; exact h j
  · have : padG J g j = fun _ => 0 := by funext w; simp [padG, hj]
    rw [this]; exact analyticAt_const

theorem sum_padG {J J2 : ℕ} (hJ : J ≤ J2) (g : ℕ → ℂ → ℂ) (F : ℕ → ℂ) (x : ℂ) :
    ∑ j ∈ range (J + 1), F j * g j x = ∑ j ∈ range (J2 + 1), F j * padG J g j x := by
  rw [← Finset.sum_subset (Finset.range_subset_range.2 (by omega : J + 1 ≤ J2 + 1))]
  · refine Finset.sum_congr rfl fun j hj => ?_
    rw [padG, ite_eq_left (by rw [Finset.mem_range] at hj; omega)]
  · intro j _ hj
    rw [padG, ite_eq_right (by rw [Finset.mem_range] at hj; omega), mul_zero]

theorem tendsto_pow_within {e : ℕ} (he : 0 < e) :
    Tendsto (fun s : ℝ => s ^ e) (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · have := ((continuous_pow e).tendsto (0 : ℝ)).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    rwa [zero_pow he.ne'] at this
  · filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
    exact pow_pos hs e

/-- **Lemma growth (2)**: two expansions (eqB) of one germ with the same `e` and `k₀` have the
same coefficient functions. -/
theorem convExp_unique {P : ℝ → ℂ} {e : ℕ} {k₀ : ℤ} {J J' : ℕ} {g g' : ℕ → ℂ → ℂ}
    (h1 : ConvExp P e k₀ J g) (h2 : ConvExp P e k₀ J' g') (j : ℕ) :
    padG J g j =ᶠ[𝓝 0] padG J' g' j := by
  set J2 := max J J'
  have he := h1.pos
  have han : ∀ j, AnalyticAt ℂ (fun w => (e : ℂ) ^ j * (padG J g j w - padG J' g' j w)) 0 := by
    intro j
    exact analyticAt_const.mul ((padG_an h1.an j).sub (padG_an h2.an j))
  have hrel : ∀ᶠ s in 𝓝[>] (0 : ℝ), ∑ j ∈ range (J2 + 1), ((Real.log s : ℝ) : ℂ) ^ j *
      ((e : ℂ) ^ j * (padG J g j s - padG J' g' j s)) = 0 := by
    have hev := (tendsto_pow_within he).eventually (h1.eq.and h2.eq)
    filter_upwards [hev, self_mem_nhdsWithin] with s ⟨hs1, hs2⟩ (hs0 : 0 < s)
    rw [hs1] at hs2
    have hl : ((Real.log (s ^ e) : ℝ) : ℂ) = (e : ℂ) * ((Real.log s : ℝ) : ℂ) := by
      rw [Real.log_pow]; push_cast; ring
    have hk : (((s ^ e) ^ ((k₀ : ℝ) / (e : ℝ)) : ℝ) : ℂ) = (((s : ℝ) ^ (k₀ : ℝ) : ℝ) : ℂ) := by
      congr 1
      rw [← Real.rpow_natCast, ← Real.rpow_mul hs0.le]
      congr 1; field_simp
    have h1e : (((s ^ e) ^ ((1 : ℝ) / (e : ℝ)) : ℝ) : ℂ) = (s : ℂ) := by
      congr 1
      rw [← Real.rpow_natCast, ← Real.rpow_mul hs0.le]
      rw [show (e : ℝ) * (1 / e) = 1 by field_simp, Real.rpow_one]
    rw [hl, hk, h1e] at hs2
    have hJ : J ≤ J2 := le_max_left _ _
    have hJ' : J' ≤ J2 := le_max_right _ _
    have e1 := sum_padG hJ g (fun j => ((e : ℂ) * ((Real.log s : ℝ) : ℂ)) ^ j *
      (((s : ℝ) ^ (k₀ : ℝ) : ℝ) : ℂ)) (s : ℂ)
    have e2 := sum_padG hJ' g' (fun j => ((e : ℂ) * ((Real.log s : ℝ) : ℂ)) ^ j *
      (((s : ℝ) ^ (k₀ : ℝ) : ℝ) : ℂ)) (s : ℂ)
    rw [e1, e2, ← sub_eq_zero, ← Finset.sum_sub_distrib] at hs2
    have hsk : (((s : ℝ) ^ (k₀ : ℝ) : ℝ) : ℂ) ≠ 0 := by
      rw [ofReal_ne_zero]; exact (Real.rpow_pos_of_pos hs0 _).ne'
    have : (((s : ℝ) ^ (k₀ : ℝ) : ℝ) : ℂ) * ∑ j ∈ range (J2 + 1), ((Real.log s : ℝ) : ℂ) ^ j *
        ((e : ℂ) ^ j * (padG J g j s - padG J' g' j s)) = 0 := by
      rw [← hs2, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_pow]; ring
    exact (mul_eq_zero.1 this).resolve_left hsk
  by_cases hj : j ≤ J2
  · have := log_indep han hrel j hj
    filter_upwards [this] with w hw
    have hen : (e : ℂ) ^ j ≠ 0 := pow_ne_zero _ (by exact_mod_cast he.ne')
    exact sub_eq_zero.1 ((mul_eq_zero.1 hw).resolve_left hen)
  · refine Eventually.of_forall fun w => ?_
    simp only [padG, ite_eq_right (show ¬ j ≤ J by omega), ite_eq_right (show ¬ j ≤ J' by omega)]

/-- **Lemma growth (2)**, coefficients: two expansions with the same `e` and `k₀` have the same
coefficients, padded by zero. -/
theorem convCoeff_unique {P : ℝ → ℂ} {e : ℕ} {k₀ : ℤ} {J J' : ℕ} {g g' : ℕ → ℂ → ℂ}
    (h1 : ConvExp P e k₀ J g) (h2 : ConvExp P e k₀ J' g') (k : ℤ) (j : ℕ) :
    convCoeff (padG J g) k₀ k j = convCoeff (padG J' g') k₀ k j := by
  unfold convCoeff
  split_ifs
  · congr 1
    exact (convExp_unique h1 h2 j).iteratedDeriv_eq _
  · rfl

/-- An expansion of the zero germ has vanishing coefficient functions. -/
theorem convExp_zero {P : ℝ → ℂ} {e : ℕ} {k₀ : ℤ} {J : ℕ} {g : ℕ → ℂ → ℂ}
    (h : ConvExp P e k₀ J g) (hP : ∀ᶠ r in 𝓝[>] (0 : ℝ), P r = 0) :
    ∀ j ≤ J, g j =ᶠ[𝓝 0] 0 := by
  have h0 : ConvExp P e k₀ 0 (fun _ _ => 0) :=
    ⟨h.pos, fun _ => analyticAt_const, by filter_upwards [hP] with r hr; simp [hr]⟩
  intro j hj
  have := convExp_unique h h0 j
  filter_upwards [this] with w hw
  simp only [padG, ite_eq_left hj] at hw
  rw [hw]; split_ifs <;> rfl

/-! ### Expansions with different denominators -/

theorem convCoeff_eq_opsT (g : ℕ → ℂ → ℂ) (k₀ k : ℤ) (j : ℕ) :
    convCoeff g k₀ k j = if k₀ ≤ k then opsT (k - k₀).toNat (g j) else 0 := rfl

/-- The Taylor coefficients of `ζ ↦ ζ^p f(ζ^e)`, all of them. -/
theorem opsT_pow_comp' {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) {e : ℕ} (he : 0 < e) (p i : ℕ) :
    opsT i (fun ζ => ζ ^ p * f (ζ ^ e)) =
      if p ≤ i ∧ e ∣ (i - p) then opsT ((i - p) / e) f else 0 := by
  set b : ℕ → ℂ := fun k => if p ≤ k ∧ e ∣ (k - p) then opsT ((k - p) / e) f else 0 with hb
  have hcont : Tendsto (fun ζ : ℂ => ζ ^ e) (𝓝 0) (𝓝 0) := by
    have := ((continuous_pow e).tendsto (0 : ℂ))
    rwa [zero_pow he.ne'] at this
  have hsum : ∀ᶠ ζ in 𝓝 (0 : ℂ), HasSum (fun k => b k * ζ ^ k) (ζ ^ p * f (ζ ^ e)) := by
    filter_upwards [hcont.eventually (opsT_hasSum hf)] with ζ hζ
    have h1 : HasSum (fun n => opsT n f * ζ ^ (e * n + p)) (ζ ^ p * f (ζ ^ e)) := by
      have := hζ.mul_left (ζ ^ p)
      convert this using 2 with n
      rw [pow_add, pow_mul]; ring
    have hinj : Function.Injective fun n : ℕ => e * n + p := by
      intro a c hac
      simp only at hac
      exact Nat.eq_of_mul_eq_mul_left he (by omega)
    rw [← hinj.hasSum_iff]
    · convert h1 using 2 with n
      simp only [Function.comp_apply, hb]
      rw [ite_eq_left ⟨by omega, by simp⟩]
      congr 2
      rw [Nat.add_sub_cancel, Nat.mul_div_cancel_left _ he]
    · intro k hk
      simp only [hb]
      rw [ite_eq_right, zero_mul]
      rintro ⟨hpk, q, hq⟩
      exact hk ⟨q, by simp only; omega⟩
  rw [(opsT_of_hasSum hsum).2]

/-- Refining an expansion: `e ↦ e m`, `k₀ ↦ k₀ m - p`. -/
theorem ConvExp.refine {P : ℝ → ℂ} {e : ℕ} {k₀ : ℤ} {J : ℕ} {g : ℕ → ℂ → ℂ}
    (h : ConvExp P e k₀ J g) {m : ℕ} (hm : 0 < m) (p : ℕ) :
    ConvExp P (e * m) (k₀ * m - p) J (fun j w => w ^ p * g j (w ^ m)) := by
  have he := h.pos
  have hpm : AnalyticAt ℂ (fun w : ℂ => w ^ m) 0 := by fun_prop
  have hpp : AnalyticAt ℂ (fun w : ℂ => w ^ p) 0 := by fun_prop
  refine ⟨Nat.mul_pos he hm, fun j => hpp.mul
    (AnalyticAt.comp_of_eq (h.an j) hpm (by simp [zero_pow hm.ne'])), ?_⟩
  filter_upwards [h.eq, self_mem_nhdsWithin] with r hr (hr0 : 0 < r)
  rw [hr]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hpow : ((r ^ ((1 : ℝ) / ((e * m : ℕ) : ℝ)) : ℝ) : ℂ) ^ m =
      ((r ^ ((1 : ℝ) / (e : ℝ)) : ℝ) : ℂ) := by
    rw [← ofReal_pow, ← Real.rpow_natCast, ← Real.rpow_mul hr0.le]
    congr 2; push_cast; field_simp
  have hk : ((r ^ (((k₀ * m - p : ℤ) : ℝ) / ((e * m : ℕ) : ℝ)) : ℝ) : ℂ) *
      ((r ^ ((1 : ℝ) / ((e * m : ℕ) : ℝ)) : ℝ) : ℂ) ^ p =
      ((r ^ ((k₀ : ℝ) / (e : ℝ)) : ℝ) : ℂ) := by
    rw [← ofReal_pow, ← Real.rpow_natCast, ← Real.rpow_mul hr0.le, ← ofReal_mul,
      ← Real.rpow_add hr0]
    congr 2; push_cast; field_simp; ring
  rw [hpow, ← hk]
  ring

open scoped Classical in
/-- The coefficient of `r^β (log r)^j` in an expansion, for rational `β`. -/
def expCoeff (e : ℕ) (k₀ : ℤ) (J : ℕ) (g : ℕ → ℂ → ℂ) (β : ℚ) (j : ℕ) : ℂ :=
  if h : ∃ n : ℤ, β * e = n then convCoeff (padG J g) k₀ h.choose j else 0

theorem expCoeff_of {e : ℕ} (he : 0 < e) (k₀ : ℤ) (J : ℕ) (g : ℕ → ℂ → ℂ) {β : ℚ} {n : ℤ}
    (hn : β * e = n) (j : ℕ) : expCoeff e k₀ J g β j = convCoeff (padG J g) k₀ n j := by
  have hex : ∃ n : ℤ, β * e = n := ⟨n, hn⟩
  rw [expCoeff, dite_eq_left hex]
  have : hex.choose = n := by
    have h' : β * e = hex.choose := hex.choose_spec
    exact_mod_cast (hn.symm.trans h').symm
  rw [this]

theorem expCoeff_of_not {e : ℕ} (k₀ : ℤ) (J : ℕ) (g : ℕ → ℂ → ℂ) {β : ℚ}
    (hn : ¬ ∃ n : ℤ, β * e = n) (j : ℕ) : expCoeff e k₀ J g β j = 0 := by
  rw [expCoeff, dite_eq_right hn]

theorem padG_refine (J : ℕ) (g : ℕ → ℂ → ℂ) (p m j : ℕ) :
    padG J (fun j w => w ^ p * g j (w ^ m)) j = fun w => w ^ p * padG J g j (w ^ m) := by
  funext w
  simp only [padG]
  split_ifs <;> simp

/-- Refinement does not change the coefficients. -/
theorem expCoeff_refine {e : ℕ} (he : 0 < e) {k₀ : ℤ} {J : ℕ} {g : ℕ → ℂ → ℂ}
    (han : ∀ j, AnalyticAt ℂ (g j) 0) {m : ℕ} (hm : 0 < m) (p : ℕ) (β : ℚ) (j : ℕ) :
    expCoeff (e * m) (k₀ * m - p) J (fun j w => w ^ p * g j (w ^ m)) β j =
      expCoeff e k₀ J g β j := by
  have hpan := padG_an (J := J) han j
  by_cases h1 : ∃ n : ℤ, β * e = n
  · obtain ⟨n, hn⟩ := h1
    have hn' : β * ((e * m : ℕ) : ℚ) = ((n * m : ℤ) : ℚ) := by
      push_cast; rw [← mul_assoc, hn]
    rw [expCoeff_of (Nat.mul_pos he hm) _ _ _ hn', expCoeff_of he _ _ _ hn,
      convCoeff_eq_opsT, convCoeff_eq_opsT, padG_refine]
    by_cases hk : k₀ ≤ n
    · have hle : k₀ * m - p ≤ n * m := by nlinarith
      rw [ite_eq_left hle, ite_eq_left hk, opsT_pow_comp' hpan hm]
      have hidx : (n * m - (k₀ * m - p)).toNat = m * (n - k₀).toNat + p := by
        have h0 : (n - k₀) = ((n - k₀).toNat : ℤ) := (Int.toNat_of_nonneg (by omega)).symm
        have : n * m - (k₀ * m - p) = ((m * (n - k₀).toNat + p : ℕ) : ℤ) := by
          push_cast; rw [← h0]; ring
        rw [this, Int.toNat_natCast]
      rw [hidx, ite_eq_left ⟨by omega, by simp⟩, Nat.add_sub_cancel, Nat.mul_div_cancel_left _ hm]
    · rw [ite_eq_right hk]
      split_ifs with hle
      · rw [opsT_pow_comp' hpan hm, ite_eq_right]
        rintro ⟨hp, -⟩
        have : (n * m - (k₀ * m - p)).toNat < p := by
          have : n * m - (k₀ * m - p) = p - (k₀ - n) * m := by ring
          rw [this]
          have : (0 : ℤ) < (k₀ - n) * m := mul_pos (by omega) (by exact_mod_cast hm)
          omega
        omega
      · rfl
  · rw [expCoeff_of_not _ _ _ h1]
    by_cases h2 : ∃ n : ℤ, β * ((e * m : ℕ) : ℚ) = n
    · obtain ⟨n, hn⟩ := h2
      rw [expCoeff_of (Nat.mul_pos he hm) _ _ _ hn, convCoeff_eq_opsT, padG_refine]
      split_ifs with hle
      · rw [opsT_pow_comp' hpan hm, ite_eq_right]
        rintro ⟨hp, d, hd⟩
        apply h1
        refine ⟨k₀ + d, ?_⟩
        have hm' : (m : ℚ) ≠ 0 := by exact_mod_cast hm.ne'
        have hidx : ((n - (k₀ * m - p)).toNat : ℤ) = n - (k₀ * m - p) := Int.toNat_of_nonneg (by omega)
        have hd' : ((n - (k₀ * m - p)).toNat : ℤ) - p = m * d := by
          have := congrArg (fun x : ℕ => (x : ℤ)) hd
          push_cast [Nat.cast_sub hp] at this
          linarith
        rw [hidx] at hd'
        have hnq : (n : ℚ) = (k₀ + d) * m := by
          have : n = (k₀ + d) * m := by linarith
          exact_mod_cast this
        have : β * e * m = (k₀ + d) * m := by
          rw [← hnq, ← hn]; push_cast; ring
        push_cast
        exact mul_right_cancel₀ hm' this
      · rfl
    · rw [expCoeff_of_not _ _ _ h2]

/-- **Lemma growth (2)**: the coefficients of an expansion (eqB) are determined by the germ. -/
theorem expCoeff_unique {P : ℝ → ℂ} {e e' : ℕ} {k₀ k₀' : ℤ} {J J' : ℕ} {g g' : ℕ → ℂ → ℂ}
    (h1 : ConvExp P e k₀ J g) (h2 : ConvExp P e' k₀' J' g') :
    expCoeff e k₀ J g = expCoeff e' k₀' J' g' := by
  have he := h1.pos
  have he' := h2.pos
  set K := min (k₀ * e') (k₀' * e)
  set p1 := (k₀ * e' - K).toNat
  set p2 := (k₀' * e - K).toNat
  have hK1 : k₀ * e' - p1 = K := by
    have : K ≤ k₀ * e' := min_le_left _ _
    simp only [p1]; omega
  have hK2 : k₀' * e - p2 = K := by
    have : K ≤ k₀' * e := min_le_right _ _
    simp only [p2]; omega
  have r1 := h1.refine he' p1
  have r2 := h2.refine he p2
  rw [hK1] at r1
  rw [hK2, mul_comm e' e] at r2
  funext β j
  rw [← expCoeff_refine he h1.an he' p1 β j, ← expCoeff_refine he' h2.an he p2 β j, hK1, hK2,
    mul_comm e' e]
  by_cases hb : ∃ n : ℤ, β * ((e * e' : ℕ) : ℚ) = n
  · obtain ⟨n, hn⟩ := hb
    rw [expCoeff_of (Nat.mul_pos he he') _ _ _ hn, expCoeff_of (Nat.mul_pos he he') _ _ _ hn]
    exact convCoeff_unique r1 r2 n j
  · rw [expCoeff_of_not _ _ _ hb, expCoeff_of_not _ _ _ hb]

end SemialgMoments.ArithVar
