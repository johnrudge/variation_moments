module

public import SemialgMoments.New.ArithVarDefs

/-!
# Arithmetic variation: convergent expansions of the shape (eqB)

* `ConvExp.holExt'`: a convergent Puiseux–log expansion extends holomorphically to a slit disc.
* `PLExp'`: the correct asymptotic notion (remainder after the exponents `< K/e` is
  `O(r^{(K-1/2)/e})`); `ConvExp.plExp'`, `PLExp'.approx`, `PLExp'.unique`.
* `cex_not_plExp`: the notion `PLExp` of `ArithVarDefs` (remainder `O(r^{K/e})`) is too strong:
  `r log r` has a convergent expansion but no `PLExp` expansion with the same `e, k₀, J`.
-/

@[expose] public section
noncomputable section

namespace SemialgMoments.ArithVar

open Complex Filter Topology Set Asymptotics

/-! ## Elementary asymptotics on the positive ray -/

/-- `(log r)^j r^a = O(r^b)` at `0+` when `b < a`. -/
theorem cex_log_pow_rpow (j : ℕ) {a b : ℝ} (hab : b < a) :
    (fun r : ℝ => Real.log r ^ j * r ^ a) =O[𝓝[>] (0 : ℝ)] fun r : ℝ => r ^ b := by
  have h1 := (isLittleO_abs_log_rpow_rpow_nhdsGT_zero (j : ℝ) (s := b - a) (by linarith)).isBigO
  have h2 := h1.mul (isBigO_refl (fun r : ℝ => r ^ a) (𝓝[>] (0 : ℝ)))
  refine IsBigO.of_norm_left ?_
  refine (h2.congr' ?_ ?_)
  · filter_upwards [self_mem_nhdsWithin] with r hr
    have hr : (0 : ℝ) < r := hr
    simp [Real.rpow_natCast, abs_of_pos (Real.rpow_pos_of_pos hr a)]
  · filter_upwards [self_mem_nhdsWithin] with r hr
    have hr : (0 : ℝ) < r := hr
    rw [← Real.rpow_add hr]
    congr 1
    ring

theorem cex_tendsto_rpow_zero {a : ℝ} (ha : 0 < a) :
    Tendsto (fun r : ℝ => r ^ a) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have h := (Real.continuousAt_rpow_const 0 a (Or.inr ha.le)).tendsto
  rw [Real.zero_rpow ha.ne'] at h
  exact h.mono_left nhdsWithin_le_nhds

/-! ## Holomorphic extension -/

/-- A convergent expansion extends holomorphically to a slit disc. -/
theorem ConvExp.holExt {P : ℝ → ℂ} {e : ℕ} {k₀ : ℤ} {J : ℕ} {g : ℕ → ℂ → ℂ}
    (h : ConvExp P e k₀ J g) :
    ∃ (ρ : ℝ) (Pc : ℂ → ℂ), 0 < ρ ∧
      (∀ z : ℂ, z ∈ Complex.slitPlane → ‖z‖ < ρ → AnalyticAt ℂ Pc z) ∧
      (∀ r : ℝ, 0 < r → r < ρ → Pc (r : ℂ) = P r) := by
  have he : (0 : ℝ) < e := by exact_mod_cast h.pos
  have he0 : e ≠ 0 := h.pos.ne'
  -- common radius of analyticity
  have hev : ∀ᶠ w in 𝓝 (0 : ℂ), ∀ j ∈ Finset.range (J + 1), AnalyticAt ℂ (g j) w :=
    (Filter.eventually_all_finset _).2 fun j _ => (h.an j).eventually_analyticAt
  obtain ⟨δ, hδ, hδa⟩ := Metric.eventually_nhds_iff.1 hev
  obtain ⟨ρ₀, hρ₀, hρ₀e⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 h.eq
  have hρ₀ : (0 : ℝ) < ρ₀ := hρ₀
  refine ⟨min (δ ^ e) ρ₀, fun z => ∑ j ∈ Finset.range (J + 1),
    Complex.log z ^ j * z ^ ((((k₀ : ℝ) / (e : ℝ) : ℝ)) : ℂ) *
      g j (z ^ ((((1 : ℝ) / (e : ℝ) : ℝ)) : ℂ)), lt_min (pow_pos hδ e) hρ₀, ?_, ?_⟩
  · intro z hz hzρ
    have hsmall : ‖z ^ ((((1 : ℝ) / (e : ℝ) : ℝ)) : ℂ)‖ < δ := by
      rw [Complex.norm_cpow_real]
      have h1 : ‖z‖ < δ ^ e := lt_of_lt_of_le hzρ (min_le_left _ _)
      have h2 : ‖z‖ ^ ((1 : ℝ) / (e : ℝ)) < (δ ^ e) ^ ((1 : ℝ) / (e : ℝ)) :=
        Real.rpow_lt_rpow (norm_nonneg z) h1 (by positivity)
      rw [one_div] at h2 ⊢
      rwa [Real.pow_rpow_inv_natCast hδ.le he0] at h2
    have hcp : ∀ w : ℂ, AnalyticAt ℂ (fun z : ℂ => z ^ w) z := fun w =>
      analyticAt_id.cpow analyticAt_const hz
    refine Finset.analyticAt_fun_sum _ fun j hj => ?_
    refine (((analyticAt_clog hz).pow j).mul (hcp _)).mul ?_
    have hg : AnalyticAt ℂ (g j) (z ^ ((((1 : ℝ) / (e : ℝ) : ℝ)) : ℂ)) :=
      hδa (by simpa [dist_eq_norm] using hsmall) j hj
    exact AnalyticAt.comp_of_eq (f := fun z : ℂ => z ^ ((((1 : ℝ) / (e : ℝ) : ℝ)) : ℂ)) hg (hcp _) rfl
  · intro r hr hrρ
    have hmem := hρ₀e (show r ∈ Ioo (0 : ℝ) ρ₀ from ⟨hr, lt_of_lt_of_le hrρ (min_le_right _ _)⟩)
    have hmem : P r = _ := hmem
    rw [hmem]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Complex.ofReal_cpow hr.le, Complex.ofReal_cpow hr.le, Complex.ofReal_log hr.le]

/-- A convergent expansion extends holomorphically to a slit disc. -/
theorem ConvExp.holExt' {P : ℝ → ℂ} {e : ℕ} {k₀ : ℤ} {J : ℕ} {g : ℕ → ℂ → ℂ}
    (h : ConvExp P e k₀ J g) : HolExt P := h.holExt

/-! ## The asymptotic notion -/

/-- Asymptotic expansion with remainder `o`-small in the exponent: for every K, the remainder after
the exponents `< K/e` is `O(r^{(K - 1/2)/e})`. -/
structure PLExp' (P : ℝ → ℂ) (e : ℕ) (k₀ : ℤ) (J : ℕ) (c : ℤ → ℕ → ℂ) : Prop where
  pos : 0 < e
  asymp : ∀ K : ℤ, (fun r : ℝ => P r - plPartial e k₀ K J c r) =O[𝓝[>] (0 : ℝ)]
    fun r : ℝ => r ^ (((K : ℝ) - 1 / 2) / (e : ℝ))

theorem PLExp.plExp' {P : ℝ → ℂ} {e : ℕ} {k₀ : ℤ} {J : ℕ} {c : ℤ → ℕ → ℂ}
    (h : PLExp P e k₀ J c) : PLExp' P e k₀ J c := by
  have he : (0 : ℝ) < e := by exact_mod_cast h.pos
  refine ⟨h.pos, fun K => (h.asymp K).trans ?_⟩
  have := cex_log_pow_rpow 0 (a := (K : ℝ) / (e : ℝ)) (b := ((K : ℝ) - 1 / 2) / (e : ℝ))
    (by rw [div_lt_div_iff_of_pos_right he]; linarith)
  simpa using this

/-- The finite-approximant form consumed by the Mellin argument: at each exponent k/e the expansion
gives a finite log-power approximant with a strictly better remainder. -/
theorem PLExp'.approx {P : ℝ → ℂ} {e : ℕ} {k₀ : ℤ} {J : ℕ} {c : ℤ → ℕ → ℂ}
    (h : PLExp' P e k₀ J c) (k : ℤ) :
    (fun r : ℝ => P r - plPartial e k₀ (k + 1) J c r) =O[𝓝[>] (0 : ℝ)]
      fun r : ℝ => r ^ ((k : ℝ) / (e : ℝ) + 1 / (2 * (e : ℝ))) := by
  have he : (0 : ℝ) < e := by exact_mod_cast h.pos
  have := h.asymp (k + 1)
  have hexp : (((k + 1 : ℤ) : ℝ) - 1 / 2) / (e : ℝ) = (k : ℝ) / (e : ℝ) + 1 / (2 * (e : ℝ)) := by
    push_cast
    field_simp
    ring
  rwa [hexp] at this

/-! ## A convergent expansion is asymptotic -/

theorem cex_sum_Ico_int {M : Type*} [AddCommMonoid M] (k₀ K : ℤ) (f : ℤ → M) :
    ∑ k ∈ Finset.Ico k₀ K, f k = ∑ m ∈ Finset.range (K - k₀).toNat, f (k₀ + m) := by
  refine Finset.sum_nbij' (fun k => (k - k₀).toNat) (fun m => k₀ + (m : ℤ)) ?_ ?_ ?_ ?_ ?_
  · intro k hk
    simp only [Finset.mem_Ico, Finset.mem_range] at hk ⊢
    omega
  · intro m hm
    simp only [Finset.mem_Ico, Finset.mem_range] at hm ⊢
    omega
  · intro k hk
    simp only [Finset.mem_Ico] at hk
    omega
  · intro m hm
    simp
  · intro k hk
    simp only [Finset.mem_Ico] at hk
    congr 1
    omega

/-- A convergent expansion is an asymptotic expansion, with the Taylor coefficients. -/
theorem ConvExp.plExp' {P : ℝ → ℂ} {e : ℕ} {k₀ : ℤ} {J : ℕ} {g : ℕ → ℂ → ℂ}
    (h : ConvExp P e k₀ J g) : PLExp' P e k₀ J (convCoeff g k₀) := by
  have he : (0 : ℝ) < e := by exact_mod_cast h.pos
  refine ⟨h.pos, fun K => ?_⟩
  set M : ℕ := (K - k₀).toNat with hM
  -- Taylor remainders
  let R : ℕ → ℂ → ℂ := fun j z =>
    g j z - ∑ m ∈ Finset.range M, iteratedDeriv m (g j) 0 / (m.factorial : ℂ) * z ^ m
  have hR : ∀ j, R j =O[𝓝 (0 : ℂ)] fun z : ℂ => ‖z‖ ^ M := by
    intro j
    have := (h.an j).hasFPowerSeriesAt.isBigO_sub_partialSum_pow M
    refine this.congr_left fun z => ?_
    simp only [R, FormalMultilinearSeries.partialSum, FormalMultilinearSeries.ofScalars_apply_eq,
      zero_add, smul_eq_mul]
  have hs : Tendsto (fun r : ℝ => (((r ^ ((1 : ℝ) / (e : ℝ)) : ℝ)) : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have : Tendsto (fun r : ℝ => (((r ^ ((1 : ℝ) / (e : ℝ)) : ℝ)) : ℂ)) (𝓝[>] (0 : ℝ))
        (𝓝 ((0 : ℝ) : ℂ)) := (Complex.continuous_ofReal.tendsto 0).comp
      (cex_tendsto_rpow_zero (a := (1 : ℝ) / (e : ℝ)) (by positivity))
    simpa using this
  -- the identity
  have hid : ∀ᶠ r in 𝓝[>] (0 : ℝ), P r - plPartial e k₀ K J (convCoeff g k₀) r =
      ∑ j ∈ Finset.range (J + 1), ((Real.log r : ℝ) : ℂ) ^ j *
        ((r ^ ((k₀ : ℝ) / (e : ℝ)) : ℝ) : ℂ) * R j ((r ^ ((1 : ℝ) / (e : ℝ)) : ℝ) : ℂ) := by
    filter_upwards [h.eq, self_mem_nhdsWithin] with r hr hr0
    have hr0 : (0 : ℝ) < r := hr0
    rw [hr]
    unfold plPartial
    rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [cex_sum_Ico_int]
    simp only [R, mul_sub, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun m _ => ?_
    have hc : convCoeff g k₀ (k₀ + m) j = iteratedDeriv m (g j) 0 / (m.factorial : ℂ) := by
      simp [convCoeff]
    have hp : r ^ (((k₀ + (m : ℤ) : ℤ) : ℝ) / (e : ℝ)) =
        r ^ ((k₀ : ℝ) / (e : ℝ)) * (r ^ ((1 : ℝ) / (e : ℝ))) ^ m := by
      rw [show (((k₀ + (m : ℤ) : ℤ) : ℝ) / (e : ℝ)) = (k₀ : ℝ) / (e : ℝ) + (1 : ℝ) / (e : ℝ) * (m : ℝ)
        by push_cast; ring, Real.rpow_add hr0, Real.rpow_mul hr0.le, Real.rpow_natCast]
    rw [hc, hp]
    push_cast
    ring
  refine IsBigO.congr' ?_ (hid.mono fun _ h => h.symm) (EventuallyEq.refl _ _)
  refine IsBigO.fun_sum fun j _ => ?_
  have h1 : (fun r : ℝ => R j ((r ^ ((1 : ℝ) / (e : ℝ)) : ℝ) : ℂ)) =O[𝓝[>] (0 : ℝ)]
      fun r : ℝ => (r ^ ((1 : ℝ) / (e : ℝ))) ^ M := by
    refine ((hR j).comp_tendsto hs).congr' (EventuallyEq.refl _ _) ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    have hr : (0 : ℝ) < r := hr
    simp [abs_of_pos (Real.rpow_pos_of_pos hr _)]
  have h2 : (fun r : ℝ => ((Real.log r : ℝ) : ℂ) ^ j * ((r ^ ((k₀ : ℝ) / (e : ℝ)) : ℝ) : ℂ))
      =O[𝓝[>] (0 : ℝ)] fun r : ℝ => Real.log r ^ j * r ^ ((k₀ : ℝ) / (e : ℝ)) :=
    IsBigO.of_bound 1 (Eventually.of_forall fun r => by simp)
  refine ((h2.mul h1).congr' (EventuallyEq.refl _ _) ?_).trans
    (cex_log_pow_rpow j (a := ((k₀ : ℝ) + M) / (e : ℝ)) (b := ((K : ℝ) - 1 / 2) / (e : ℝ)) ?_)
  · filter_upwards [self_mem_nhdsWithin] with r hr
    have hr : (0 : ℝ) < r := hr
    rw [mul_assoc]
    congr 1
    rw [show ((k₀ : ℝ) + M) / (e : ℝ) = (k₀ : ℝ) / (e : ℝ) + (1 : ℝ) / (e : ℝ) * (M : ℝ) by ring,
      Real.rpow_add hr, Real.rpow_mul hr.le, Real.rpow_natCast]
  · rw [div_lt_div_iff_of_pos_right he]
    have : K - k₀ ≤ (M : ℤ) := by omega
    have : (K : ℝ) - k₀ ≤ (M : ℝ) := by exact_mod_cast this
    linarith

/-! ## Uniqueness -/

/-- A real polynomial function tending to `0` at `-∞` has zero coefficients. -/
theorem cex_real_poly (a : ℕ → ℝ) (N : ℕ)
    (h : Tendsto (fun y : ℝ => ∑ j ∈ Finset.range N, a j * (-y) ^ j) atTop (𝓝 0)) :
    ∀ j < N, a j = 0 := by
  classical
  let Q : Polynomial ℝ := ∑ j ∈ Finset.range N, Polynomial.C (a j * (-1) ^ j) * Polynomial.X ^ j
  have hQ : Tendsto (fun y : ℝ => Polynomial.eval y Q) atTop (𝓝 0) := by
    refine h.congr fun y => ?_
    simp only [Q, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [neg_pow]
    ring
  have hQ0 : Q = 0 := Polynomial.leadingCoeff_eq_zero.1 ((Polynomial.tendsto_nhds_iff Q).1 hQ).1
  intro j hj
  have hc : Q.coeff j = a j * (-1) ^ j := by
    simp only [Q, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hb
      simp [hb.symm]
    · intro hn
      exact absurd (Finset.mem_range.2 hj) hn
  rw [hQ0, Polynomial.coeff_zero] at hc
  have : (-1 : ℝ) ^ j ≠ 0 := pow_ne_zero _ (by norm_num)
  exact (mul_eq_zero.1 hc.symm).resolve_right this

/-- A complex polynomial in `log r` tending to `0` at `0+` has zero coefficients. -/
theorem cex_log_poly (a : ℕ → ℂ) (N : ℕ)
    (h : Tendsto (fun r : ℝ => ∑ j ∈ Finset.range N, a j * ((Real.log r : ℝ) : ℂ) ^ j)
      (𝓝[>] (0 : ℝ)) (𝓝 0)) : ∀ j < N, a j = 0 := by
  have ht : Tendsto (fun y : ℝ => Real.exp (-y)) atTop (𝓝[>] (0 : ℝ)) :=
    Real.tendsto_exp_atBot_nhdsGT.comp tendsto_neg_atTop_atBot
  have h' : Tendsto (fun y : ℝ => ∑ j ∈ Finset.range N, a j * (((-y) ^ j : ℝ) : ℂ))
      atTop (𝓝 0) := by
    refine (h.comp ht).congr fun y => ?_
    simp
  have hre := (Complex.continuous_re.tendsto 0).comp h'
  have him := (Complex.continuous_im.tendsto 0).comp h'
  have hre' := cex_real_poly (fun j => (a j).re) N (by
    refine hre.congr fun y => ?_
    simp [Complex.re_sum, -Complex.ofReal_pow, -Complex.ofReal_neg])
  have him' := cex_real_poly (fun j => (a j).im) N (by
    refine him.congr fun y => ?_
    simp [Complex.im_sum, -Complex.ofReal_pow, -Complex.ofReal_neg])
  intro j hj
  exact Complex.ext (hre' j hj) (him' j hj)

/-- The zero-extended coefficient array. -/
def cexExt (c : ℤ → ℕ → ℂ) (k₀ : ℤ) (J : ℕ) (k : ℤ) (j : ℕ) : ℂ :=
  if k₀ ≤ k ∧ j ≤ J then c k j else 0

theorem cex_plPartial_ext (e : ℕ) {k₀ k₁ : ℤ} (K : ℤ) {J J₁ : ℕ} (c : ℤ → ℕ → ℂ) (r : ℝ)
    (hk : k₁ ≤ k₀) (hJ : J ≤ J₁) :
    plPartial e k₀ K J c r = plPartial e k₁ K J₁ (cexExt c k₀ J) r := by
  unfold plPartial
  rw [← Finset.sum_subset (Finset.Ico_subset_Ico_left hk)]
  · refine Finset.sum_congr rfl fun k hk' => ?_
    rw [← Finset.sum_subset (Finset.range_subset_range.2 (Nat.succ_le_succ hJ))]
    · refine Finset.sum_congr rfl fun j hj => ?_
      have h1 : k₀ ≤ k := (Finset.mem_Ico.1 hk').1
      have h2 : j ≤ J := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
      simp [cexExt, h1, h2]
    · intro j _ hj
      have : ¬ j ≤ J := fun h => hj (Finset.mem_range.2 (Nat.lt_succ_of_le h))
      simp [cexExt, this]
  · intro k hk1 hk2
    have : ¬ k₀ ≤ k := fun h => hk2 (Finset.mem_Ico.2 ⟨h, (Finset.mem_Ico.1 hk1).2⟩)
    simp [cexExt, this]

/-- One step of the uniqueness induction. -/
theorem cex_step {e : ℕ} (he : 0 < e) {k₁ : ℤ} {J₁ : ℕ} {d : ℤ → ℕ → ℂ} (k : ℤ) (hk : k₁ ≤ k)
    (hprev : ∀ k', k₁ ≤ k' → k' < k → ∀ j ≤ J₁, d k' j = 0)
    (hD : (fun r : ℝ => plPartial e k₁ (k + 1) J₁ d r) =O[𝓝[>] (0 : ℝ)]
      fun r : ℝ => r ^ ((((k + 1 : ℤ) : ℝ) - 1 / 2) / (e : ℝ))) :
    ∀ j ≤ J₁, d k j = 0 := by
  have he' : (0 : ℝ) < e := by exact_mod_cast he
  have hpl : ∀ r : ℝ, plPartial e k₁ (k + 1) J₁ d r =
      ((r ^ ((k : ℝ) / (e : ℝ)) : ℝ) : ℂ) *
        ∑ j ∈ Finset.range (J₁ + 1), d k j * ((Real.log r : ℝ) : ℂ) ^ j := by
    intro r
    unfold plPartial
    rw [Finset.sum_eq_single k]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    · intro k' hk' hne
      have hk' := Finset.mem_Ico.1 hk'
      refine Finset.sum_eq_zero fun j hj => ?_
      rw [hprev k' hk'.1 (by omega) j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))]
      simp
    · intro hn
      exact absurd (Finset.mem_Ico.2 ⟨hk, by omega⟩) hn
  have hO : (fun r : ℝ => ∑ j ∈ Finset.range (J₁ + 1), d k j * ((Real.log r : ℝ) : ℂ) ^ j)
      =O[𝓝[>] (0 : ℝ)] fun r : ℝ => r ^ ((1 : ℝ) / (2 * (e : ℝ))) := by
    have h1 : (fun r : ℝ => ((r ^ (-((k : ℝ) / (e : ℝ))) : ℝ) : ℂ)) =O[𝓝[>] (0 : ℝ)]
        fun r : ℝ => r ^ (-((k : ℝ) / (e : ℝ))) :=
      IsBigO.of_bound 1 (Eventually.of_forall fun r => by simp)
    refine (h1.mul hD).congr' ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with r hr
      have hr : (0 : ℝ) < r := hr
      rw [hpl r, ← mul_assoc, ← Complex.ofReal_mul, ← Real.rpow_add hr]
      simp
    · filter_upwards [self_mem_nhdsWithin] with r hr
      have hr : (0 : ℝ) < r := hr
      rw [← Real.rpow_add hr]
      congr 1
      push_cast
      field_simp
      ring
  have ht := hO.trans_tendsto (cex_tendsto_rpow_zero (a := (1 : ℝ) / (2 * (e : ℝ))) (by positivity))
  intro j hj
  exact cex_log_poly (fun j => d k j) (J₁ + 1) ht j (Nat.lt_succ_of_le hj)

/-- Uniqueness of the coefficients (same denominator e). -/
theorem PLExp'.unique {P : ℝ → ℂ} {e : ℕ} {k₀ k₀' : ℤ} {J J' : ℕ} {c c' : ℤ → ℕ → ℂ}
    (h : PLExp' P e k₀ J c) (h' : PLExp' P e k₀' J' c') (k : ℤ) (j : ℕ) :
    (if k₀ ≤ k ∧ j ≤ J then c k j else 0) = (if k₀' ≤ k ∧ j ≤ J' then c' k j else 0) := by
  set k₁ : ℤ := min k₀ k₀' with hk₁
  set J₁ : ℕ := max J J' with hJ₁
  let d : ℤ → ℕ → ℂ := fun k j => cexExt c k₀ J k j - cexExt c' k₀' J' k j
  have hD : ∀ K : ℤ, (fun r : ℝ => plPartial e k₁ K J₁ d r) =O[𝓝[>] (0 : ℝ)]
      fun r : ℝ => r ^ (((K : ℝ) - 1 / 2) / (e : ℝ)) := by
    intro K
    refine ((h'.asymp K).sub (h.asymp K)).congr_left fun r => ?_
    rw [cex_plPartial_ext e K c r (min_le_left k₀ k₀') (le_max_left J J'),
      cex_plPartial_ext e K c' r (min_le_right k₀ k₀') (le_max_right J J')]
    simp only [plPartial, d, sub_mul, Finset.sum_sub_distrib]
    ring
  have hind : ∀ n : ℕ, ∀ j ≤ J₁, d (k₁ + n) j = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      refine cex_step h.pos (k₁ + n) (by omega) ?_ (hD _)
      intro k' hk1 hk2 j hj
      obtain ⟨m, rfl⟩ : ∃ m : ℕ, k' = k₁ + m := ⟨(k' - k₁).toNat, by omega⟩
      exact ih m (by omega) j hj
  have hd : d k j = 0 := by
    by_cases hk : k₁ ≤ k
    · by_cases hj : j ≤ J₁
      · obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = k₁ + m := ⟨(k - k₁).toNat, by omega⟩
        exact hind m j hj
      · have h1 : ¬ j ≤ J := fun hh => hj (hh.trans (le_max_left _ _))
        have h2 : ¬ j ≤ J' := fun hh => hj (hh.trans (le_max_right _ _))
        simp [d, cexExt, h1, h2]
    · have h1 : ¬ k₀ ≤ k := fun hh => hk ((min_le_left _ _).trans hh)
      have h2 : ¬ k₀' ≤ k := fun hh => hk ((min_le_right _ _).trans hh)
      simp [d, cexExt, h1, h2]
  exact sub_eq_zero.1 hd

/-! ## `PLExp` is too strong -/

/-- The notion `PLExp` (remainder after the exponents `< K/e` is `O(r^{K/e})`) fails for a
convergent expansion with a logarithm at the exponent `K/e`: `P(r) = r log r`. -/
theorem cex_not_plExp : ∃ (P : ℝ → ℂ) (g : ℕ → ℂ → ℂ), ConvExp P 1 1 1 g ∧
    (∀ r : ℝ, 0 < r → P r = ((r * Real.log r : ℝ) : ℂ)) ∧ ∀ c, ¬ PLExp P 1 1 1 c := by
  refine ⟨fun r => ((r * Real.log r : ℝ) : ℂ), fun j _ => if j = 1 then 1 else 0,
    ⟨one_pos, fun j => analyticAt_const, ?_⟩, fun _ _ => rfl, ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with r hr
    simp
    ring
  · intro c hc
    have h1 := hc.asymp 1
    simp only [plPartial, Finset.Ico_self, Finset.sum_empty, sub_zero] at h1
    have h2 : (fun r : ℝ => Real.log r) =O[𝓝[>] (0 : ℝ)] fun _ : ℝ => (1 : ℝ) := by
      have h3 : (fun r : ℝ => r⁻¹) =O[𝓝[>] (0 : ℝ)] fun r : ℝ => r⁻¹ := isBigO_refl _ _
      refine ((Complex.isBigO_ofReal_left.1 h1).mul h3).congr' ?_ ?_
      · filter_upwards [self_mem_nhdsWithin] with r hr
        have hr : (0 : ℝ) < r := hr
        field_simp
      · filter_upwards [self_mem_nhdsWithin] with r hr
        have hr : (0 : ℝ) < r := hr
        simp [hr.ne']
    obtain ⟨C, hC⟩ := h2.bound
    have h4 : ∀ᶠ r in 𝓝[>] (0 : ℝ), Real.log r < -(C + 1) :=
      Real.tendsto_log_nhdsGT_zero.eventually (eventually_lt_atBot _)
    obtain ⟨r, hr1, hr2⟩ := (hC.and h4).exists
    simp only [Real.norm_eq_abs, abs_one, mul_one] at hr1
    have := neg_abs_le (Real.log r)
    linarith

end SemialgMoments.ArithVar
