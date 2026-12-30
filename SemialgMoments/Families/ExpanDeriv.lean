module

public import SemialgMoments.Families.ExpanAlg

/-!
# Derivatives of expansions

`ConvExp.deriv`: if `P = Σ_{j ≤ J} (log r)^j r^{k₀/e} g_j(r^{1/e})` near `0+`, then
`P' = Σ_{j ≤ J} (log r)^j r^{(k₀-e)/e} (gD g)_j(r^{1/e})`, with
`(gD g)_j(w) = (j+1) g_{j+1}(w) + (k₀/e) g_j(w) + (1/e) w g_j'(w)`.

`convCoeff_gD_mem`: the coefficients of `P'` are `ℚ`-combinations of those of `P`; so any
`ℚ`-subspace of `ℂ` containing the coefficients of `P` contains those of `P'`.
-/

@[expose] public section
noncomputable section

open Filter Topology Set Complex Finset

namespace SemialgMoments.ArithVar

/-- The coefficient functions of the derivative. -/
def gD (e : ℕ) (k₀ : ℤ) (J : ℕ) (g : ℕ → ℂ → ℂ) : ℕ → ℂ → ℂ := fun j w =>
  ((j : ℂ) + 1) * padG J g (j + 1) w + ((k₀ : ℂ) / e) * padG J g j w +
    (1 / (e : ℂ)) * (w * deriv (padG J g j) w)

theorem gD_an {e : ℕ} {k₀ : ℤ} {J : ℕ} {g : ℕ → ℂ → ℂ} (h : ∀ j, AnalyticAt ℂ (g j) 0)
    (j : ℕ) : AnalyticAt ℂ (gD e k₀ J g j) 0 := by
  have h1 := padG_an (J := J) h (j + 1)
  have h2 := padG_an (J := J) h j
  exact ((analyticAt_const.mul h1).add (analyticAt_const.mul h2)).add
    (analyticAt_const.mul (analyticAt_id.mul h2.deriv))

/-- The reindexing of the `log`-derivative terms. -/
theorem sum_log_shift (J : ℕ) (L : ℂ) (X X' : ℕ → ℂ) (hX : ∀ i, 1 ≤ i → i ≤ J → X' i = X i)
    (hJ : X' (J + 1) = 0) :
    ∑ j ∈ range (J + 1), (j : ℂ) * L ^ (j - 1) * X j =
      ∑ j ∈ range (J + 1), ((j : ℂ) + 1) * L ^ j * X' (j + 1) := by
  rw [Finset.sum_range_succ', Finset.sum_range_succ]
  simp only [Nat.cast_zero, zero_mul, add_zero, hJ, mul_zero]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mem_range] at hj
  rw [hX (j + 1) (by omega) (by omega), Nat.add_sub_cancel]
  push_cast
  ring

/-- **The derivative of an expansion.** -/
theorem ConvExp.deriv {P : ℝ → ℂ} {e : ℕ} {k₀ : ℤ} {J : ℕ} {g : ℕ → ℂ → ℂ}
    (hc : ConvExp P e k₀ J g) : ConvExp (_root_.deriv P) e (k₀ - e) J (gD e k₀ J g) := by
  have he := hc.pos
  have he' : (e : ℝ) ≠ 0 := by exact_mod_cast he.ne'
  refine ⟨he, gD_an hc.an, ?_⟩
  -- analyticity along the path `r ↦ r^{1/e}`
  have htend : Tendsto (fun r : ℝ => (((r ^ ((1 : ℝ) / (e : ℝ)) : ℝ)) : ℂ)) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun r : ℝ => r ^ ((1 : ℝ) / (e : ℝ))) (𝓝[>] 0) (𝓝 0) := by
      have := (Real.continuousAt_rpow_const 0 ((1 : ℝ) / e) (Or.inr (by positivity))).tendsto
      rw [Real.zero_rpow (by positivity)] at this
      exact this.mono_left nhdsWithin_le_nhds
    have := (continuous_ofReal.tendsto 0).comp h1
    rw [ofReal_zero] at this
    exact this
  have han : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ j ∈ range (J + 1),
      AnalyticAt ℂ (g j) (((r ^ ((1 : ℝ) / (e : ℝ)) : ℝ)) : ℂ) := by
    rw [Filter.eventually_all_finset]
    exact fun j _ => htend.eventually (hc.an j).eventually_analyticAt
  obtain ⟨ε, hε, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (hc.eq.and han)
  filter_upwards [Ioo_mem_nhdsGT hε] with r hr
  have hr0 : 0 < r := hr.1
  -- `P` agrees with the explicit sum near `r`
  set F : ℝ → ℂ := fun r => ∑ j ∈ range (J + 1),
    ((Real.log r : ℝ) : ℂ) ^ j * ((r ^ ((k₀ : ℝ) / (e : ℝ)) : ℝ) : ℂ) *
      g j ((r ^ ((1 : ℝ) / (e : ℝ)) : ℝ) : ℂ) with hFdef
  have hPF : P =ᶠ[𝓝 r] F := by
    filter_upwards [Ioo_mem_nhds hr.1 hr.2] with r' hr'
    exact (hsub hr').1
  rw [hPF.deriv_eq]
  -- the derivative of each term
  set a : ℝ := (k₀ : ℝ) / e with hadef
  set p : ℝ := (1 : ℝ) / e with hpdef
  set W : ℝ := r ^ p
  set B : ℝ := r ^ (((k₀ - e : ℤ) : ℝ) / (e : ℝ)) with hBdef
  have hexp : ((k₀ - e : ℤ) : ℝ) / e = a - 1 := by rw [hadef]; push_cast; field_simp
  have hanr := (hsub hr).2
  have hterm : ∀ j ∈ range (J + 1), HasDerivAt
      (fun r' : ℝ => ((Real.log r' : ℝ) : ℂ) ^ j * ((r' ^ a : ℝ) : ℂ) * g j ((r' ^ p : ℝ) : ℂ))
      (((j : ℂ) * ((Real.log r : ℝ) : ℂ) ^ (j - 1) * ((r⁻¹ : ℝ) : ℂ) * ((r ^ a : ℝ) : ℂ) +
          ((Real.log r : ℝ) : ℂ) ^ j * ((a * r ^ (a - 1) : ℝ) : ℂ)) * g j (W : ℂ) +
        ((Real.log r : ℝ) : ℂ) ^ j * ((r ^ a : ℝ) : ℂ) *
          (_root_.deriv (g j) (W : ℂ) * ((p * r ^ (p - 1) : ℝ) : ℂ))) r := by
    intro j hj
    have h1 := ((Real.hasDerivAt_log hr0.ne').ofReal_comp).pow j
    have h2 := (Real.hasDerivAt_rpow_const (p := a) (Or.inl hr0.ne')).ofReal_comp
    have h3 : HasDerivAt (fun r' : ℝ => g j ((r' ^ p : ℝ) : ℂ))
        (_root_.deriv (g j) (W : ℂ) * ((p * r ^ (p - 1) : ℝ) : ℂ)) r :=
      ((hanr j hj).differentiableAt.hasDerivAt).comp r
        ((Real.hasDerivAt_rpow_const (p := p) (Or.inl hr0.ne')).ofReal_comp)
    have := (h1.mul h2).mul h3
    convert this using 1
  have hsum := HasDerivAt.fun_sum hterm
  rw [show F = fun r' : ℝ => ∑ j ∈ range (J + 1),
    ((Real.log r' : ℝ) : ℂ) ^ j * ((r' ^ a : ℝ) : ℂ) * g j ((r' ^ p : ℝ) : ℂ) from rfl,
    hsum.deriv]
  -- real identities
  have hB2 : r ^ (a - 1) = B := by rw [hBdef, hexp]
  have hB1 : r⁻¹ * r ^ a = B := by
    rw [← hB2, Real.rpow_sub_one hr0.ne']
    field_simp
  have hB3 : r ^ a * r ^ (p - 1) = B * W := by
    rw [← Real.rpow_add hr0, ← hB2, ← Real.rpow_add hr0]
    congr 1; ring
  -- the sum
  have hgj : ∀ j ∈ range (J + 1), padG J g j = g j := fun j hj => by
    rw [Finset.mem_range] at hj; funext w; simp [padG, show j ≤ J by omega]
  have hshift := sum_log_shift J ((Real.log r : ℝ) : ℂ) (fun j => (B : ℂ) * g j (W : ℂ))
    (fun j => (B : ℂ) * padG J g j (W : ℂ))
    (fun i _ hi => by simp [padG, hi]) (by simp [padG])
  simp only [gD]
  have hlhs : ∀ j ∈ range (J + 1),
      ((j : ℂ) * ((Real.log r : ℝ) : ℂ) ^ (j - 1) * ((r⁻¹ : ℝ) : ℂ) * ((r ^ a : ℝ) : ℂ) +
          ((Real.log r : ℝ) : ℂ) ^ j * ((a * r ^ (a - 1) : ℝ) : ℂ)) * g j (W : ℂ) +
        ((Real.log r : ℝ) : ℂ) ^ j * ((r ^ a : ℝ) : ℂ) *
          (_root_.deriv (g j) (W : ℂ) * ((p * r ^ (p - 1) : ℝ) : ℂ)) =
      (j : ℂ) * ((Real.log r : ℝ) : ℂ) ^ (j - 1) * ((B : ℂ) * g j (W : ℂ)) +
        ((Real.log r : ℝ) : ℂ) ^ j * (B : ℂ) *
          (((k₀ : ℂ) / e) * padG J g j (W : ℂ) +
            (1 / (e : ℂ)) * ((W : ℂ) * _root_.deriv (padG J g j) (W : ℂ))) := by
    intro j hj
    rw [hgj j hj]
    have e1 : ((r⁻¹ : ℝ) : ℂ) * ((r ^ a : ℝ) : ℂ) = (B : ℂ) := by
      rw [← ofReal_mul, hB1]
    have e2 : ((a * r ^ (a - 1) : ℝ) : ℂ) = ((k₀ : ℂ) / e) * (B : ℂ) := by
      rw [hB2, hadef]; push_cast; ring
    have e3 : ((r ^ a : ℝ) : ℂ) * ((p * r ^ (p - 1) : ℝ) : ℂ) = (1 / (e : ℂ)) * ((B : ℂ) * (W : ℂ)) := by
      rw [← ofReal_mul, show r ^ a * (p * r ^ (p - 1)) = p * (r ^ a * r ^ (p - 1)) by ring, hB3]
      rw [hpdef]; push_cast; ring
    linear_combination ((j : ℂ) * ((Real.log r : ℝ) : ℂ) ^ (j - 1) * g j (W : ℂ)) * e1 +
      (((Real.log r : ℝ) : ℂ) ^ j * g j (W : ℂ)) * e2 +
      (((Real.log r : ℝ) : ℂ) ^ j * _root_.deriv (g j) (W : ℂ)) * e3
  rw [Finset.sum_congr rfl hlhs, Finset.sum_add_distrib, hshift, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  push_cast
  ring

/-- Iterated derivatives of an expansion. -/
def gDIter (e : ℕ) (k₀ : ℤ) (J : ℕ) (g : ℕ → ℂ → ℂ) : ℕ → (ℕ → ℂ → ℂ)
  | 0 => g
  | n + 1 => gD e (k₀ - n * e) J (gDIter e k₀ J g n)

theorem ConvExp.iteratedDeriv {P : ℝ → ℂ} {e : ℕ} {k₀ : ℤ} {J : ℕ} {g : ℕ → ℂ → ℂ}
    (hc : ConvExp P e k₀ J g) (n : ℕ) :
    ConvExp (_root_.iteratedDeriv n P) e (k₀ - n * e) J (gDIter e k₀ J g n) := by
  induction n with
  | zero => simpa [gDIter] using hc
  | succ n ih =>
    rw [iteratedDeriv_succ]
    have := ih.deriv
    rw [show k₀ - n * e - e = k₀ - ((n + 1 : ℕ) : ℤ) * e by push_cast; ring] at this
    exact this

/-! ### Coefficients -/

theorem opsT_id_mul_deriv {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (n : ℕ) :
    opsT n (fun w => w * _root_.deriv f w) = n * opsT n f := by
  have h1 := taylor_mul (f := fun w => w) (g := _root_.deriv f) analyticAt_id hf.deriv
  have h2 := congrArg (PowerSeries.coeff n) h1
  simp only [taylor, PowerSeries.coeff_mk] at h2
  rw [h2]
  have hX : PowerSeries.mk (fun n => opsT n fun w : ℂ => w) = PowerSeries.X := by
    ext m
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_X]
    rcases m with _ | _ | m
    · simp [opsT]
    · simp [opsT, iteratedDeriv_one]
    · have h0 : iteratedDeriv (m + 2) (fun w : ℂ => w) 0 = 0 := by
        rw [iteratedDeriv_succ', show _root_.deriv (fun w : ℂ => w) = fun _ => 1 from deriv_id'', iteratedDeriv_const]
        simp
      simp [opsT, h0]
  rw [hX]
  rcases n with _ | n
  · simp
  · rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk, opsT, opsT,
      ← iteratedDeriv_succ', Nat.factorial_succ]
    push_cast
    field_simp

theorem opsT_const_mul {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (c : ℂ) (n : ℕ) :
    opsT n (fun w => c * f w) = c * opsT n f := by
  unfold opsT
  rw [iteratedDeriv_const_mul c hf.contDiffAt]
  ring

/-- **The coefficients of the derivative** are rational combinations of the coefficients. -/
theorem convCoeff_gD_mem {e : ℕ} (he : 0 < e) {k₀ : ℤ} {J : ℕ} {g : ℕ → ℂ → ℂ}
    (han : ∀ j, AnalyticAt ℂ (g j) 0) (V : Submodule ℚ ℂ)
    (hV : ∀ k j, j ≤ J → convCoeff g k₀ k j ∈ V) :
    ∀ k j, j ≤ J → convCoeff (gD e k₀ J g) (k₀ - e) k j ∈ V := by
  intro k j hj
  have hq : ∀ (q : ℚ) {c : ℂ}, c ∈ V → (q : ℂ) * c ∈ V := fun q c hc => by
    have := V.smul_mem q hc
    rwa [Rat.smul_def] at this
  rw [convCoeff_eq_opsT]
  split_ifs with hk
  · set n := (k - (k₀ - e)).toNat with hn
    have hpa := padG_an (J := J) han
    have hlin : opsT n (gD e k₀ J g j) =
        ((j : ℂ) + 1) * opsT n (padG J g (j + 1)) + ((k₀ : ℂ) / e) * opsT n (padG J g j) +
          (1 / (e : ℂ)) * (n * opsT n (padG J g j)) := by
      rw [← opsT_id_mul_deriv (hpa j)]
      show opsT n (fun w => ((j : ℂ) + 1) * padG J g (j + 1) w + ((k₀ : ℂ) / e) * padG J g j w +
        (1 / (e : ℂ)) * (w * _root_.deriv (padG J g j) w)) = _
      have a1 : AnalyticAt ℂ (fun w => ((j : ℂ) + 1) * padG J g (j + 1) w) 0 :=
        analyticAt_const.mul (hpa _)
      have a2 : AnalyticAt ℂ (fun w => ((k₀ : ℂ) / e) * padG J g j w) 0 :=
        analyticAt_const.mul (hpa _)
      have a3 : AnalyticAt ℂ (fun w => w * _root_.deriv (padG J g j) w) 0 :=
        analyticAt_id.mul (hpa j).deriv
      have a4 : AnalyticAt ℂ (fun w => (1 / (e : ℂ)) * (w * _root_.deriv (padG J g j) w)) 0 :=
        analyticAt_const.mul a3
      rw [opsT_add (f := fun w => ((j : ℂ) + 1) * padG J g (j + 1) w + ((k₀ : ℂ) / e) * padG J g j w)
          (g := fun w => (1 / (e : ℂ)) * (w * _root_.deriv (padG J g j) w)) (a1.add a2) a4,
        opsT_add (f := fun w => ((j : ℂ) + 1) * padG J g (j + 1) w)
          (g := fun w => ((k₀ : ℂ) / e) * padG J g j w) a1 a2,
        opsT_const_mul (hpa _), opsT_const_mul (hpa _), opsT_const_mul a3]
    rw [hlin]
    -- each Taylor coefficient is a coefficient of `P`
    have hc : ∀ i, i ≤ J → opsT n (padG J g i) = convCoeff g k₀ (k + e) i := by
      intro i hi
      have hp : padG J g i = g i := funext fun w => ite_eq_left hi
      rw [hp, convCoeff_eq_opsT, ite_eq_left (by omega), show (k + e - k₀).toNat = n by omega]
    refine V.add_mem (V.add_mem ?_ ?_) ?_
    · by_cases hj1 : j + 1 ≤ J
      · rw [hc _ hj1]
        have := hq ((j : ℚ) + 1) (hV (k + e) (j + 1) hj1)
        push_cast at this; exact this
      · have hp : padG J g (j + 1) = fun _ => 0 := funext fun w => ite_eq_right hj1
        rw [hp, show opsT n (fun _ : ℂ => (0 : ℂ)) = 0 by simp [opsT], mul_zero]
        exact V.zero_mem
    · rw [hc _ hj]
      have := hq ((k₀ : ℚ) / e) (hV (k + e) j hj)
      push_cast at this; exact this
    · rw [hc _ hj, ← mul_assoc]
      have := hq ((1 : ℚ) / e * n) (hV (k + e) j hj)
      push_cast at this; exact this
  · exact V.zero_mem

theorem convCoeff_gDIter_mem {e : ℕ} (he : 0 < e) {k₀ : ℤ} {J : ℕ} {g : ℕ → ℂ → ℂ}
    (han : ∀ j, AnalyticAt ℂ (g j) 0) (V : Submodule ℚ ℂ)
    (hV : ∀ k j, j ≤ J → convCoeff g k₀ k j ∈ V) (n : ℕ) :
    ∀ k j, j ≤ J → convCoeff (gDIter e k₀ J g n) (k₀ - n * e) k j ∈ V := by
  have hanI : ∀ n j, AnalyticAt ℂ (gDIter e k₀ J g n j) 0 := by
    intro n
    induction n with
    | zero => exact han
    | succ n ih => exact gD_an ih
  induction n with
  | zero => simpa [gDIter] using hV
  | succ n ih =>
    have := convCoeff_gD_mem he (hanI n) V ih
    rw [show k₀ - n * e - e = k₀ - ((n + 1 : ℕ) : ℤ) * e by push_cast; ring] at this
    exact this

end SemialgMoments.ArithVar
