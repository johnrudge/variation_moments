module

public import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
public import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Elementary estimates for ratios of Gamma values

The weights of the Gaussian expansion are `C(m,K) Γ((d(m-K)+k+n)/2) / Γ((dm+n)/2)`.
`gWeight_le` bounds them by `C 2^K/K!`, and `tendsto_gWeight` computes their limits.
-/

open Real Filter Topology Finset Set
open scoped Nat

@[expose] public section
noncomputable section

namespace SemialgMoments

theorem exists_Gamma_lower : ∃ γ₀ > 0, ∀ y : ℝ, 1 / 2 ≤ y → γ₀ ≤ Gamma y := by
  have hc : ContinuousOn Gamma (Icc (1 / 2 : ℝ) 2) := fun y hy =>
    (differentiableAt_Gamma fun m => by
      have : (0 : ℝ) < y := by linarith [hy.1]
      have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      intro h; linarith).continuousAt.continuousWithinAt
  obtain ⟨y₀, hy₀, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 (by norm_num)) hc
  refine ⟨min (Gamma y₀) 1, lt_min (Gamma_pos_of_pos (by linarith [hy₀.1])) one_pos, fun y hy => ?_⟩
  rcases le_total y 2 with h | h
  · exact (min_le_left _ _).trans (hmin ⟨hy, h⟩)
  · refine (min_le_right _ _).trans ?_
    rw [← Gamma_two]
    exact Gamma_strictMonoOn_Ici.monotoneOn (le_refl (2 : ℝ)) h h

theorem exists_Gamma_ratio_le : ∃ Cg ≥ 1, ∀ x y : ℝ, 1 / 2 ≤ x → x ≤ y → Gamma x ≤ Cg * Gamma y := by
  obtain ⟨γ₀, hγ₀, hlow⟩ := exists_Gamma_lower
  refine ⟨max 1 (Gamma (1 / 2) / γ₀), le_max_left _ _, fun x y hx hxy => ?_⟩
  have hy0 : 0 < Gamma y := Gamma_pos_of_pos (by linarith)
  have h1 := convexOn_Gamma.le_max_of_mem_Icc (x := 1 / 2) (y := y) (z := x)
    (show (1 / 2 : ℝ) ∈ Set.Ioi 0 by norm_num) (show y ∈ Set.Ioi 0 from by
      simp only [Set.mem_Ioi]; linarith)
    ⟨hx, hxy⟩
  refine h1.trans (max_le ?_ ?_)
  · calc Gamma (1 / 2) = Gamma (1 / 2) / γ₀ * γ₀ := by field_simp
      _ ≤ max 1 (Gamma (1 / 2) / γ₀) * Gamma y := by
          gcongr
          · exact le_max_right _ _
          · exact hlow y (by linarith)
  · exact le_mul_of_one_le_left hy0.le (le_max_left _ _)

/-- `Γ(z) = Γ(z - K) ∏_{j<K} (z - 1 - j)`. -/
theorem Gamma_eq_prod {z : ℝ} (K : ℕ) (hz : (K : ℝ) < z) :
    Gamma z = Gamma (z - K) * ∏ j ∈ range K, (z - 1 - j) := by
  induction K generalizing z with
  | zero => simp
  | succ K ih =>
    have h1 : (K : ℝ) < z - 1 := by push_cast at hz; linarith
    have h2 := ih h1
    have h3 : Gamma z = (z - 1) * Gamma (z - 1) := by
      have := Gamma_add_one (s := z - 1) (by linarith)
      rwa [sub_add_cancel] at this
    rw [h3, h2, prod_range_succ', Nat.cast_succ]
    have : ∀ j ∈ range K, z - 1 - 1 - (j : ℝ) = z - 1 - ((j + 1 : ℕ) : ℝ) := fun j _ => by
      push_cast; ring
    rw [prod_congr rfl this]
    have e : z - 1 - (K : ℝ) = z - (K + 1) := by ring
    rw [e]
    push_cast
    ring

/-- The weights of the Gaussian expansion. -/
def gWeight (n d m K k : ℕ) : ℝ :=
  (m.choose K : ℝ) * Gamma (((d * (m - K) + k + n : ℕ) : ℝ) / 2) / Gamma (((d * m + n : ℕ) : ℝ) / 2)

theorem gWeight_nonneg (n d m K k : ℕ) (hn : 1 ≤ n) : 0 ≤ gWeight n d m K k := by
  unfold gWeight
  have h1 : (0 : ℝ) < ((d * (m - K) + k + n : ℕ) : ℝ) / 2 := by
    have : (1 : ℝ) ≤ ((d * (m - K) + k + n : ℕ) : ℝ) := by exact_mod_cast (by omega)
    positivity
  have h2 : (0 : ℝ) < ((d * m + n : ℕ) : ℝ) / 2 := by
    have : (1 : ℝ) ≤ ((d * m + n : ℕ) : ℝ) := by exact_mod_cast (by omega)
    positivity
  have := Gamma_pos_of_pos h1
  have := Gamma_pos_of_pos h2
  positivity

/-- The decomposition of the weights. -/
theorem gWeight_eq {n e m K k : ℕ} (hn : 1 ≤ n) (hK : K ≤ m) :
    gWeight n (e + 2) m K k = 1 / (K ! : ℝ) *
      ((∏ j ∈ range K, ((m - j : ℕ) : ℝ) / (((e + 2) * m + n : ℕ) / 2 - 1 - j)) *
        (Gamma ((((e + 2) * (m - K) + k + n : ℕ) : ℝ) / 2) /
          Gamma ((((e + 2) * m + n : ℕ) : ℝ) / 2 - K))) := by
  set z : ℝ := (((e + 2) * m + n : ℕ) : ℝ) / 2
  have hz : (K : ℝ) < z := by
    simp only [z]
    have : (2 * K + 1 : ℝ) ≤ (((e + 2) * m + n : ℕ) : ℝ) := by
      have : 2 * K + 1 ≤ (e + 2) * m + n := by nlinarith
      exact_mod_cast this
    linarith
  have hpos : ∀ j ∈ range K, (0 : ℝ) < z - 1 - j := fun j hj => by
    have := mem_range.1 hj
    have : (j : ℝ) + 1 ≤ K := by exact_mod_cast this
    linarith
  rw [gWeight, Gamma_eq_prod K hz, prod_div_distrib]
  have h1 : (m.choose K : ℝ) * K ! = ∏ j ∈ range K, ((m - j : ℕ) : ℝ) := by
    rw [← Nat.cast_prod, ← Nat.descFactorial_eq_prod_range, Nat.descFactorial_eq_factorial_mul_choose]
    push_cast; ring
  have h2 : (0 : ℝ) < Gamma (z - K) := Gamma_pos_of_pos (by linarith)
  have h3 : (0 : ℝ) < ∏ j ∈ range K, (z - 1 - j) := prod_pos hpos
  have h4 : (K ! : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero K
  rw [← h1]
  field_simp

theorem gWeight_le {n e m K k : ℕ} (hn : 1 ≤ n) (hK : K ≤ m) (hk : k ≤ K * e) {Cg : ℝ}
    (hCg : ∀ x y : ℝ, 1 / 2 ≤ x → x ≤ y → Gamma x ≤ Cg * Gamma y) :
    gWeight n (e + 2) m K k ≤ Cg * 2 ^ K / K ! := by
  rw [gWeight_eq hn hK]
  set z : ℝ := (((e + 2) * m + n : ℕ) : ℝ) / 2
  have hz : z = ((e + 2) * m + n : ℝ) / 2 := by simp only [z]; push_cast; ring
  have hx : ((((e + 2) * (m - K) + k + n : ℕ) : ℝ) / 2) = z - K - ((K * e - k : ℕ) : ℝ) / 2 := by
    rw [hz]
    have : ((e + 2) * (m - K) + k + n : ℕ) + K * 2 + (K * e - k) = (e + 2) * m + n := by
      have : (e + 2) * (m - K) + (e + 2) * K = (e + 2) * m := by
        rw [← mul_add, Nat.sub_add_cancel hK]
      have : (e + 2) * K = K * e + 2 * K := by ring
      omega
    have h' : (((e + 2) * (m - K) + k + n : ℕ) : ℝ) + K * 2 + ((K * e - k : ℕ) : ℝ) =
        (e + 2) * m + n := by exact_mod_cast this
    linarith
  have hx1 : 1 / 2 ≤ (((e + 2) * (m - K) + k + n : ℕ) : ℝ) / 2 := by
    have : (1 : ℝ) ≤ (((e + 2) * (m - K) + k + n : ℕ) : ℝ) := by exact_mod_cast (by omega)
    linarith
  have hGy : 0 < Gamma (z - K) := Gamma_pos_of_pos (by
    have : (0 : ℝ) ≤ ((K * e - k : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith)
  have hratio : Gamma ((((e + 2) * (m - K) + k + n : ℕ) : ℝ) / 2) / Gamma (z - K) ≤ Cg := by
    rw [div_le_iff₀ hGy]
    refine hCg _ _ hx1 ?_
    rw [hx]
    have : (0 : ℝ) ≤ ((K * e - k : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith
  have hprod : ∏ j ∈ range K, ((m - j : ℕ) : ℝ) / (z - 1 - j) ≤ 2 ^ K := by
    rw [← Finset.card_range K, ← prod_const (2 : ℝ), Finset.card_range]
    refine Finset.prod_le_prod₀ (fun j hj => ?_) (fun j hj => ?_)
    · have := mem_range.1 hj
      have h5 : (j : ℝ) + 1 ≤ m := by exact_mod_cast (by omega : j + 1 ≤ m)
      have h6 : (m : ℝ) ≤ z - 1 / 2 := by
        rw [hz]
        have : (1 : ℝ) ≤ n := by exact_mod_cast hn
        have : (0 : ℝ) ≤ e * m := by positivity
        nlinarith
      exact div_nonneg (Nat.cast_nonneg _) (by linarith)
    · have := mem_range.1 hj
      have h5 : (j : ℝ) + 1 ≤ m := by exact_mod_cast (by omega : j + 1 ≤ m)
      have h6 : (m : ℝ) ≤ z - 1 / 2 := by
        rw [hz]
        have : (1 : ℝ) ≤ n := by exact_mod_cast hn
        have : (0 : ℝ) ≤ e * m := by positivity
        nlinarith
      rw [div_le_iff₀ (by linarith), Nat.cast_sub (by omega)]
      linarith
  have hCg0 : 0 ≤ Cg := by
    have := hCg 1 1 (by norm_num) le_rfl
    rw [Gamma_one] at this; linarith
  have hp0 : 0 ≤ ∏ j ∈ range K, ((m - j : ℕ) : ℝ) / (z - 1 - j) :=
    prod_nonneg fun j hj => by
      have := mem_range.1 hj
      have h5 : (j : ℝ) + 1 ≤ m := by exact_mod_cast (by omega : j + 1 ≤ m)
      have h6 : (m : ℝ) ≤ z - 1 / 2 := by
        rw [hz]
        have : (1 : ℝ) ≤ n := by exact_mod_cast hn
        have : (0 : ℝ) ≤ e * m := by positivity
        nlinarith
      exact div_nonneg (Nat.cast_nonneg _) (by linarith)
  calc 1 / (K ! : ℝ) * ((∏ j ∈ range K, ((m - j : ℕ) : ℝ) / (z - 1 - j)) *
        (Gamma ((((e + 2) * (m - K) + k + n : ℕ) : ℝ) / 2) / Gamma (z - K)))
      ≤ 1 / (K ! : ℝ) * (2 ^ K * Cg) := by
        gcongr
    _ = _ := by ring

/-- `Γ(z - 1/2)/Γ(z) → 0`. -/
theorem tendsto_Gamma_half_ratio :
    Tendsto (fun z : ℝ => Gamma (z - 1 / 2) / Gamma z) atTop (𝓝 0) := by
  have h1 : Tendsto (fun z : ℝ => 1 / sqrt (z - 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_sqrt_atTop.comp (tendsto_atTop_add_const_right _ _
      tendsto_id))
  refine squeeze_zero' ?_ ?_ h1
  · filter_upwards [eventually_ge_atTop 2] with z hz
    exact div_nonneg (Gamma_pos_of_pos (by linarith)).le (Gamma_pos_of_pos (by linarith)).le
  · filter_upwards [eventually_ge_atTop 2] with z hz
    have hG1 : 0 < Gamma (z - 1) := Gamma_pos_of_pos (by linarith)
    have hG : 0 < Gamma z := Gamma_pos_of_pos (by linarith)
    have h2 := Gamma_mul_add_mul_le_rpow_Gamma_mul_rpow_Gamma (s := z - 1) (t := z) (a := 1 / 2)
      (b := 1 / 2) (by linarith) (by linarith) (by norm_num) (by norm_num) (by norm_num)
    have h3 : Gamma z = (z - 1) * Gamma (z - 1) := by
      have := Gamma_add_one (s := z - 1) (by linarith)
      rwa [sub_add_cancel] at this
    have e1 : 1 / 2 * (z - 1) + 1 / 2 * z = z - 1 / 2 := by ring
    rw [e1] at h2
    have e2 : Gamma (z - 1) ^ (1 / 2 : ℝ) * Gamma z ^ (1 / 2 : ℝ) = Gamma z / sqrt (z - 1) := by
      rw [← sqrt_eq_rpow, ← sqrt_eq_rpow, h3, sqrt_mul (by linarith), ← mul_assoc,
        mul_comm (sqrt (Gamma (z - 1))), mul_assoc, ← sqrt_mul hG1.le, sqrt_mul_self hG1.le]
      have : 0 < sqrt (z - 1) := sqrt_pos.2 (by linarith)
      field_simp
      rw [sq_sqrt (by linarith)]
    rw [e2] at h2
    rw [div_le_iff₀ hG]
    calc _ ≤ _ := h2
      _ = _ := by ring

theorem tendsto_gWeight_factor (n e j : ℕ) :
    Tendsto (fun m : ℕ => ((m - j : ℕ) : ℝ) / ((((e + 2) * m + n : ℕ) : ℝ) / 2 - 1 - j)) atTop
      (𝓝 (2 / ((e + 2 : ℕ) : ℝ))) := by
  have h0 : Tendsto (fun m : ℕ => 1 / (m : ℝ)) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  have hden : ((e + 2 : ℕ) : ℝ) / 2 + ((n : ℝ) / 2 - 1 - j) * 0 ≠ 0 := by
    rw [mul_zero, add_zero]; positivity
  have h1 := ((tendsto_const_nhds (x := (1 : ℝ))).sub (h0.const_mul (j : ℝ))).div
    ((tendsto_const_nhds (x := ((e + 2 : ℕ) : ℝ) / 2)).add (h0.const_mul ((n : ℝ) / 2 - 1 - j)))
    hden
  rw [mul_zero, sub_zero, mul_zero, add_zero, one_div_div] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop (j + 1)] with m hm
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  rw [Nat.cast_sub (by omega)]
  simp only [Pi.div_apply]
  push_cast
  field_simp
  ring

theorem tendsto_gWeight {n e K k : ℕ} (hn : 1 ≤ n) (hk : k ≤ K * e) :
    Tendsto (fun m => gWeight n (e + 2) m K k) atTop
      (𝓝 (1 / (K ! : ℝ) * ((2 / ((e + 2 : ℕ) : ℝ)) ^ K * if k = K * e then 1 else 0))) := by
  have hA : Tendsto (fun m : ℕ => ∏ j ∈ range K, ((m - j : ℕ) : ℝ) /
      ((((e + 2) * m + n : ℕ) : ℝ) / 2 - 1 - j)) atTop (𝓝 ((2 / ((e + 2 : ℕ) : ℝ)) ^ K)) := by
    rw [← Finset.card_range K, ← prod_const, Finset.card_range]
    exact tendsto_finsetProd _ fun j _ => tendsto_gWeight_factor n e j
  set z : ℕ → ℝ := fun m => (((e + 2) * m + n : ℕ) : ℝ) / 2
  have hz : Tendsto z atTop atTop := by
    refine Tendsto.atTop_div_const two_pos ?_
    refine tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono (fun m => ?_) tendsto_id)
    simp only [id]; nlinarith
  have hx : ∀ m, K ≤ m → ((((e + 2) * (m - K) + k + n : ℕ) : ℝ) / 2) =
      z m - K - ((K * e - k : ℕ) : ℝ) / 2 := by
    intro m hK
    simp only [z]
    have : ((e + 2) * (m - K) + k + n : ℕ) + K * 2 + (K * e - k) = (e + 2) * m + n := by
      have : (e + 2) * (m - K) + (e + 2) * K = (e + 2) * m := by
        rw [← mul_add, Nat.sub_add_cancel hK]
      have : (e + 2) * K = K * e + 2 * K := by ring
      omega
    have h' : (((e + 2) * (m - K) + k + n : ℕ) : ℝ) + K * 2 + ((K * e - k : ℕ) : ℝ) =
        (((e + 2) * m + n : ℕ) : ℝ) := by exact_mod_cast this
    linarith
  have hB : Tendsto (fun m : ℕ => Gamma ((((e + 2) * (m - K) + k + n : ℕ) : ℝ) / 2) /
      Gamma (z m - K)) atTop (𝓝 (if k = K * e then 1 else 0)) := by
    split_ifs with h
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop K, (hz.eventually_ge_atTop (K + 1))] with m hm hm'
      rw [hx m hm, h, Nat.sub_self, Nat.cast_zero, zero_div, sub_zero, div_self]
      exact (Gamma_pos_of_pos (by linarith)).ne'
    · have hδ : 1 ≤ K * e - k := by omega
      have hδ' : (1 : ℝ) ≤ ((K * e - k : ℕ) : ℝ) := by exact_mod_cast hδ
      have h1 := tendsto_Gamma_half_ratio.comp (tendsto_atTop_add_const_right _ (-(K : ℝ)) hz)
      refine squeeze_zero' ?_ ?_ h1
      · filter_upwards [eventually_ge_atTop K, hz.eventually_ge_atTop (K + 1)] with m hm hm'
        rw [hx m hm]
        refine div_nonneg (Gamma_pos_of_pos ?_).le (Gamma_pos_of_pos (by linarith)).le
        have : (0 : ℝ) < (((e + 2) * (m - K) + k + n : ℕ) : ℝ) / 2 := by
          have : (1 : ℝ) ≤ (((e + 2) * (m - K) + k + n : ℕ) : ℝ) := by exact_mod_cast (by omega)
          linarith
        rwa [hx m hm] at this
      · filter_upwards [eventually_ge_atTop K, hz.eventually_ge_atTop
          (K + 3 + ((K * e - k : ℕ) : ℝ) / 2)] with m hm hm'
        simp only [Function.comp]
        have hG : 0 < Gamma (z m - K) := Gamma_pos_of_pos (by
          have : (0 : ℝ) ≤ ((K * e - k : ℕ) : ℝ) / 2 := by positivity
          linarith)
        rw [← sub_eq_add_neg, div_le_div_iff_of_pos_right hG, hx m hm]
        refine Gamma_strictMonoOn_Ici.monotoneOn ?_ ?_ ?_
        · simp only [Set.mem_Ici]; linarith
        · simp only [Set.mem_Ici]; linarith
        · linarith
  have h := (hA.mul hB).const_mul (1 / (K ! : ℝ))
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop K] with m hm
  rw [gWeight_eq hn hm]

end SemialgMoments

end
