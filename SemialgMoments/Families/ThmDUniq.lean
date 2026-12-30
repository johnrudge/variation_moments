module

public import SemialgMoments.New.ArithVarOps
public import SemialgMoments.New.ArithVarConv

/-!
# Uniqueness of expansions for analytic germs

`coeffIn_taylor`: if `Δ` has an expansion (eqB) with the coefficients of `(log t)^j` in `W j`,
and `Δ` agrees near `0+` with a function `f` holomorphic at `0`, then every Taylor coefficient
of `f` lies in `W 0` (Lemma growth(2), uniqueness of expansions, in the form used in the proof of
Theorem D).
-/

@[expose] public section
noncomputable section

namespace SemialgMoments.ArithVar

open Complex Filter Topology Set Problem26

/-- The Taylor coefficients of `ζ ↦ ζ^p f(ζ^e)`. -/
theorem opsT_pow_comp {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) {e : ℕ} (he : 0 < e) (p m : ℕ) :
    opsT (e * m + p) (fun ζ => ζ ^ p * f (ζ ^ e)) = opsT m f := by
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
  simp only [hb]
  rw [ite_eq_left ⟨by omega, by simp⟩, Nat.add_sub_cancel, Nat.mul_div_cancel_left _ he]

/-- **Uniqueness of expansions for analytic germs.** -/
theorem coeffIn_taylor {W : ℕ → Submodule KZ.Qbar ℂ} {Δ : ℝ → ℂ} (h : CoeffIn W Δ)
    {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (heq : ∀ᶠ r in 𝓝[>] (0 : ℝ), Δ r = f r) (m : ℕ) :
    opsT m f ∈ W 0 := by
  obtain ⟨e, k₀, J, hd⟩ := coeffIn_iff.1 h
  obtain ⟨g, hg, hc⟩ := hd.norm (d := 1) one_pos (K := min k₀ 0) (by simp) le_rfl
  rw [mul_one] at hg
  have he := hg.pos
  set p : ℕ := (-(min k₀ 0)).toNat with hp
  have hpK : (min k₀ 0 : ℤ) = -(p : ℤ) := by
    rw [hp, Int.toNat_of_nonneg (by omega)]; ring
  -- the expansion of `f`
  set h0 : ℂ → ℂ := fun ζ => ζ ^ p * f (ζ ^ e) with hh0
  have hpow0 : ((0 : ℂ) ^ e) = 0 := zero_pow he.ne'
  have han0 : AnalyticAt ℂ h0 0 :=
    (analyticAt_id.pow p).mul (hf.comp_of_eq (by fun_prop) hpow0)
  have hF : ConvExp Δ e (min k₀ 0) J (fun j ζ => if j = 0 then h0 ζ else 0) := by
    refine ⟨he, fun j => ?_, ?_⟩
    · split_ifs
      · exact han0
      · exact analyticAt_const
    · filter_upwards [heq, self_mem_nhdsWithin] with r hr hr0
      have hr0 : (0 : ℝ) < r := hr0
      rw [hr, Finset.sum_eq_single 0]
      · simp only [pow_zero, one_mul, ite_true, hh0]
        have heR : (e : ℝ) ≠ 0 := by exact_mod_cast he.ne'
        have h1 : ((r ^ ((1 : ℝ) / (e : ℝ)) : ℝ) : ℂ) ^ e = (r : ℂ) := by
          rw [← ofReal_pow, ← Real.rpow_natCast, ← Real.rpow_mul hr0.le, one_div,
            inv_mul_cancel₀ heR, Real.rpow_one]
        have h2 : ((r ^ (((min k₀ 0 : ℤ) : ℝ) / (e : ℝ)) : ℝ) : ℂ) *
            ((r ^ ((1 : ℝ) / (e : ℝ)) : ℝ) : ℂ) ^ p = 1 := by
          rw [← ofReal_pow, ← ofReal_mul, ← Real.rpow_natCast, ← Real.rpow_mul hr0.le,
            ← Real.rpow_add hr0, hpK]
          push_cast
          rw [show -(p : ℝ) / e + 1 / e * p = 0 by ring, Real.rpow_zero, ofReal_one]
        rw [h1, ← mul_assoc, h2, one_mul]
      · intro j _ hj
        simp [hj]
      · intro h0J
        exact absurd (Finset.mem_range.2 (Nat.succ_pos J)) h0J
  have hu := PLExp'.unique hg.plExp' hF.plExp' ((e * m : ℕ) : ℤ) 0
  have hle : min k₀ 0 ≤ ((e * m : ℕ) : ℤ) := le_trans (min_le_right _ _) (by positivity)
  rw [ite_eq_left ⟨hle, Nat.zero_le _⟩, ite_eq_left ⟨hle, Nat.zero_le _⟩] at hu
  have hidx : (((e * m : ℕ) : ℤ) - min k₀ 0).toNat = e * m + p := by
    rw [hpK]; omega
  have hcg : convCoeff g (min k₀ 0) ((e * m : ℕ) : ℤ) 0 ∈ W 0 := by
    have := (hc 0 (Nat.zero_le _)).2 (e * m + p)
    rw [convCoeff, ite_eq_left hle, hidx]
    exact this
  have hch : convCoeff (fun j ζ => if j = 0 then h0 ζ else 0) (min k₀ 0) ((e * m : ℕ) : ℤ) 0 =
      opsT m f := by
    rw [← opsT_pow_comp hf he p m, convCoeff, ite_eq_left hle, hidx]
    simp only [↓reduceIte]
    rfl
  rw [← hch, ← hu]
  exact hcg

end SemialgMoments.ArithVar
