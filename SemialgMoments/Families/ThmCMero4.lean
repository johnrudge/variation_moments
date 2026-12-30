module

public import SemialgMoments.Families.ThmCMero3

/-!
# Theorem C, step 4: integrability removes the poles in `Re s ≥ 1`

If `P` is integrable on `(0, ε]`, `ε ≤ 1`, then `|mellin (1_{(0,ε]} P) s| ≤ ∫|P|` on `Re s ≥ 1`.
A pole of the continuation at `-k₀/e ≥ 1` would contradict this, so `c_{k₀,j} = 0`
(`vanish_low`). Raising `k₀` step by step (`shift_all`) gives `mellin_mero`: the continuation agrees
with the Mellin transform on `Re s ≥ 1`, and its poles are at `-k/e` with `k > -e`.
-/

open MeasureTheory Set Filter Topology Asymptotics Complex
open SemialgMoments.ArithVar

@[expose] public section
noncomputable section

namespace SemialgMoments.ThmCMero

variable {P : ℝ → ℂ} {ε : ℝ} {e : ℕ} {k₀ : ℤ} {J : ℕ} {c : ℤ → ℕ → ℂ}

theorem norm_mellin_le (hε1 : ε ≤ 1) (hPi : IntegrableOn P (Ioc 0 ε)) {s : ℂ} (hs : 1 ≤ s.re) :
    ‖mellin (indicator (Ioc 0 ε) P) s‖ ≤ ∫ t in Ioi 0, ‖indicator (Ioc 0 ε) P t‖ := by
  have hint : Integrable (indicator (Ioc 0 ε) P) := (integrable_indicator_iff measurableSet_Ioc).2 hPi
  refine norm_integral_le_of_norm_le hint.norm.integrableOn ?_
  refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t (ht : 0 < t) => ?_)
  rw [norm_smul]
  by_cases hm : t ∈ Ioc 0 ε
  · refine mul_le_of_le_one_left (norm_nonneg _) ?_
    rw [norm_cpow_eq_rpow_re_of_pos ht, sub_re, one_re]
    exact Real.rpow_le_one ht.le (hm.2.trans hε1) (by linarith)
  · simp [indicator_of_notMem hm]

/-- **No pole at `-k₀/e ≥ 1`.** -/
theorem vanish_low (hε : 0 < ε) (hε1 : ε ≤ 1) (hPi : IntegrableOn P (Ioc 0 ε))
    (hP : PLExp' P e k₀ J c) (hk : k₀ ≤ -(e : ℤ)) : ∀ j ≤ J, c k₀ j = 0 := by
  obtain ⟨G, hG, hev⟩ := laurent_Fglob hε hε1 hPi hP (le_refl k₀)
  set s₁ : ℂ := -((k₀ : ℂ) / (e : ℂ)) with hs₁
  have he' : (0 : ℝ) < e := by exact_mod_cast hP.pos
  have hs₁re : s₁.re = -((k₀ : ℝ) / (e : ℝ)) := by rw [hs₁, neg_re, re_kdiv]
  have hs₁1 : 1 ≤ s₁.re := by
    rw [hs₁re, le_neg, div_le_iff₀ he']
    have : (k₀ : ℝ) ≤ -(e : ℝ) := by exact_mod_cast hk
    linarith
  set φ : ℝ → ℂ := fun w => s₁ + (w : ℂ) with hφ
  have hφt : Tendsto φ (𝓝[>] (0 : ℝ)) (𝓝 s₁) := by
    have : Tendsto φ (𝓝 (0 : ℝ)) (𝓝 (φ 0)) := (by fun_prop : Continuous φ).tendsto 0
    simpa [hφ] using this.mono_left nhdsWithin_le_nhds
  have hre : ∀ w : ℝ, (φ w).re = s₁.re + w := fun w => by simp [hφ]
  have hpol : ∀ w : ℝ, polarAt e J c k₀ (φ w) = polarPart (c k₀) J w := fun w => by
    unfold polarAt polarPart
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 2
    simp only [hφ, hs₁]
    ring
  have hB : (fun w : ℝ => mellin (indicator (Ioc 0 ε) P) (φ w)) =O[𝓝[>] (0 : ℝ)]
      fun _ : ℝ => (1 : ℝ) := by
    refine IsBigO.of_bound (∫ t in Ioi 0, ‖indicator (Ioc 0 ε) P t‖) ?_
    filter_upwards [self_mem_nhdsWithin] with w (hw : 0 < w)
    rw [norm_one, mul_one]
    exact norm_mellin_le hε1 hPi (by rw [hre]; linarith)
  have hGb : (fun w : ℝ => G (φ w)) =O[𝓝[>] (0 : ℝ)] fun _ : ℝ => (1 : ℝ) :=
    ((hG.continuousAt.tendsto).comp hφt).isBigO_one ℝ
  have hpp : (fun w : ℝ => polarPart (c k₀) J w) =O[𝓝[>] (0 : ℝ)] fun _ : ℝ => (1 : ℝ) := by
    refine (hB.sub hGb).congr' ?_ EventuallyEq.rfl
    filter_upwards [hφt.eventually hev, self_mem_nhdsWithin] with w hw (hw0 : 0 < w)
    have hm : Fglob P ε e k₀ J c (φ w) = mellin (indicator (Ioc 0 ε) P) (φ w) := by
      refine Fglob_eq_mellin hε hε1 hPi hP fun k hk' => ?_
      rw [hre, hs₁re]
      have : (k₀ : ℝ) ≤ k := by exact_mod_cast hk'
      have h2 : -((k₀ : ℝ) / (e : ℝ)) + (k : ℝ) / (e : ℝ) = ((k : ℝ) - k₀) / e := by
        field_simp; ring
      have h3 : 0 ≤ ((k : ℝ) - k₀) / e := div_nonneg (by linarith) he'.le
      linarith
    rw [← hm, hw, ← hpol]
    ring
  exact polarPart_eq_zero hpp

theorem plPartial_shift (h0 : ∀ j ≤ J, c k₀ j = 0) (K : ℤ) (r : ℝ) :
    plPartial e k₀ K J c r = plPartial e (k₀ + 1) K J c r := by
  unfold plPartial
  by_cases hK : k₀ < K
  · rw [← Finset.Ico_union_Ico_eq_Ico (show k₀ ≤ k₀ + 1 by omega) (show k₀ + 1 ≤ K by omega),
      Finset.sum_union (Finset.Ico_disjoint_Ico_consecutive _ _ _)]
    have : ∑ k ∈ Finset.Ico k₀ (k₀ + 1), ∑ j ∈ Finset.range (J + 1),
        c k j * ((r ^ ((k : ℝ) / (e : ℝ)) : ℝ) : ℂ) * ((Real.log r : ℝ) : ℂ) ^ j = 0 := by
      refine Finset.sum_eq_zero fun k hk => Finset.sum_eq_zero fun j hj => ?_
      obtain rfl : k = k₀ := by have := Finset.mem_Ico.1 hk; omega
      rw [h0 j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)), zero_mul, zero_mul]
    rw [this, zero_add]
  · rw [Finset.Ico_eq_empty_of_le (not_lt.1 hK),
      Finset.Ico_eq_empty_of_le (show K ≤ k₀ + 1 by omega)]

theorem plExp'_shift (hP : PLExp' P e k₀ J c) (h0 : ∀ j ≤ J, c k₀ j = 0) :
    PLExp' P e (k₀ + 1) J c :=
  ⟨hP.pos, fun K => (hP.asymp K).congr' (Eventually.of_forall fun r => by
    simp only [plPartial_shift h0 K r]) EventuallyEq.rfl⟩

theorem shift_all (hε : 0 < ε) (hε1 : ε ≤ 1) (hPi : IntegrableOn P (Ioc 0 ε)) :
    ∀ (n : ℕ) (k₀ : ℤ), (-(e : ℤ) + 1 - k₀).toNat = n → PLExp' P e k₀ J c →
      ∃ k₁ : ℤ, k₀ ≤ k₁ ∧ -(e : ℤ) < k₁ ∧ PLExp' P e k₁ J c ∧
        ∀ k : ℤ, k₀ ≤ k → k < k₁ → ∀ j ≤ J, c k j = 0
  | 0, k₀, hn, hP => ⟨k₀, le_rfl, by omega, hP, fun k h1 h2 => absurd h1 (not_le.2 h2)⟩
  | n + 1, k₀, hn, hP => by
    have hk : k₀ ≤ -(e : ℤ) := by omega
    have h0 := vanish_low hε hε1 hPi hP hk
    obtain ⟨k₁, hk₁, hk₁e, hP₁, hz⟩ :=
      shift_all hε hε1 hPi n (k₀ + 1) (by omega) (plExp'_shift hP h0)
    refine ⟨k₁, by omega, hk₁e, hP₁, fun k hk1 hk2 j hj => ?_⟩
    rcases eq_or_lt_of_le hk1 with rfl | hlt
    · exact h0 j hj
    · exact hz k (by omega) hk2 j hj

/-- **Meromorphic continuation of a truncated Mellin transform.** Let `P` be integrable on
`(0, ε]`, `0 < ε ≤ 1`, with an asymptotic expansion `PLExp' P e k₀ J c`. Then `mellin (1_{(0,ε]} P)`
continues from `Re s ≥ 1` to a function `F` on `ℂ` which is analytic except at points `-k/e` with
`k ≥ k₀` and `k > -e`, and whose principal part at `-k/e` is
`Σ_{j ≤ J} c_{k,j} (-1)^j j!/(s + k/e)^{j+1}`. -/
theorem mellin_mero (hε : 0 < ε) (hε1 : ε ≤ 1) (hPi : IntegrableOn P (Ioc 0 ε))
    (hP : PLExp' P e k₀ J c) :
    ∃ F : ℂ → ℂ, (∀ s : ℂ, 1 ≤ s.re → F s = mellin (indicator (Ioc 0 ε) P) s) ∧
      (∀ s : ℂ, (∀ k : ℤ, k₀ ≤ k → -(e : ℤ) < k → s + (k : ℂ) / (e : ℂ) ≠ 0) →
        AnalyticAt ℂ F s) ∧
      ∀ k : ℤ, k₀ ≤ k → ∃ G : ℂ → ℂ, AnalyticAt ℂ G (-((k : ℂ) / (e : ℂ))) ∧
        ∀ᶠ s in 𝓝 (-((k : ℂ) / (e : ℂ))), F s = polarAt e J c k s + G s := by
  obtain ⟨k₁, hk₁, hk₁e, hP₁, hz⟩ := shift_all hε hε1 hPi _ k₀ rfl hP
  have he' : (0 : ℝ) < e := by exact_mod_cast hP.pos
  have he : (e : ℂ) ≠ 0 := by exact_mod_cast hP.pos.ne'
  refine ⟨Fglob P ε e k₁ J c, fun s hs => ?_, fun s hs => ?_, fun k hk => ?_⟩
  · refine Fglob_eq_mellin hε hε1 hPi hP₁ fun k hk' => ?_
    have : (-(e : ℤ) : ℝ) < k := by exact_mod_cast hk₁e.trans_le hk'
    have h2 : -1 < (k : ℝ) / (e : ℝ) := by
      rw [lt_div_iff₀ he']; push_cast at this; linarith
    linarith
  · exact analyticAt_Fglob hε hε1 hPi hP₁ fun k hk' => hs k (hk₁.trans hk') (hk₁e.trans_le hk')
  · rcases le_or_gt k₁ k with h | h
    · exact laurent_Fglob hε hε1 hPi hP₁ h
    · refine ⟨Fglob P ε e k₁ J c, analyticAt_Fglob hε hε1 hPi hP₁ fun k' hk' => ?_,
        Eventually.of_forall fun s => ?_⟩
      · rw [neg_add_eq_sub, ← sub_div]
        refine div_ne_zero ?_ he
        rw [sub_ne_zero]
        exact_mod_cast (show k' ≠ k by omega)
      · have : polarAt e J c k s = 0 := Finset.sum_eq_zero fun j hj => by
          rw [hz k hk h j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)), zero_mul, zero_div]
        rw [this, zero_add]

end SemialgMoments.ThmCMero
