module

public import SemialgMoments.Families.ThmCMero5
public import SemialgMoments.Families.CoreMProof
public import SemialgMoments.New.MassHypCor

/-!
# Theorem C (principal parts of the Mellin transform), in full

`thmC_mero`: let `ν = C · (f₀)_* μ` be supported in `[0, B₀]` with no atom at `0`, and let its
moments have a presentation of dimension at most `n`. Then the Mellin transform
`w ↦ C ∫ f₀^w dμ` (`Re w ≥ 0`) continues to a function `F` meromorphic on `ℂ`
(`MeromorphicOn F univ`). For some `e > 0` it is analytic off `{-m/e : m ≥ 1}`, so its poles are
negative rationals with bounded denominators. At every `w₀`,
`F(w) = Σ_h A_h (w - w₀)^{-h} + G(w)` near `w₀` with `G` analytic at `w₀`, and the coefficient
`A_h` of `(w - w₀)^{-h}` lies in `𝒮_{n-h}` and vanishes for `h > n`.

The proof is the manuscript's. Near `0` the measure has a density `P ∈ ℐ_{n-1}`, continuous on
`(0, ε)` (`densHypC_all`). `P` has a convergent expansion (Lemma growth (1), `expHypC_of_coreG`)
whose coefficients satisfy Proposition `moving` (`prop_moving`). The truncated Mellin transform
continues by `mellin_mero`, and the rest is entire (`differentiable_tail`).
-/

open MeasureTheory Set Filter Topology Asymptotics Complex
open SemialgMoments.ArithVar

@[expose] public section
noncomputable section

namespace SemialgMoments.ThmCMero

/-- The coefficients of a principal part at `-k/e`, indexed by the order `h` of the pole. -/
def coeffA (J : ℕ) (c : ℤ → ℕ → ℂ) (k : ℤ) : ℕ → ℂ
  | 0 => 0
  | j + 1 => if j ≤ J then c k j * ((-1) ^ j * (j.factorial : ℂ)) else 0

/-- **Theorem C.** -/
theorem thmC_mero {n : ℕ} (P : SemialgPair) (hN : ∀ i, P.N i ≤ n) {α : Type}
    [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ] {f₀ : α → ℝ} (hf₀ : Measurable f₀)
    (hpos : ∀ᵐ x ∂μ, 0 < f₀ x) {B₀ : ℝ} (hb : ∀ x, |f₀ x| ≤ B₀) (C : ℂ)
    (hmom : ∀ m, P.moment m = C * ∫ x, (f₀ x : ℂ) ^ m ∂μ) :
    ∃ (e : ℕ) (F : ℂ → ℂ), 0 < e ∧
      (∀ w : ℂ, 0 ≤ w.re → F w = C * ∫ x, (f₀ x : ℂ) ^ w ∂μ) ∧
      (∀ w : ℂ, (∀ m : ℕ, 0 < m → w ≠ -((m : ℂ) / (e : ℂ))) → AnalyticAt ℂ F w) ∧
      MeromorphicOn F univ ∧
      ∀ w₀ : ℂ, ∃ (Jo : ℕ) (A : ℕ → ℂ) (G : ℂ → ℂ), AnalyticAt ℂ G w₀ ∧
        (∀ h, A h ∈ saSpan (n - h)) ∧ (∀ h, n < h → A h = 0) ∧
        ∀ᶠ w in 𝓝 w₀, F w = (∑ j ∈ Finset.range Jo, A (j + 1) / (w - w₀) ^ (j + 1)) + G w := by
  obtain ⟨ε, hε, Pd, hPc, h0, hq, hPdi, hrel⟩ :=
    densHypC_all n P hN μ f₀ C hf₀ hpos ⟨B₀, hb⟩ hmom
  -- the expansion of the density and its coefficients
  have hexp : ∃ (e : ℕ) (k₀ : ℤ) (J : ℕ) (c : ℤ → ℕ → ℂ), PLExp' Pd e k₀ J c ∧
      ∀ k, k₀ ≤ k → ∀ j ≤ J, c k j ∈ saSpan (n - (j + 1)) ∧ (n < j + 1 → c k j = 0) := by
    rcases n with _ | q
    · refine ⟨1, 0, 0, fun _ _ => 0, ⟨one_pos, fun K => ?_⟩,
        fun k _ j _ => ⟨zero_mem _, fun _ => rfl⟩⟩
      refine (isBigO_zero _ _).congr' ?_ EventuallyEq.rfl
      filter_upwards [Ioo_mem_nhdsGT hε] with r hr
      simp [plPartial, h0 rfl r hr]
    · obtain ⟨K, hK⟩ := hq q rfl
      obtain ⟨e, k₀, J, g, hg⟩ :=
        expHypC_of_coreG (coreG_of_coreM (coreM_holds (q + 1))) K Pd hK ⟨ε, hε, hPc⟩
      refine ⟨e, k₀, J, convCoeff g k₀, hg.plExp', fun k hk j hj => ?_⟩
      have := prop_moving hK (massHyp q K Pd hK) hg.plExp' k hk j hj
      rw [show q + 1 - (j + 1) = q - j by omega]
      exact ⟨this.1, fun h => this.2 (by omega)⟩
  obtain ⟨e, k₀, J, c, hP, hc⟩ := hexp
  set ε₁ := min ε 1 with hε₁def
  have hε₁ : 0 < ε₁ := lt_min hε one_pos
  have hε₁1 : ε₁ ≤ 1 := min_le_right _ _
  have hε₁ε : ε₁ ≤ ε := min_le_left _ _
  have hPi : IntegrableOn Pd (Ioc 0 ε₁) :=
    (integrableOn_Ioc_iff_integrableOn_Ioo).2 (hPdi.mono_set (Ioo_subset_Ioo_right hε₁ε))
  obtain ⟨Fm, hFm1, hFm2, hFm3⟩ := mellin_mero hε₁ hε₁1 hPi hP
  have he : (e : ℂ) ≠ 0 := by exact_mod_cast hP.pos.ne'
  have hT := differentiable_tail (μ := μ) hf₀ hε₁ hb
  set F : ℂ → ℂ := fun w => Fm (w + 1) + C * tailF μ f₀ ε₁ w with hFdef
  have hanF : ∀ w, (∀ k : ℤ, k₀ ≤ k → -(e : ℤ) < k → (w + 1) + (k : ℂ) / (e : ℂ) ≠ 0) →
      AnalyticAt ℂ F w := fun w hw => by
    have h1 : AnalyticAt ℂ (fun w => Fm (w + 1)) w :=
      (hFm2 (w + 1) hw).comp (f := fun z => z + 1) (analyticAt_id.add analyticAt_const)
    exact h1.add (analyticAt_const.mul (hT.analyticAt w))
  -- agreement with the Mellin transform
  have hagree : ∀ w : ℂ, 0 ≤ w.re → F w = C * ∫ x, (f₀ x : ℂ) ^ w ∂μ := by
    intro w hw
    have hs : 1 ≤ (w + 1).re := by simp; linarith
    set ψ : ℝ → ℂ := (Ioo 0 ε₁).indicator (fun r => (r : ℂ) ^ w) with hψdef
    have hψm : Measurable ψ := (measurable_cpow_const w).indicator measurableSet_Ioo
    have hψb : ∀ x, ‖ψ x‖ ≤ 1 := by
      intro x
      by_cases hx : x ∈ Ioo 0 ε₁
      · simp only [ψ, indicator_of_mem hx]
        rw [norm_cpow_eq_rpow_re_of_pos hx.1]
        exact Real.rpow_le_one hx.1.le (hx.2.le.trans hε₁1) hw
      · simp [ψ, indicator_of_notMem hx]
    have hd := dens_complex hf₀ hPdi hrel hψm hψb
    have hL : (fun x => (Ioo 0 ε).indicator ψ (f₀ x)) = fun x => ψ (f₀ x) := by
      funext x
      by_cases hx : f₀ x ∈ Ioo 0 ε₁
      · rw [indicator_of_mem (Ioo_subset_Ioo_right hε₁ε hx)]
      · by_cases hx' : f₀ x ∈ Ioo 0 ε
        · rw [indicator_of_mem hx']
        · rw [indicator_of_notMem hx', hψdef, indicator_of_notMem hx]
    have hR : ∫ r in Ioo 0 ε, ψ r * Pd r = ∫ r in Ioo 0 ε₁, (r : ℂ) ^ w * Pd r := by
      rw [show (fun r => ψ r * Pd r) = (Ioo 0 ε₁).indicator (fun r => (r : ℂ) ^ w * Pd r) by
        funext r; by_cases hr : r ∈ Ioo 0 ε₁ <;> simp [ψ, hr]]
      rw [setIntegral_indicator measurableSet_Ioo,
        inter_eq_right.2 (Ioo_subset_Ioo_right hε₁ε)]
    have hM : mellin ((Ioc 0 ε₁).indicator Pd) (w + 1) = ∫ r in Ioo 0 ε₁, (r : ℂ) ^ w * Pd r := by
      unfold mellin
      rw [show (fun t : ℝ => (t : ℂ) ^ (w + 1 - 1) • (Ioc 0 ε₁).indicator Pd t) =
          (Ioc 0 ε₁).indicator (fun t => (t : ℂ) ^ w * Pd t) by
        funext t; by_cases ht : t ∈ Ioc 0 ε₁ <;> simp [ht]]
      rw [setIntegral_indicator measurableSet_Ioc, inter_eq_right.2 Ioc_subset_Ioi_self,
        integral_Ioc_eq_integral_Ioo]
    have hint1 : Integrable (fun x => ψ (f₀ x)) μ :=
      Integrable.of_bound (hψm.comp hf₀).aestronglyMeasurable 1
        (Eventually.of_forall fun x => hψb (f₀ x))
    have hsplit : ∫ x, (f₀ x : ℂ) ^ w ∂μ = ∫ x, ψ (f₀ x) ∂μ + tailF μ f₀ ε₁ w := by
      unfold tailF
      rw [← integral_add hint1 (integrable_tail hf₀ hε₁ hb w)]
      refine integral_congr_ae (hpos.mono fun x hx => ?_)
      beta_reduce
      by_cases h1 : f₀ x < ε₁
      · rw [hψdef, indicator_of_mem (show f₀ x ∈ Ioo 0 ε₁ from ⟨hx, h1⟩),
          indicator_of_notMem (show f₀ x ∉ Ici ε₁ from fun h => absurd h (not_le.2 h1)),
          add_zero]
      · rw [hψdef, indicator_of_notMem (show f₀ x ∉ Ioo 0 ε₁ from fun h => h1 h.2),
          indicator_of_mem (show f₀ x ∈ Ici ε₁ from not_lt.1 h1), zero_add]
    simp only [hFdef]
    rw [hFm1 (w + 1) hs, hM, ← hR, ← hd, hL, hsplit]
    ring
  -- principal parts
  have hlaur : ∀ w₀ : ℂ, ∃ (Jo : ℕ) (A : ℕ → ℂ) (G : ℂ → ℂ), AnalyticAt ℂ G w₀ ∧
      (∀ h, A h ∈ saSpan (n - h)) ∧ (∀ h, n < h → A h = 0) ∧
      ∀ᶠ w in 𝓝 w₀, F w = (∑ j ∈ Finset.range Jo, A (j + 1) / (w - w₀) ^ (j + 1)) + G w := by
    intro w₀
    by_cases hex : ∃ k : ℤ, k₀ ≤ k ∧ w₀ + 1 = -((k : ℂ) / (e : ℂ))
    · obtain ⟨k, hk, hw₀⟩ := hex
      obtain ⟨G, hG, hev⟩ := hFm3 k hk
      rw [← hw₀] at hG hev
      refine ⟨J + 1, coeffA J c k, fun w => G (w + 1) + C * tailF μ f₀ ε₁ w, ?_, ?_, ?_, ?_⟩
      · exact (hG.comp (f := fun z => z + 1) (analyticAt_id.add analyticAt_const)).add
          (analyticAt_const.mul (hT.analyticAt w₀))
      · intro h
        rcases h with _ | j
        · exact zero_mem _
        · simp only [coeffA]
          split_ifs with hj
          · rw [mul_comm]
            exact qbar_mul_mem_saSpan (mul_mem (pow_mem (neg_mem (one_mem _)) _)
              (natCast_mem _ _)) (hc k hk j hj).1
          · exact zero_mem _
      · intro h hh
        rcases h with _ | j
        · rfl
        · simp only [coeffA]
          split_ifs with hj
          · rw [(hc k hk j hj).2 hh, zero_mul]
          · rfl
      · have hcont : Tendsto (fun w : ℂ => w + 1) (𝓝 w₀) (𝓝 (w₀ + 1)) :=
          (continuous_id.add continuous_const).tendsto w₀
        filter_upwards [hcont.eventually hev] with w hw
        simp only [hFdef]
        rw [hw]
        unfold polarAt
        have hsum : ∑ j ∈ Finset.range (J + 1), c k j * ((-1) ^ j * (j.factorial : ℂ)) /
            (w + 1 + (k : ℂ) / (e : ℂ)) ^ (j + 1) =
            ∑ j ∈ Finset.range (J + 1), coeffA J c k (j + 1) / (w - w₀) ^ (j + 1) := by
          refine Finset.sum_congr rfl fun j hj => ?_
          have hj' : j ≤ J := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
          simp only [coeffA, ite_eq_left hj']
          rw [show w + 1 + (k : ℂ) / (e : ℂ) = w - w₀ by linear_combination hw₀]
        rw [hsum]
        ring
    · refine ⟨0, fun _ => 0, F, hanF w₀ fun k hk _ h => hex ⟨k, hk, by linear_combination h⟩,
        fun _ => zero_mem _, fun _ _ => rfl, Eventually.of_forall fun w => by simp⟩
  refine ⟨e, F, hP.pos, hagree, fun w hw => hanF w fun k hk hke h => ?_, fun w₀ _ => ?_, hlaur⟩
  · have hm : (((k + e).toNat : ℕ) : ℂ) = (k : ℂ) + (e : ℂ) := by
      have : (((k + e).toNat : ℕ) : ℤ) = k + e := Int.toNat_of_nonneg (by omega)
      exact_mod_cast this
    refine hw (k + e).toNat (by omega) ?_
    rw [hm, eq_neg_iff_add_eq_zero, add_div, div_self he]
    linear_combination h
  · obtain ⟨Jo, A, G, hG, -, -, hev⟩ := hlaur w₀
    have hpol : MeromorphicAt (fun w => (∑ j ∈ Finset.range Jo, A (j + 1) / (w - w₀) ^ (j + 1)) +
        G w) w₀ := by
      refine MeromorphicAt.add ?_ hG.meromorphicAt
      refine MeromorphicAt.fun_sum fun j _ => ?_
      exact (MeromorphicAt.const _ _).div
        ((analyticAt_id.sub analyticAt_const).pow _).meromorphicAt
    exact hpol.congr ((eventually_nhdsWithin_of_eventually_nhds hev).mono fun w h => h.symm)

end SemialgMoments.ThmCMero
