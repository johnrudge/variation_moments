module

public import SemialgMoments.New.OneVarGrowthBranch

/-!
# Moderate growth of arc integrals, V: comparison functions in the variable `t = 1/s`

The comparison functions of `ArcData.comp` are transported to the variable `t`:

* `GrowthSetup.exists_comp_uniform`: at a point `s₀`, one radius serves all directions
  (compactness of the circle of directions);
* `GrowthSetup.finData_ne`, `GrowthSetup.finData_zero`: `FinData` at a finite point of the
  `t`-plane: for every direction `v` a comparison function `Hs` with `t⁻¹ Hs(t⁻¹)` holomorphic and
  `O(1/|t - st|)` on the sector of opening `240°` around `v`;
* `GrowthSetup.infData`: the same at infinity, with `t⁻¹ Hs(t⁻¹)` bounded.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology Metric intervalIntegral unitInterval Polynomial

namespace SemialgMoments.OneVar

open Monodromy BranchClaim

/-- A positive lower bound of a positive function on a finite set. -/
theorem exists_pos_le_of_finite {α : Type*} {t : Set α} (ht : t.Finite) {f : α → ℝ}
    (hf : ∀ x ∈ t, 0 < f x) : ∃ ε > 0, ∀ x ∈ t, ε ≤ f x := by
  rcases t.eq_empty_or_nonempty with h | h
  · exact ⟨1, one_pos, fun x hx => by simp [h] at hx⟩
  · obtain ⟨x, hx, hmin⟩ := ht.toFinset.exists_min_image f (by simpa using h)
    exact ⟨f x, hf x (by simpa using hx), fun y hy => hmin y (by simpa using hy)⟩

/-- Comparison data at the finite point `st` of the `t`-plane, on the punctured disc of radius
`ε`. -/
def FinData (φ ρ : ℂ → ℂ) (a b : ℝ) (p : ℂ[X][X]) (st : ℂ) (ε : ℝ) : Prop :=
  ∀ v : ℂ, ‖v‖ = 1 → ∃ (Hs : ℂ → ℂ) (C : ℝ) (N : Set ℂ), volume N = 0 ∧
    (∀ s, s ∉ N → ∃ g, AlgZ p twoPiI s g ∧ Hs =ᶠ[𝓝 s] fun z => cau φ ρ a b z + g z) ∧
    ∀ t : ℂ, 0 < ‖t - st‖ → ‖t - st‖ < ε →
      -(‖t - st‖ / 2) < ((t - st) * (starRingEnd ℂ) v).re →
      AnalyticAt ℂ Hs t⁻¹ ∧ ‖t⁻¹ * Hs t⁻¹‖ ≤ C / ‖t - st‖

/-- Comparison data at infinity, outside the disc of radius `R`. -/
def InfData (φ ρ : ℂ → ℂ) (a b : ℝ) (p : ℂ[X][X]) (R : ℝ) : Prop :=
  ∀ v : ℂ, ‖v‖ = 1 → ∃ (Hs : ℂ → ℂ) (C : ℝ) (N : Set ℂ), volume N = 0 ∧
    (∀ s, s ∉ N → ∃ g, AlgZ p twoPiI s g ∧ Hs =ᶠ[𝓝 s] fun z => cau φ ρ a b z + g z) ∧
    ∀ t : ℂ, R < ‖t‖ → -(‖t‖ / 2) < (t * (starRingEnd ℂ) v).re →
      AnalyticAt ℂ Hs t⁻¹ ∧ ‖t⁻¹ * Hs t⁻¹‖ ≤ C

namespace GrowthSetup

variable {φ ρ : ℂ → ℂ} {a b : ℝ} {p : ℂ[X][X]} {S : Set ℂ} (G : GrowthSetup φ ρ a b p S)
include G

/-- One radius for all directions. -/
theorem exists_comp_uniform (s₀ : ℂ) :
    ∃ ε > 0, ∀ e : ℂ, ‖e‖ = 1 → ∃ (Hf : ℂ → ℂ) (C : ℝ) (N : Set ℂ), volume N = 0 ∧
      (∀ s, 0 < ‖s - s₀‖ → ‖s - s₀‖ < ε →
        ((s - s₀) * (starRingEnd ℂ) e).re ≤ 5 / 8 * ‖s - s₀‖ →
        AnalyticAt ℂ Hf s ∧ ‖Hf s‖ ≤ C / ‖s - s₀‖) ∧
      ∀ s, s ∉ N → ∃ g, AlgZ p twoPiI s g ∧ Hf =ᶠ[𝓝 s] fun z => cau φ ρ a b z + g z := by
  have hC : ∀ e : ℂ, ‖e‖ = 1 → ∃ (ε : ℝ) (Hf : ℂ → ℂ) (C : ℝ) (N : Set ℂ), 0 < ε ∧
      volume N = 0 ∧
      (∀ s, 0 < ‖s - s₀‖ → ‖s - s₀‖ < ε →
        ((s - s₀) * (starRingEnd ℂ) e).re ≤ 3 / 4 * ‖s - s₀‖ →
        AnalyticAt ℂ Hf s ∧ ‖Hf s‖ ≤ C / ‖s - s₀‖) ∧
      ∀ s, s ∉ N → ∃ g, AlgZ p twoPiI s g ∧ Hf =ᶠ[𝓝 s] fun z => cau φ ρ a b z + g z :=
    fun e he => G.data.comp G.reg G.crit s₀ he (by norm_num) (by norm_num)
  choose! ε' Hf' C' N' hε' hN' hb' hr' using hC
  obtain ⟨T, hTs, hTfin, hTcov⟩ := finite_cover_balls_of_compact
    (isCompact_sphere (0 : ℂ) 1) (show (0 : ℝ) < 1 / 8 by norm_num)
  have hTn : ∀ e ∈ T, ‖e‖ = 1 := fun e he => by simpa using hTs he
  obtain ⟨ε, hε, hεle⟩ := exists_pos_le_of_finite hTfin (f := ε') fun e he => hε' e (hTn e he)
  refine ⟨ε, hε, fun e he => ?_⟩
  obtain ⟨e', he'T, hee'⟩ : ∃ e' ∈ T, e ∈ ball e' (1 / 8) := by
    have := hTcov (show e ∈ sphere (0 : ℂ) 1 by simpa using he)
    simpa using this
  have he' := hTn e' he'T
  refine ⟨Hf' e', C' e', N' e', hN' e' he', fun s h0 h1 h2 => ?_, hr' e' he'⟩
  refine hb' e' he' s h0 (h1.trans_le (hεle e' he'T)) ?_
  have hsplit : (s - s₀) * (starRingEnd ℂ) e' =
      (s - s₀) * (starRingEnd ℂ) e + (s - s₀) * (starRingEnd ℂ) (e' - e) := by
    rw [map_sub]; ring
  have hn : ((s - s₀) * (starRingEnd ℂ) (e' - e)).re ≤ ‖s - s₀‖ * (1 / 8) := by
    refine (Complex.re_le_norm _).trans ?_
    rw [norm_mul, RCLike.norm_conj]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    rw [mem_ball, dist_eq_norm] at hee'
    rw [← norm_neg, neg_sub]
    exact hee'.le
  rw [hsplit, Complex.add_re]
  linarith

/-- Comparison data at `t = 0`: `momGen` itself. -/
theorem finData_zero : ∃ ε > 0, FinData φ ρ a b p 0 ε := by
  have hab := G.data.le
  obtain ⟨Bφ, hBφ⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (G.data.continuousOn_φ le_rfl le_rfl)
  obtain ⟨Mρ, hMρ⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (G.data.continuousOn_ρ le_rfl le_rfl)
  have hBφ0 : 0 ≤ Bφ := (norm_nonneg _).trans (hBφ a (left_mem_Icc.2 hab))
  have hMρ0 : 0 ≤ Mρ := (norm_nonneg _).trans (hMρ a (left_mem_Icc.2 hab))
  refine ⟨1 / (2 * (Bφ + 1)), by positivity, fun v _ => ?_⟩
  refine ⟨cau φ ρ a b, 2 * Mρ * (b - a), ∅, measure_empty,
    fun s _ => ⟨fun _ => 0, AlgZ.zero, Eventually.of_forall fun z => by simp⟩,
    fun t h0 h1 _ => ?_⟩
  rw [sub_zero] at h0 h1 ⊢
  have ht0 : t ≠ 0 := norm_pos_iff.1 h0
  have htB : ‖t‖ * Bφ ≤ 1 / 2 := by
    rw [lt_div_iff₀ (by positivity)] at h1
    nlinarith
  have ht1 : ‖t‖ ≤ 1 := by
    rw [lt_div_iff₀ (by positivity)] at h1
    nlinarith
  have hden : ∀ x ∈ Icc a b, 1 / 2 ≤ ‖1 - t * φ (x : ℂ)‖ := fun x hx => by
    have h2 := norm_sub_norm_le (1 : ℂ) (t * φ (x : ℂ))
    rw [norm_one, norm_mul] at h2
    have h3 : ‖t‖ * ‖φ (x : ℂ)‖ ≤ ‖t‖ * Bφ := mul_le_mul_of_nonneg_left (hBφ x hx) h0.le
    linarith
  constructor
  · refine analyticAt_pathK hab (G.data.continuousOn_φ le_rfl le_rfl)
      (G.data.continuousOn_ρ le_rfl le_rfl) fun x hx h => ?_
    have h2 := hden x hx
    rw [h, mul_inv_cancel₀ ht0, sub_self, norm_zero] at h2
    linarith
  · rw [← momGen_eq φ ρ a b ht0, momGen]
    have hC0 : 0 ≤ 2 * Mρ * (b - a) := by have := sub_nonneg.2 hab; positivity
    have hint : ‖∫ x in a..b, ρ (x : ℂ) / (1 - t * φ (x : ℂ))‖ ≤ 2 * Mρ * |b - a| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun x hx => ?_
      rw [uIoc_of_le hab] at hx
      have hx' := Ioc_subset_Icc_self hx
      rw [norm_div]
      calc ‖ρ (x : ℂ)‖ / ‖1 - t * φ (x : ℂ)‖ ≤ Mρ / (1 / 2) :=
            div_le_div₀ hMρ0 (hMρ x hx') (by norm_num) (hden x hx')
        _ = 2 * Mρ := by ring
    rw [abs_of_nonneg (sub_nonneg.2 hab)] at hint
    refine hint.trans ?_
    rw [le_div_iff₀ h0]
    nlinarith

/-- Comparison data at a finite non-zero point of the `t`-plane. -/
theorem finData_ne {st : ℂ} (hst : st ≠ 0) : ∃ ε > 0, FinData φ ρ a b p st ε := by
  obtain ⟨ε₀, hε₀, hU⟩ := G.exists_comp_uniform st⁻¹
  have hn : 0 < ‖st‖ := norm_pos_iff.2 hst
  refine ⟨min (ε₀ * ‖st‖ ^ 2 / 2) (‖st‖ / 16), lt_min (by positivity) (by positivity),
    fun v hv => ?_⟩
  set cst := (starRingEnd ℂ) st with hcst
  have hcst0 : cst ≠ 0 := by rw [hcst]; simpa using hst
  have hcn : ‖cst‖ = ‖st‖ := RCLike.norm_conj st
  set e : ℂ := v * cst / st with he
  have hen : ‖e‖ = 1 := by
    rw [he, norm_div, norm_mul, hv, hcn, one_mul, div_self hn.ne']
  obtain ⟨Hf, C, N, hN, hb, hr⟩ := hU e hen
  refine ⟨Hf, C * ‖st‖, N, hN, hr, fun t h0 h1 h2 => ?_⟩
  have h1a : ‖t - st‖ < ε₀ * ‖st‖ ^ 2 / 2 := h1.trans_le (min_le_left _ _)
  have h1b : ‖t - st‖ < ‖st‖ / 16 := h1.trans_le (min_le_right _ _)
  have htn : 15 / 16 * ‖st‖ ≤ ‖t‖ := by
    have := norm_sub_norm_le st t
    rw [← norm_neg (st - t), neg_sub] at this
    linarith
  have htpos : 0 < ‖t‖ := by linarith
  have ht0 : t ≠ 0 := norm_pos_iff.1 htpos
  have hσ : t⁻¹ - st⁻¹ = -(t - st) * (t⁻¹ * st⁻¹) := by field_simp; ring
  have hσn : ‖t⁻¹ - st⁻¹‖ = ‖t - st‖ / (‖t‖ * ‖st‖) := by
    rw [hσ, norm_mul, norm_neg, norm_mul, norm_inv, norm_inv]
    field_simp
  have hσpos : 0 < ‖t⁻¹ - st⁻¹‖ := by rw [hσn]; positivity
  have hσlt : ‖t⁻¹ - st⁻¹‖ < ε₀ := by
    rw [hσn, div_lt_iff₀ (by positivity)]
    have : ε₀ * (15 / 16 * ‖st‖ * ‖st‖) ≤ ε₀ * (‖t‖ * ‖st‖) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right htn hn.le) hε₀.le
    nlinarith
  -- the cone condition
  set A : ℂ := -((t - st) * (starRingEnd ℂ) v) / ((‖st‖ ^ 2 : ℝ) : ℂ) with hA
  set q : ℂ := st / t with hq
  have hnn : ((‖st‖ ^ 2 : ℝ) : ℂ) = st * cst := by
    rw [hcst, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hprod : (t⁻¹ - st⁻¹) * (starRingEnd ℂ) e = A * q := by
    have hce : (starRingEnd ℂ) e = (starRingEnd ℂ) v * st / cst := by
      rw [he, map_div₀, map_mul, hcst, Complex.conj_conj]
    rw [hce, hσ, hA, hq, hnn]
    field_simp
  have hAn : ‖A‖ = ‖t - st‖ / ‖st‖ ^ 2 := by
    rw [hA, norm_div, norm_neg, norm_mul, RCLike.norm_conj, hv, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hAre : A.re < ‖A‖ / 2 := by
    have : A.re = -((t - st) * (starRingEnd ℂ) v).re / ‖st‖ ^ 2 := by
      rw [hA, Complex.div_ofReal_re, Complex.neg_re]
    have hp := pow_pos hn 2
    rw [this, hAn, div_lt_iff₀ hp]
    have e2 : ‖t - st‖ / ‖st‖ ^ 2 / 2 * ‖st‖ ^ 2 = ‖t - st‖ / 2 := by field_simp
    rw [e2]
    linarith
  have hq1 : ‖q - 1‖ ≤ 1 / 15 := by
    have : q - 1 = -(t - st) / t := by rw [hq]; field_simp; ring
    rw [this, norm_div, norm_neg, div_le_iff₀ htpos]
    linarith
  have hqn : 14 / 15 ≤ ‖q‖ := by
    have := norm_sub_norm_le (1 : ℂ) (1 - q)
    rw [sub_sub_cancel, norm_one, ← norm_neg (1 - q), neg_sub] at this
    linarith
  have hσA : ‖t⁻¹ - st⁻¹‖ = ‖A‖ * ‖q‖ := by rw [← norm_mul, ← hprod, norm_mul, RCLike.norm_conj, hen, mul_one]
  have hcone : ((t⁻¹ - st⁻¹) * (starRingEnd ℂ) e).re ≤ 5 / 8 * ‖t⁻¹ - st⁻¹‖ := by
    have hsplit : A * q = A + A * (q - 1) := by ring
    have h3 : (A * (q - 1)).re ≤ ‖A‖ * (1 / 15) := by
      refine (Complex.re_le_norm _).trans ?_
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left hq1 (norm_nonneg _)
    rw [hprod, hsplit, Complex.add_re, hσA]
    have hA0 : 0 ≤ ‖A‖ := norm_nonneg _
    nlinarith
  obtain ⟨han, hbd⟩ := hb t⁻¹ hσpos hσlt hcone
  refine ⟨han, ?_⟩
  rw [norm_mul, norm_inv]
  calc ‖t‖⁻¹ * ‖Hf t⁻¹‖ ≤ ‖t‖⁻¹ * (C / ‖t⁻¹ - st⁻¹‖) :=
        mul_le_mul_of_nonneg_left hbd (by positivity)
    _ = C * ‖st‖ / ‖t - st‖ := by
        rw [hσn]
        field_simp

/-- Comparison data at infinity. -/
theorem infData : ∃ R > 0, InfData φ ρ a b p R := by
  obtain ⟨ε₀, hε₀, hU⟩ := G.exists_comp_uniform 0
  refine ⟨1 / ε₀, by positivity, fun v hv => ?_⟩
  obtain ⟨Hf, C, N, hN, hb, hr⟩ := hU (-(starRingEnd ℂ) v) (by rw [norm_neg, RCLike.norm_conj, hv])
  refine ⟨Hf, C, N, hN, hr, fun t h1 h2 => ?_⟩
  have htpos : 0 < ‖t‖ := lt_trans (by positivity) h1
  have ht0 : t ≠ 0 := norm_pos_iff.1 htpos
  have hs0 : 0 < ‖t⁻¹ - 0‖ := by rw [sub_zero, norm_inv]; positivity
  have hs1 : ‖t⁻¹ - 0‖ < ε₀ := by
    rw [sub_zero, norm_inv, inv_lt_comm₀ htpos hε₀, ← one_div]
    exact h1
  have hinv : t⁻¹ = (starRingEnd ℂ) t / ((‖t‖ ^ 2 : ℝ) : ℂ) := by
    have h3 : t * (starRingEnd ℂ) t = ((‖t‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hc : (starRingEnd ℂ) t ≠ 0 := by simpa using ht0
    rw [← h3]
    field_simp
  have hcone : ((t⁻¹ - 0) * (starRingEnd ℂ) (-(starRingEnd ℂ) v)).re ≤ 5 / 8 * ‖t⁻¹ - 0‖ := by
    have h4 : (t⁻¹ - 0) * (starRingEnd ℂ) (-(starRingEnd ℂ) v) =
        -((starRingEnd ℂ) (t * (starRingEnd ℂ) v)) / ((‖t‖ ^ 2 : ℝ) : ℂ) := by
      rw [sub_zero, map_neg, Complex.conj_conj, map_mul, Complex.conj_conj, hinv]
      ring
    rw [h4, Complex.div_ofReal_re, Complex.neg_re, Complex.conj_re, sub_zero, norm_inv,
      div_le_iff₀ (by positivity)]
    have : 5 / 8 * ‖t‖⁻¹ * ‖t‖ ^ 2 = 5 / 8 * ‖t‖ := by field_simp
    rw [this]
    linarith
  obtain ⟨han, hbd⟩ := hb t⁻¹ hs0 hs1 hcone
  refine ⟨han, ?_⟩
  rw [sub_zero, norm_inv] at hbd
  rw [norm_mul, norm_inv]
  calc ‖t‖⁻¹ * ‖Hf t⁻¹‖ ≤ ‖t‖⁻¹ * (C / ‖t‖⁻¹) := mul_le_mul_of_nonneg_left hbd (by positivity)
    _ = C := by field_simp

end GrowthSetup

end SemialgMoments.OneVar

end
end
