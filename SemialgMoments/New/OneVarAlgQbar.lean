module

public import SemialgMoments.New.OneVarAlgGerm
public import SemialgMoments.New.OneVarAlgSeries

/-!
# `QbarHyp` for curves over `ℚ̄`

* `algAt_acqFun`, `algAt_comboFun`: the acquired terms `t⁻¹ φ_i(t⁻¹)` and their rational
  combinations are algebraic over `ℚ̄[t]` when the curves have coefficients in `ℚ̄`.
* `taylorCoeff_mem_qbar_of_bev`: a function holomorphic at `0` that satisfies a non-trivial
  polynomial relation over `ℚ̄[t]` near `0` has Taylor coefficients in `ℚ̄`
  (from `exists_powerSeries_map_eq_of_root`: `ℚ̄⟦t⟧` is algebraically closed in `ℂ⟦t⟧`).
* `qbarHyp_of_qbar`: **`QbarHyp` holds** at every real base point `t₀ > 0`.
-/

@[expose] public section
noncomputable section

open Filter Topology Polynomial Problem26

namespace SemialgMoments.OneVar

open Monodromy BranchClaim PSEval

variable {K : ℕ} {p : Fin K → ℂ[X][X]}

theorem analyticAt_bev (P : KZ.Qbar[X][X]) {f : ℂ → ℂ} {z : ℂ} (hf : AnalyticAt ℂ f z) :
    AnalyticAt ℂ (fun y => bev P y (f y)) z := by
  have e : (fun y => bev P y (f y)) = fun y => ∑ i ∈ Finset.range (P.natDegree + 1),
      ((P.coeff i).map (algebraMap KZ.Qbar ℂ)).eval y * f y ^ i := by
    funext y
    rw [bev_eq_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [eval_map]
  rw [e]
  exact Finset.analyticAt_fun_sum _ fun i _ =>
    ((Polynomial.differentiable _).analyticAt z).mul (hf.pow i)

/-- The acquired terms are algebraic over `ℚ̄[t]`. -/
theorem algAt_acqFun (hq : ∀ k i j, ((p k).coeff i).coeff j ∈ KZ.Qbar) {t₀ : ℂ} (ht0 : t₀ ≠ 0)
    (hreg : ∀ k, t₀⁻¹ ∈ Regular (p k)) (i : Sheet p) : AlgAt t₀ (acqFun p hreg i) := by
  obtain ⟨P, hP⟩ := exists_lift_qbar (hq i.1)
  have hP0 : P ≠ 0 := by
    intro h
    have h1 : p i.1 = 0 := by rw [← hP, h, Polynomial.map_zero]
    have h2 := (hreg i.1).1
    rw [h1] at h2
    simp at h2
  set B := localBranches (hreg i.1) with hB
  have hinv : Tendsto (fun t : ℂ => t⁻¹) (𝓝 t₀) (𝓝 t₀⁻¹) := (continuousAt_inv₀ ht0).tendsto
  have hball : ∀ᶠ z in 𝓝 t₀, z⁻¹ ∈ Metric.ball t₀⁻¹ B.ε :=
    hinv.eventually (Metric.ball_mem_nhds _ B.pos)
  have h1 : AlgAt t₀ (fun z => B.φ i.2 z⁻¹) := by
    refine algAt_of_bev_inv ht0 hP0 ?_
    filter_upwards [hball.filter_mono nhdsWithin_le_nhds] with z hz
    have := B.root _ hz i.2
    rw [← bev_lift, hP]
    exact this
  have h2 : AlgAt t₀ (fun z : ℂ => z⁻¹) :=
    (algAt_id t₀).inv ((continuousAt_id.eventually_ne ht0).filter_mono nhdsWithin_le_nhds)
  exact h2.fun_mul h1

theorem algAt_comboFun {ι : Type} [Fintype ι] {z₀ : ℂ} {AF : ι → ℂ → ℂ}
    (h : ∀ i, AlgAt z₀ (AF i)) (q : ι → ℚ) : AlgAt z₀ (comboFun AF q) :=
  AlgAt.fun_sum _ fun i _ => (algAt_const z₀ (ratCast_mem_qbar (q i))).fun_mul (h i)

theorem absConv_mono {f : PowerSeries ℂ} {ρ ρ' : ℝ} (hf : AbsConv f ρ) (h0 : 0 ≤ ρ')
    (h : ρ' ≤ ρ) : AbsConv f ρ' :=
  Summable.of_nonneg_of_le (fun n => by positivity)
    (fun n => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 h n) (norm_nonneg _)) hf

/-- **Algebraic power series over `ℚ̄[t]` have coefficients in `ℚ̄`.** -/
theorem taylorCoeff_mem_qbar_of_bev {g : ℂ → ℂ} (hg : AnalyticAt ℂ g 0) {P : KZ.Qbar[X][X]}
    (hP : P ≠ 0) (h : ∀ᶠ z in 𝓝 (0 : ℂ), bev P z (g z) = 0) (m : ℕ) :
    taylorCoeff g m ∈ KZ.Qbar := by
  obtain ⟨ρ, hρ, hG, hev⟩ := taylor_represents hg
  set G : PowerSeries ℂ := PowerSeries.mk fun n => iteratedDeriv n g 0 / (n.factorial : ℂ) with hGdef
  obtain ⟨ρ₁, hρ₁, hball⟩ := Metric.eventually_nhds_iff_ball.1 h
  set r := min ρ ρ₁ with hr
  have hr0 : 0 < r := lt_min hρ hρ₁
  have hGr : AbsConv G r := absConv_mono hG hr0.le (min_le_left _ _)
  let a := algebraMap KZ.Qbar ℂ
  let Pps : Polynomial (PowerSeries KZ.Qbar) := P.map coeToPowerSeries.ringHom
  have hPps : Pps ≠ 0 := by
    intro h0
    apply hP
    have hinj : Function.Injective (coeToPowerSeries.ringHom : KZ.Qbar[X] →+* _) :=
      Polynomial.coe_injective _
    exact (Polynomial.map_eq_zero_iff hinj).1 h0
  have hexp : Polynomial.eval₂ (PowerSeries.map a) G Pps =
      ∑ i ∈ Finset.range (P.natDegree + 1), (((P.coeff i).map a : ℂ[X]) : PowerSeries ℂ) * G ^ i := by
    rw [Polynomial.eval₂_map, eval₂_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [RingHom.comp_apply, coeToPowerSeries.ringHom_apply, Polynomial.polynomial_map_coe]
  have hzero : Polynomial.eval₂ (PowerSeries.map a) G Pps = 0 := by
    rw [hexp]
    have hterm : ∀ i ∈ Finset.range (P.natDegree + 1),
        AbsConv ((((P.coeff i).map a : ℂ[X]) : PowerSeries ℂ) * G ^ i) r := fun i _ =>
      AbsConv.mul hr0.le (AbsConv.polynomial hr0.le _) (AbsConv.pow hr0.le hGr i)
    refine eq_zero_of_eval_eq_zero hr0 (AbsConv.sum hr0.le _ _ hterm) fun t ht => ?_
    rw [eval_sum hr0.le ht.le _ _ hterm]
    have ht1 : ‖t‖ ≤ ρ := ht.le.trans (min_le_left _ _)
    have ht2 : t ∈ Metric.ball (0 : ℂ) ρ₁ := by
      rw [mem_ball_zero_iff]; exact ht.trans_le (min_le_right _ _)
    rw [← hball t ht2, bev_eq_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [eval_mul hr0.le (AbsConv.polynomial hr0.le _) (AbsConv.pow hr0.le hGr i) ht.le,
      eval_polynomial hr0.le _ ht.le, eval_pow hr0.le hGr ht.le, hev t ht1, eval_map]
  obtain ⟨g₀, hg₀⟩ := exists_powerSeries_map_eq_of_root G Pps hPps hzero
  have : taylorCoeff g m = a (PowerSeries.coeff m g₀) := by
    rw [← PowerSeries.coeff_map, hg₀, hGdef, PowerSeries.coeff_mk]
    rfl
  rw [this]
  exact (PowerSeries.coeff m g₀).2

/-- **`QbarHyp` for curves over `ℚ̄`.** -/
theorem qbarHyp_of_qbar (hq : ∀ k i j, ((p k).coeff i).coeff j ∈ KZ.Qbar) {t₀ : ℝ} (ht₀ : 0 < t₀)
    (hreg : ∀ k, (t₀ : ℂ)⁻¹ ∈ Regular (p k)) (q : Sheet p → ℚ) : QbarHyp p hreg q := by
  intro D hD H K' g hH hg hgH m
  have ht0 : (t₀ : ℂ) ≠ 0 := by exact_mod_cast ht₀.ne'
  have hAan := analyticAt_acqFun ht0 hreg
  have haan : AnalyticAt ℂ (comboFun (acqFun p hreg) q) (t₀ : ℂ) := analyticAt_comboFun hAan q
  have halg : AlgAt (t₀ : ℂ) (D.app (comboFun (acqFun p hreg) q)) :=
    algAt_app (algAt_comboFun (fun i => algAt_acqFun hq ht0 hreg i) q) haan D hD
  obtain ⟨P, hP0, hP⟩ := algAt_iff.1 halg
  -- the relation for `H` along the ray
  have hHF : H =ᶠ[𝓝 (t₀ : ℂ)] D.app (comboFun (acqFun p hreg) q) := Germ.coe_eq.1 hH.germ
  have hΦan : ∀ t : ℝ, 0 < t → t ≤ t₀ → AnalyticAt ℂ (fun y => bev P y (H y)) t :=
    fun t h1 h2 => analyticAt_bev P (hH.analytic t h1 h2)
  have hΦ0 : (fun y => bev P y (H y)) =ᶠ[𝓝 (t₀ : ℂ)] fun _ => 0 := by
    refine (hΦan t₀ ht₀ le_rfl).frequently_zero_iff_eventually_zero.1 (Eventually.frequently ?_)
    filter_upwards [hP, hHF.filter_mono nhdsWithin_le_nhds] with z hz hz'
    rw [hz']; exact hz
  have hray : ∀ t : ℝ, 0 < t → t ≤ t₀ → bev P t (H t) = 0 := fun t h1 h2 =>
    (eventuallyEq_of_segment hΦan (fun _ _ _ => analyticAt_const) hΦ0 h1 h2).self_of_nhds
  -- the relation for `g`
  set d := P.natDegree with hd
  let P₂ : KZ.Qbar[X][X] := ∑ i ∈ Finset.range (d + 1),
    C (X ^ (K' * (d - i)) * P.coeff i) * X ^ i
  have hP₂c : P₂.coeff d = P.coeff d := by
    simp only [P₂, finsetSum_coeff, coeff_C_mul, coeff_X_pow]
    rw [Finset.sum_eq_single d]
    · simp
    · intro i _ hi
      simp [hi.symm]
    · intro h; simp at h
  have hP₂0 : P₂ ≠ 0 := by
    intro h0
    have h1 : P.coeff d = 0 := by rw [← hP₂c, h0, coeff_zero]
    exact hP0 (leadingCoeff_eq_zero.1 h1)
  have hbev : ∀ z w : ℂ, bev P₂ z (z ^ K' * w) = z ^ (K' * d) * bev P z w := by
    intro z w
    rw [bev_eq_sum P, Finset.mul_sum]
    simp only [P₂, bev, eval₂_finsetSum, eval₂_mul, eval₂_C, eval₂_pow, eval₂_X,
      coe_eval₂RingHom]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i ≤ d := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    have e : K' * d = K' * (d - i) + K' * i := by
      rw [← Nat.mul_add, Nat.sub_add_cancel hi']
    rw [e, pow_add, mul_pow, ← pow_mul]
    ring
  have hΨan : AnalyticAt ℂ (fun y => bev P₂ y (g y)) 0 := analyticAt_bev P₂ hg
  have hΨ0 : ∀ᶠ z in 𝓝 (0 : ℂ), bev P₂ z (g z) = 0 := by
    refine hΨan.frequently_zero_iff_eventually_zero.1 ?_
    have htend : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝[≠] (0 : ℂ)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝 (0 : ℝ)) (𝓝 ((0 : ℝ) : ℂ)) :=
          Complex.continuous_ofReal.continuousAt
        simpa using this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with t ht
        simpa using (ne_of_gt ht : t ≠ 0)
    refine htend.frequently (Eventually.frequently ?_)
    filter_upwards [hgH, Ioo_mem_nhdsGT ht₀] with t ht ht'
    rw [ht, hbev, hray t ht'.1 ht'.2.le, mul_zero]
  exact taylorCoeff_mem_qbar_of_bev hg hP₂0 hΨ0 m

end SemialgMoments.OneVar

end
end

#print axioms SemialgMoments.OneVar.qbarHyp_of_qbar
