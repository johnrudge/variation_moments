module

public import SemialgMoments.Families.MG1Input
public import SemialgMoments.Families.GapLower
public import SemialgMoments.New.BranchBasePoint

/-!
# Lemma mg(1) for every admissible puncture set

The manuscript works with any finite `Σ ∋ 0, ∞` off which `G` continues ("these spaces do not
depend on the choice of `Σ`, since a path can be moved off finitely many further points"). Lemma
`mg1` produces one such algebraic set `Σ₀`. Here: for **every** finite `S` and every base point
`t₀` of the disc of convergence, a germ of `G` at `t₀` continuable off `S` is Nilsson at every
point of `S` and at `∞` (`nilsCond_any`), i.e. lies in `NR t₀ S`.

Proof: a path off `S` is preceded by a segment in the disc and moved off `S ∪ Σ₀`
(`PCont.exists_avoiding`). At `p ∈ Σ₀` and at `∞` the Nilsson property comes from `mg1`; at
`p ∉ Σ₀` the continuation is single valued on a disc about `p` (`exists_global`), hence
holomorphic at `p`.
-/

@[expose] public section
noncomputable section

open Filter Topology Set Metric unitInterval Complex
open SemialgMoments.ArithVar SemialgMoments.ArithVar.VarN SemialgMoments.Monodromy
open SemialgMoments.ThmE.Analytic SemialgMoments.PSEval

namespace SemialgMoments.MG

open BranchClaim

variable {S S₀ : Set ℂ} {t₀ t₀' : ℂ}

/-- **Transfer of the Nilsson property** from a germ continuable off `S₀` to one continuable off
`S`, both germs of one function `G` holomorphic on a disc containing the base points. -/
theorem nilsAt_transfer (hS : S.Finite) (hS₀ : S₀.Finite) {G : ℂ → ℂ} {ρ : ℝ}
    (hGa : AnalyticOnNhd ℂ G (ball 0 ρ)) (ht₀ : t₀ ∈ ball (0 : ℂ) ρ)
    (ht₀' : t₀' ∈ ball (0 : ℂ) ρ) (ht₀'S : t₀' ∉ S ∪ S₀) (φ : O S t₀) (ψ : O S₀ t₀')
    (hφ : rep φ =ᶠ[𝓝 t₀] G) (hψ : rep ψ =ᶠ[𝓝 t₀'] G) {e : ℂ → ℂ} (he : Continuous e)
    (key : ∃ c : ℝ, (∀ w : ℂ, w.re < c → e w ∉ S ∪ S₀) ∧ ∀ w₀ : ℂ, w₀.re < c →
      ∀ δ : Path t₀' (e w₀), (∀ t, δ t ∉ S₀) → ∀ F : I → ℂ → ℂ, IsContinuation δ F →
        F 0 =ᶠ[𝓝 t₀'] rep ψ →
        ∃ u : ℂ → ℂ, Nils u ∧ AnalyticOnNhd ℂ u {w | w.re < c} ∧ (F 1 ∘ e) =ᶠ[𝓝 w₀] u) :
    NilsAt φ e := by
  obtain ⟨c, hc, hkey⟩ := key
  refine ⟨c, fun w hw h => hc w hw (Or.inl h), fun w₀ hw₀ δ hδ F hF hF0 => ?_⟩
  have H1 : PCont (linePath t₀' t₀) (G : GermAt t₀') (G : GermAt t₀) :=
    PCont.of_analytic _ fun s => hGa _ (linePath_mem_ball ht₀' ht₀ s)
  have H2 : PCont δ (G : GermAt t₀) ((F 1 : ℂ → ℂ) : GermAt (e w₀)) :=
    ⟨F, hF, Germ.coe_eq.2 (hF0.trans hφ), rfl⟩
  obtain ⟨δ', hδ', -, F', hF', h0', h1'⟩ :=
    (pCont_trans H1 H2).exists_avoiding (hS.union hS₀) ht₀'S (hc w₀ hw₀) one_pos
  obtain ⟨u, hu, hua, hue⟩ := hkey w₀ hw₀ δ' (fun t ht => hδ' t (Or.inr ht)) F' hF'
    ((Germ.coe_eq.1 h0').trans hψ.symm)
  have h1 : F 1 =ᶠ[𝓝 (e w₀)] F' 1 := (Germ.coe_eq.1 h1').symm
  exact ⟨u, hu, hua, (h1.comp_tendsto (he.tendsto w₀)).trans hue⟩

/-- The chart of a function holomorphic on a disc about `p` is a Nilsson function. -/
theorem nils_chart_of_analytic {f : ℂ → ℂ} {p : ℂ} {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1)
    (hf : AnalyticOnNhd ℂ f (ball p r)) : Nils (f ∘ chartAt p) := by
  refine ⟨⟨1, one_pos, 0, Polynomial.C (fun q => f (p + q)), r, hr, hr1, ?_, Real.log r,
    fun w hw => ?_⟩⟩
  · refine CoeffAn.C fun q hq => ?_
    have hq' : p + q ∈ ball p r := by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left]; exact mem_ball_zero_iff.1 hq
    exact (hf _ hq').comp_of_eq (analyticAt_const.add analyticAt_id) rfl
  · simp [ev_C, ThmE.Analytic.chartAt]

theorem chartAt_mem_ball {p w : ℂ} {r : ℝ} (hr : 0 < r) (hw : w.re < Real.log r) :
    chartAt p w ∈ ball p r := by
  rw [mem_ball, dist_eq_norm, ThmE.Analytic.chartAt, add_sub_cancel_left, Complex.norm_exp]
  calc Real.exp w.re < Real.exp (Real.log r) := Real.exp_lt_exp.2 hw
    _ = r := Real.exp_log hr

/-- **At a point off `S₀`** a germ continuable off `S₀` is holomorphic in the chart. -/
theorem key_off (hS : S.Finite) (hS₀ : S₀.Finite) {p : ℂ} (hp : p ∉ S₀) (ψ : O S₀ t₀') :
    ∃ c : ℝ, (∀ w : ℂ, w.re < c → chartAt p w ∉ S ∪ S₀) ∧ ∀ w₀ : ℂ, w₀.re < c →
      ∀ δ : Path t₀' (chartAt p w₀), (∀ t, δ t ∉ S₀) → ∀ F : I → ℂ → ℂ, IsContinuation δ F →
        F 0 =ᶠ[𝓝 t₀'] rep ψ →
        ∃ u : ℂ → ℂ, Nils u ∧ AnalyticOnNhd ℂ u {w | w.re < c} ∧
          (F 1 ∘ chartAt p) =ᶠ[𝓝 w₀] u := by
  obtain ⟨cA, hcA⟩ := chartAt_avoid (hS.union hS₀) p
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hS₀.isClosed.isOpen_compl p hp
  set r₁ := min r 1 with hr₁
  have hr₁0 : 0 < r₁ := lt_min hr one_pos
  have hr₁r : ball p r₁ ⊆ ball p r := ball_subset_ball (min_le_left _ _)
  refine ⟨min cA (Real.log r₁), fun w hw => hcA w (lt_of_lt_of_le hw (min_le_left _ _)),
    fun w₀ hw₀ δ hδ F hF hF0 => ?_⟩
  have hw₀b : chartAt p w₀ ∈ ball p r₁ :=
    chartAt_mem_ball hr₁0 (lt_of_lt_of_le hw₀ (min_le_right _ _))
  have hFψ : PCont δ (rep ψ : GermAt t₀') ((F 1 : ℂ → ℂ) : GermAt (chartAt p w₀)) :=
    ⟨F, hF, Germ.coe_eq.2 hF0, rfl⟩
  have hcont : ContIn (ball p r₁) (chartAt p w₀) (F 1) := by
    intro x κ hκ
    have hav : ∀ t, (δ.trans κ) t ∉ S₀ := by
      intro t
      rw [Path.trans_apply]
      split_ifs
      · exact hδ _
      · exact fun h => hball (hr₁r (hκ _)) h
    obtain ⟨K, hK, hK0⟩ := (rep_cont ψ).2 x (δ.trans κ) hav
    obtain ⟨h, Hδ, Hκ⟩ := PCont.split (g := (rep ψ : GermAt t₀'))
      ⟨K, hK, Germ.coe_eq.2 hK0, rfl⟩
    rw [Hδ.unique hFψ] at Hκ
    obtain ⟨K', hK', hK'0, -⟩ := Hκ
    exact ⟨K', hK', Germ.coe_eq.1 hK'0⟩
  obtain ⟨f, hf, hf0, -⟩ := exists_global (convex_ball p r₁) isOpen_ball hw₀b hcont
  refine ⟨f ∘ chartAt p, nils_chart_of_analytic hr₁0 (min_le_right _ _) hf, fun w hw => ?_, ?_⟩
  · have hwb := chartAt_mem_ball (p := p) hr₁0 (lt_of_lt_of_le (show w.re < _ from hw)
      (min_le_right _ _))
    exact (hf _ hwb).comp_of_eq (analyticAt_const.add analyticAt_cexp) rfl
  · exact hf0.symm.comp_tendsto ((differentiable_chartAt p).continuous.tendsto w₀)

/-- **At a point of `S₀` (or at `∞`)**: the Nilsson property of the germ off `S₀`. -/
theorem key_of_nilsAt (hS : S.Finite) (hS₀ : S₀.Finite) {ψ : O S₀ t₀'} {e : ℂ → ℂ}
    (hψ : NilsAt ψ e) (havoid : ∃ c : ℝ, ∀ w : ℂ, w.re < c → e w ∉ S ∪ S₀) :
    ∃ c : ℝ, (∀ w : ℂ, w.re < c → e w ∉ S ∪ S₀) ∧ ∀ w₀ : ℂ, w₀.re < c →
      ∀ δ : Path t₀' (e w₀), (∀ t, δ t ∉ S₀) → ∀ F : I → ℂ → ℂ, IsContinuation δ F →
        F 0 =ᶠ[𝓝 t₀'] rep ψ →
        ∃ u : ℂ → ℂ, Nils u ∧ AnalyticOnNhd ℂ u {w | w.re < c} ∧ (F 1 ∘ e) =ᶠ[𝓝 w₀] u := by
  obtain ⟨cA, hcA⟩ := havoid
  obtain ⟨cψ, hcψ⟩ := hψ.mono
  obtain ⟨-, h⟩ := hcψ (min cψ cA) (min_le_left _ _)
  exact ⟨min cψ cA, fun w hw => hcA w (lt_of_lt_of_le hw (min_le_right _ _)), h⟩

theorem chartInf_avoid' (hS : S.Finite) (hS₀ : S₀.Finite) :
    ∃ c : ℝ, ∀ w : ℂ, w.re < c → chartInf w ∉ S ∪ S₀ :=
  chartInf_avoid (hS.union hS₀)

/-- **Lemma mg(1) for every finite puncture set**: a germ at a point `t₀` of the disc of
convergence of `G`, which continues along every path off `S`, is Nilsson at every point of `S`
and at `∞`. -/
theorem nilsCond_any {n : ℕ} {M : ℕ → ℂ} (hM : HasPres n M) (hS : S.Finite) {ρ : ℝ}
    (hG : ∀ t : ℂ, ‖t‖ < ρ → HasSum (fun m => M m * t ^ m) (∑' m, M m * t ^ m))
    (ht₀ : ‖t₀‖ < ρ) (φ : O S t₀) (hφ : rep φ =ᶠ[𝓝 t₀] fun z => ∑' m, M m * z ^ m) :
    NilsCond S φ := by
  obtain ⟨S₀, hS₀, ρ₀, -, -, hρ₀, -, hN⟩ := mg1 hM
  have hρ : 0 < ρ := (norm_nonneg _).trans_lt ht₀
  have hGa := chk_analytic hρ hG
  have hpos : (0 : ℝ) < min ρ₀ ρ := lt_min hρ₀ hρ
  have hfin : (Complex.ofReal ⁻¹' S).Finite := hS.preimage Complex.ofReal_injective.injOn
  obtain ⟨r, ⟨hr0, hrρ⟩, hrS⟩ := ((Set.Ioo_infinite hpos).sdiff hfin).nonempty
  have hr0' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr0.ne'
  have hrn : ‖(r : ℂ)‖ < min ρ₀ ρ := by
    rw [Complex.norm_real, Real.norm_of_nonneg hr0.le]; exact hrρ
  obtain ⟨hrS₀, ψ, hψ⟩ := hN r hr0' (lt_of_lt_of_le hrn (min_le_left _ _))
  have hrb : (r : ℂ) ∈ ball (0 : ℂ) ρ := mem_ball_zero_iff.2 (lt_of_lt_of_le hrn (min_le_right _ _))
  have ht₀b : t₀ ∈ ball (0 : ℂ) ρ := mem_ball_zero_iff.2 ht₀
  have hrSS : (r : ℂ) ∉ S ∪ S₀ := fun h => h.elim (fun h' => hrS h') hrS₀
  refine ⟨fun p _ => ?_, ?_⟩
  · refine nilsAt_transfer hS hS₀ hGa ht₀b hrb hrSS φ (ψ : O S₀ (r : ℂ)) hφ hψ
      (differentiable_chartAt p).continuous ?_
    by_cases hpS₀ : p ∈ S₀
    · exact key_of_nilsAt hS hS₀ (ψ.2.1 p hpS₀) (chartAt_avoid (hS.union hS₀) p)
    · exact key_off hS hS₀ hpS₀ _
  · exact nilsAt_transfer hS hS₀ hGa ht₀b hrb hrSS φ (ψ : O S₀ (r : ℂ)) hφ hψ
      differentiable_chartInf.continuous (key_of_nilsAt hS hS₀ ψ.2.2 (chartInf_avoid' hS hS₀))

/-- **The moment series is in `CR` for every admissible puncture set.** -/
theorem mk_mem_CR_any {n : ℕ} {M : ℕ → ℂ} (hM : HasPres n M) (hS : S.Finite) {ρ : ℝ}
    (hG : ∀ t : ℂ, ‖t‖ < ρ → HasSum (fun m => M m * t ^ m) (∑' m, M m * t ^ m))
    (ht₀ : ‖t₀‖ < ρ) (φ : O S t₀) (hφ : rep φ =ᶠ[𝓝 t₀] fun z => ∑' m, M m * z ^ m)
    {ρ' : ℝ} (hρ' : ‖t₀‖ < ρ') (hρ'ρ : ρ' < ρ) : PowerSeries.mk M ∈ CR t₀ hS ρ' hρ' :=
  ⟨absConv_of_hasSum ((norm_nonneg _).trans hρ'.le) hρ'ρ hG, ⟨φ, nilsCond_any hM hS hG ht₀ φ hφ⟩,
    hφ.trans (Eventually.of_forall fun t => (eval_mk M t).symm)⟩

end SemialgMoments.MG
