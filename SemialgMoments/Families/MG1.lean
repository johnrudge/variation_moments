module

public import SemialgMoments.Families.NilsCurve
public import SemialgMoments.Families.AlgSing
public import SemialgMoments.Families.Rays1Aff
public import SemialgMoments.Families.BranchSysCont
public import SemialgMoments.ThmE.Analytic.Global
public import SemialgMoments.ThmE.Analytic.NilsRing
public import SemialgMoments.ThmE.Analytic.Indep

/-!
# Lemma mg(1): the generating function is of Nilsson class

For a presentation of dimension at most `n` (algebraic data), the germ at a small base point
`t₀ ≠ 0` of `G(t) = Σ M_m t^m` continues along every path avoiding a finite set `S` of algebraic
numbers containing `0`, and every continuation is of Nilsson class at every puncture and at `∞`:
the germ lies in the Nilsson ring `NR` of `ThmE/Analytic` (`mg1`).

* `pres_hasSum`: the series converges on a disc.
* `pres_branch`: the branch system containing `G` (fibre periods of the suspended data, off an
  algebraic exceptional set, `fibLocSysHyp_alg`).
* `exists_u`, `branch_along`: continuation into a left half plane of the logarithmic coordinate
  of a chart, and the branch along a curve of the half plane.
* `nilsAt_chartAt`, `nilsAt_chartInf`: Corollary rays(1) (`rays1_aff`, `rays1_ray`), the
  expansion of `coeff_of_inI`, and `nils_of_curve`.
-/

@[expose] public section
noncomputable section

open Filter Topology Set Metric unitInterval Complex MeasureTheory Problem26 MvPolynomial
open OAI.NumberTheory.Transcendence
open SemialgMoments.ArithVar SemialgMoments.ArithVar.VarN SemialgMoments.Monodromy
open SemialgMoments.ThmE.Analytic

namespace SemialgMoments.MG

/-- **The moment series of a presentation converges on a disc.** -/
theorem pres_hasSum {n : ℕ} {M : ℕ → ℂ} (hM : HasPres n M) :
    ∃ ρ > 0, ∀ t : ℂ, ‖t‖ < ρ → HasSum (fun m => M m * t ^ m) (∑' m, M m * t ^ m) := by
  obtain ⟨P, hPN, hPM⟩ := hM
  have hterm := fun i => LiftProof.term_liftQ (hPN i) (P.f i) (P.g i)
    (semialgFun_iff.1 (P.semialg_f i)) (semialgFun_iff.1 (P.semialg_g i)) (P.integrable i)
  choose F hF hS using hterm
  have hev : ∀ᶠ t in 𝓝 (0 : ℂ), ∀ i, HasSum
      (fun m : ℕ => (∫ x, P.f i x ^ m * P.g i x) * t ^ m) (F i t) := by
    rw [eventually_all]; exact hS
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨ρ, hρ, fun t ht => ?_⟩
  have h2 := hball (show dist t 0 < ρ by simpa using ht)
  have hs : HasSum (fun m => M m * t ^ m) (∑ i, F i t) := by
    have e : ∀ m, M m * t ^ m = ∑ i, (∫ x, P.f i x ^ m * P.g i x) * t ^ m := fun m => by
      rw [← hPM m, SemialgPair.moment, Finset.sum_mul]
    simp only [e]
    exact hasSum_sum fun i _ => h2 i
  rw [hs.tsum_eq]; exact hs

/-- **The branch system of the generating function**, with algebraic punctures. -/
theorem pres_branch {n : ℕ} {M : ℕ → ℂ} (hM : HasPres n M) :
    ∃ (S : Set ℂ) (B : ℂ → (ℂ → ℂ) → Prop), S.Finite ∧ (0 : ℂ) ∈ S ∧
      (∀ p ∈ S, IsAlgebraic ℚ p) ∧ BranchSys Sᶜ B ∧
      ∀ᶠ t in 𝓝[≠] (0 : ℂ), B t (fun z => ∑' m, M m * z ^ m) := by
  obtain ⟨J, 𝔇, K, c, u, hc, hu, hq, halg, hser⟩ := LiftProof.liftHypQ n M hM
  have hbd : ∀ j, ∃ c₀ : ℕ, ∀ x ∈ cube ((𝔇 j).q + 1),
      ‖eval ((𝔇 j).σ x) (𝔇 j).U‖ + 1 ≤ c₀ := fun j => by
    obtain ⟨R, hR⟩ := (isCompact_Icc (a := (0 : Fin ((𝔇 j).q + 1) → ℝ)) (b := 1)).exists_bound_of_continuousOn
      ((contDiff_evalR (𝔇 j).U).continuous.comp (𝔇 j).σ_smooth.continuous).continuousOn
    refine ⟨⌈R⌉₊ + 1, fun x hx => ?_⟩
    have h1 : ‖eval ((𝔇 j).σ x) (𝔇 j).U‖ ≤ R := hR x hx
    push_cast
    linarith [Nat.le_ceil R]
  choose cs hcs using hbd
  have hbu : ∀ k, ∃ c₀ : ℕ, ‖u k‖ + 1 ≤ c₀ := fun k =>
    ⟨⌈‖u k‖⌉₊ + 1, by push_cast; linarith [Nat.le_ceil ‖u k‖]⟩
  choose cu hcu using hbu
  set 𝔇' : Fin (K + J) → CubeDatum := Fin.append
    (fun k => ratDatum (c k) (u k) (cu k) (hcu k))
    (fun j => CubeDatum.susp (𝔇 j) (cs j) (hcs j)) with h𝔇'
  have h𝔇'a : ∀ i, (𝔇' i).Alg := fun i => by
    induction i using Fin.addCases with
    | left k => rw [h𝔇', Fin.append_left]; exact ratDatum_alg (hc k) (hu k) _ _
    | right j => rw [h𝔇', Fin.append_right]; exact CubeDatum.susp_alg _ (halg j) _ _
  have hL := fun i => fibLocSysHyp_alg (𝔇' i) (h𝔇'a i)
  choose E₁ hE₁ hEa hB using hL
  set Ω : Set ℂ := {t | t ≠ 0 ∧ ∀ i, t⁻¹ ∉ E₁ i} with hΩ
  have hinvfin : ∀ S : Set ℂ, S.Finite → {t : ℂ | t⁻¹ ∈ S}.Finite := fun S hS =>
    (hS.image fun w => w⁻¹).subset fun t ht => ⟨t⁻¹, ht, inv_inv t⟩
  have hfin : Ωᶜ.Finite := by
    refine ((finite_singleton (0 : ℂ)).union
      (finite_iUnion fun i => hinvfin _ (hE₁ i))).subset ?_
    intro t ht
    simp only [hΩ, mem_compl_iff, mem_ofPred_eq, not_and_or, not_not, not_forall] at ht
    rcases ht with h | ⟨i, h⟩
    · exact Or.inl h
    · exact Or.inr (mem_iUnion.2 ⟨i, h⟩)
  have hΩo : IsOpen Ω := by
    have : Ω = (Ωᶜ)ᶜ := (compl_compl Ω).symm
    rw [this]; exact hfin.isClosed.isOpen_compl
  have hBt : BranchSys Ω (tA 𝔇') := tA_branchSys hB hΩo fun t ht => ⟨ht.1, ht.2⟩
  have h2pi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  have hBB : BranchSys Ω fun s f => tA 𝔇' s fun z => 2 * Real.pi * Complex.I * f z :=
    hBt.const_mul h2pi
  refine ⟨Ωᶜ, fun s f => tA 𝔇' s fun z => 2 * Real.pi * Complex.I * f z, hfin, ?_, ?_,
    by rw [compl_compl]; exact hBB, ?_⟩
  · simp [hΩ]
  · intro p hp
    simp only [hΩ, mem_compl_iff, mem_ofPred_eq, not_and_or, not_not, not_forall] at hp
    rcases hp with h | ⟨i, h⟩
    · rw [h]; exact isAlgebraic_zero
    · have := (hEa i _ h).inv
      rwa [inv_inv] at this
  -- the seed
  set C : ℝ := ∑ j, (cs j : ℝ) + ∑ k, (cu k : ℝ) + 1 with hC
  have hCp : 0 < C := by positivity
  have hcsC : ∀ j, (cs j : ℝ) < C := fun j => by
    have h1 : (cs j : ℝ) ≤ ∑ j, (cs j : ℝ) :=
      Finset.single_le_sum (f := fun j => (cs j : ℝ)) (fun j _ => by positivity)
        (Finset.mem_univ j)
    have h2 : (0 : ℝ) ≤ ∑ k, (cu k : ℝ) := Finset.sum_nonneg fun k _ => by positivity
    linarith
  have hcuC : ∀ k, (cu k : ℝ) < C := fun k => by
    have h1 : (cu k : ℝ) ≤ ∑ k, (cu k : ℝ) :=
      Finset.single_le_sum (f := fun k => (cu k : ℝ)) (fun k _ => by positivity)
        (Finset.mem_univ k)
    have h2 : (0 : ℝ) ≤ ∑ j, (cs j : ℝ) := Finset.sum_nonneg fun j _ => by positivity
    linarith
  have hsmall : ∀ᶠ t in 𝓝[≠] (0 : ℂ), ‖t‖ < C⁻¹ := nhdsWithin_le_nhds
    (continuous_norm.continuousAt.eventually_lt continuousAt_const (by simpa using hCp))
  filter_upwards [eventually_nhdsNE_germ hser, hsmall, self_mem_nhdsWithin] with t ht hts ht0
  have ht0' : t ≠ 0 := ht0
  have hbig : C < ‖t⁻¹‖ := by
    have hnt : 0 < ‖t‖ := norm_pos_iff.2 ht0'
    rw [norm_inv]
    calc C = (C⁻¹)⁻¹ := (inv_inv C).symm
      _ < ‖t‖⁻¹ := (inv_lt_inv₀ (inv_pos.2 hCp) hnt).2 hts
  refine ⟨Fin.append (fun k s => 2 * Real.pi * Complex.I * (c k / (s - u k)))
    (fun j s => 2 * Real.pi * Complex.I * (𝔇 j).per (𝔇 j).σc s), fun i => ?_, ?_⟩
  · induction i using Fin.addCases with
    | left k =>
      simp only [h𝔇', Fin.append_left]
      refine ratDatum_afib fun h => ?_
      have := hcu k
      rw [h] at hbig
      linarith [hcuC k]
    | right j =>
      simp only [h𝔇', Fin.append_right]
      refine CubeDatum.susp_afib _ _ fun x hx h => ?_
      have := hcs j x hx
      rw [← h] at this
      linarith [hcsC j]
  · filter_upwards [ht, continuousAt_id.eventually_ne ht0'] with z hz hz0
    have hz0' : z ≠ 0 := hz0
    rw [hz, Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right, mul_add, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [rat_term hz0']; ring
    · exact Finset.sum_congr rfl fun j _ => by ring

/-! ### Continuation into the logarithmic coordinate of a chart -/

section Chart

variable {S : Set ℂ} {B : ℂ → (ℂ → ℂ) → Prop} {e : ℂ → ℂ} {c : ℝ} {t₀ : ℂ} {G : ℂ → ℂ}

theorem halfPlane_convex (c : ℝ) : Convex ℝ {w : ℂ | w.re < c} := convex_halfSpace_re_lt c

theorem halfPlane_open (c : ℝ) : IsOpen {w : ℂ | w.re < c} :=
  isOpen_lt Complex.continuous_re continuous_const

/-- The end germ of a continuation of `G` is a `B`-germ. -/
theorem end_mem (hB : BranchSys Sᶜ B) (hGa : AnalyticAt ℂ G t₀) (hGB : B t₀ G) {x : ℂ}
    (δ : Path t₀ x) (hδ : ∀ t, δ t ∉ S) {F : I → ℂ → ℂ} (hF : IsContinuation δ F)
    (hF0 : F 0 =ᶠ[𝓝 t₀] G) : B x (F 1) ∧ AnalyticAt ℂ (F 1) x := by
  obtain ⟨F', hF', hF'0, hF'B⟩ := hB.exists_continuation δ.continuous (fun t => hδ t)
    (by rw [δ.source]; exact hGa) (by rw [δ.source]; exact hGB)
  have h0 : F 0 =ᶠ[𝓝 (δ 0)] F' 0 := by rw [δ.source, hF'0]; exact hF0
  have h1 := hF.eventuallyEq δ.continuous hF' h0 1
  have hB1 := hB.congr (hF'B 1) h1.symm
  have ha := hF.analyticAt 1
  rw [δ.target] at hB1 ha
  exact ⟨hB1, ha⟩

/-- **The global function on a half plane** of the logarithmic coordinate. -/
theorem exists_u (hB : BranchSys Sᶜ B) (he : Differentiable ℂ e)
    (heS : ∀ w : ℂ, w.re < c → e w ∉ S) (hGa : AnalyticAt ℂ G t₀) (hGB : B t₀ G)
    {w₀ : ℂ} (hw₀ : w₀.re < c) (δ : Path t₀ (e w₀)) (hδ : ∀ t, δ t ∉ S) {F : I → ℂ → ℂ}
    (hF : IsContinuation δ F) (hF0 : F 0 =ᶠ[𝓝 t₀] G) :
    ∃ u : ℂ → ℂ, AnalyticOnNhd ℂ u {w | w.re < c} ∧ u =ᶠ[𝓝 w₀] (F 1 ∘ e) ∧
      ∀ (x : ℂ) (κ : Path w₀ x), (∀ t, κ t ∈ {w : ℂ | w.re < c}) → ∀ K : I → ℂ → ℂ,
        IsContinuation κ K → K 0 =ᶠ[𝓝 w₀] (F 1 ∘ e) → K 1 =ᶠ[𝓝 x] u := by
  obtain ⟨hB1, hFa1⟩ := end_mem hB hGa hGB δ hδ hF hF0
  have hcont : ContIn {w : ℂ | w.re < c} w₀ (F 1 ∘ e) := by
    intro x κ hκ
    set κ' : Path (e w₀) (e x) := κ.map he.continuous with hκ'
    obtain ⟨K, hK, hK0, -⟩ := hB.exists_continuation κ'.continuous
      (fun t => heS _ (hκ t)) (by rw [κ'.source]; exact hFa1) (by rw [κ'.source]; exact hB1)
    refine ⟨fun t => K t ∘ e, hK.pullbackMap he κ.continuous rfl, ?_⟩
    simp only [hK0]
    rfl
  obtain ⟨u, hu, hu0, hall⟩ := exists_global (halfPlane_convex c) (halfPlane_open c) hw₀ hcont
  exact ⟨u, hu, hu0, hall⟩

/-- **The branch along a point of the half plane**: continuing `G` along `δ` and then along the
image of a segment, the end germ is `u ∘ ℓ` for a local inverse `ℓ` of the chart. -/
theorem branch_along (hB : BranchSys Sᶜ B) (he : Differentiable ℂ e)
    (heS : ∀ w : ℂ, w.re < c → e w ∉ S) (hGa : AnalyticAt ℂ G t₀) (hGB : B t₀ G)
    {w₀ : ℂ} (hw₀ : w₀.re < c) (δ : Path t₀ (e w₀)) (hδ : ∀ t, δ t ∉ S) {F : I → ℂ → ℂ}
    (hF : IsContinuation δ F) (hF0 : F 0 =ᶠ[𝓝 t₀] G) {u : ℂ → ℂ}
    (hall : ∀ (x : ℂ) (κ : Path w₀ x), (∀ t, κ t ∈ {w : ℂ | w.re < c}) → ∀ K : I → ℂ → ℂ,
        IsContinuation κ K → K 0 =ᶠ[𝓝 w₀] (F 1 ∘ e) → K 1 =ᶠ[𝓝 x] u)
    {w₁ : ℂ} (hw₁ : w₁.re < c) {ℓ : ℂ → ℂ} (hℓc : ContinuousAt ℓ (e w₁)) (hℓw : ℓ (e w₁) = w₁)
    (hℓe : ∀ᶠ t in 𝓝 (e w₁), e (ℓ t) = t) :
    ∃ γ : Path t₀ (e w₁), (∀ τ, γ τ ∉ S) ∧ ∃ F' : I → ℂ → ℂ, IsContinuation γ F' ∧
      F' 0 =ᶠ[𝓝 t₀] G ∧ F' 1 =ᶠ[𝓝 (e w₁)] fun t => u (ℓ t) := by
  set κ : Path w₀ w₁ := seg w₀ w₁ with hκ
  have hκH : ∀ t, κ t ∈ {w : ℂ | w.re < c} := seg_mem (halfPlane_convex c) hw₀ hw₁
  set κ' : Path (e w₀) (e w₁) := κ.map he.continuous with hκ'
  set γ : Path t₀ (e w₁) := δ.trans κ' with hγ
  have hγS : ∀ τ, γ τ ∉ S := by
    intro τ
    rw [hγ, Path.trans_apply]
    split_ifs
    · exact hδ _
    · exact heS _ (hκH _)
  obtain ⟨F', hF', hF'0, -⟩ := hB.exists_continuation γ.continuous (fun t => hγS t)
    (by rw [γ.source]; exact hGa) (by rw [γ.source]; exact hGB)
  refine ⟨γ, hγS, F', hF', by rw [hF'0], ?_⟩
  have h1 : IsContinuation δ (F' ∘ half₁) :=
    (hF'.comp continuous_half₁).congr_path (trans_half₁ δ κ')
  have h2 : IsContinuation κ' (F' ∘ half₂) :=
    (hF'.comp continuous_half₂).congr_path (trans_half₂ δ κ')
  have hst : (F' ∘ half₁) 0 =ᶠ[𝓝 (δ 0)] F 0 := by
    simp only [Function.comp_apply, half₁_zero, hF'0, δ.source]
    exact hF0.symm
  have hend := h1.eventuallyEq δ.continuous hF hst 1
  rw [δ.target] at hend
  have h2' : IsContinuation κ (fun t => (F' ∘ half₂) t ∘ e) :=
    h2.pullbackMap he κ.continuous rfl
  have hstart : (fun t => (F' ∘ half₂) t ∘ e) 0 =ᶠ[𝓝 w₀] (F 1 ∘ e) := by
    simp only [Function.comp_apply, half₂_zero] at hend ⊢
    exact hend.comp_tendsto (he.continuous.tendsto w₀)
  have hfin := hall w₁ κ hκH _ h2' hstart
  simp only [Function.comp_apply, half₂_one] at hfin
  have hl : Tendsto ℓ (𝓝 (e w₁)) (𝓝 w₁) := by
    have := hℓc.tendsto; rwa [hℓw] at this
  filter_upwards [hℓe, hl.eventually hfin] with t h1 h2
  simp only [Function.comp_apply] at h2
  rw [h1] at h2
  exact h2

end Chart

/-! ### From Corollary rays(1) to Nilsson functions -/

theorem convExp_mul_lin {P : ℝ → ℂ} {e : ℕ} {k₀ : ℤ} {J : ℕ} {g : ℕ → ℂ → ℂ}
    (hP : ConvExp P e k₀ J g) (α ξ : ℂ) :
    ConvExp (fun r => (α + ξ * r) * P r) e k₀ J (fun j x => (α + ξ * x ^ e) * g j x) where
  pos := hP.pos
  an j := (analyticAt_const.add (analyticAt_const.mul (analyticAt_id.pow e))).mul (hP.an j)
  eq := by
    filter_upwards [hP.eq, self_mem_nhdsWithin] with r hr (hr0 : 0 < r)
    have hpow : (((r ^ ((1 : ℝ) / (e : ℝ)) : ℝ) : ℂ)) ^ e = (r : ℂ) := by
      rw [← Complex.ofReal_pow, ← Real.rpow_natCast, ← Real.rpow_mul hr0.le,
        one_div_mul_cancel (by exact_mod_cast hP.pos.ne' : (e : ℝ) ≠ 0), Real.rpow_one]
    rw [hr, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hpow]; ring

theorem nils_from_InI {n : ℕ} {u : ℂ → ℂ} {c : ℝ} (hu : AnalyticOnNhd ℂ u {w | w.re < c})
    (a α ξ : ℂ) {β : ℝ → ℂ} {η : ℝ} (hη : 0 < η) (hβ : InI n β)
    (hβc : ContinuousOn β (Ioo 0 η))
    (hrel : ∀ᶠ r in 𝓝[>] (0 : ℝ), u (wc a r) = (α + ξ * r) * β r) : Nils u := by
  obtain ⟨e, k₀, J, g, hconv, -⟩ := coeff_of_inI hβ hη hβc
  exact nils_of_curve hu a (convExp_mul_lin hconv α ξ) hrel

theorem wc_exp {a : ℂ} {r : ℝ} (hr : 0 < r) (h : ‖a‖ * r < 1 / 2) :
    cexp (wc a r) = (r : ℂ) / (1 - a * r) :=
  Complex.exp_log (div_ne_zero (Complex.ofReal_ne_zero.2 hr.ne') (one_sub_ne h hr.le))

theorem continuousAt_wc {a : ℂ} {r : ℝ} (hr : 0 < r) (h : ‖a‖ * r < 1 / 2) :
    ContinuousAt (wc a) r := by
  have hs := wc_mem_slit h hr
  have hne := one_sub_ne h hr.le
  have hc1 : ContinuousAt (fun r : ℝ => (r : ℂ) / (1 - a * r)) r :=
    (Complex.continuous_ofReal.continuousAt).div
      (continuousAt_const.sub (continuousAt_const.mul Complex.continuous_ofReal.continuousAt)) hne
  exact ContinuousAt.comp (f := fun r : ℝ => (r : ℂ) / (1 - a * r)) (continuousAt_clog hs) hc1

theorem eventually_wc (a : ℂ) (c : ℝ) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ‖a‖ * r < 1 / 2 ∧ (wc a r).re < c := by
  have hδ : 0 < min (1 / (2 * (‖a‖ + 1))) (Real.exp c / 2) :=
    lt_min (by positivity) (by positivity)
  filter_upwards [Ioo_mem_nhdsGT hδ] with r hr3
  obtain ⟨hr, hrδ⟩ := hr3
  have hra : r < 1 / (2 * (‖a‖ + 1)) := lt_of_lt_of_le hrδ (min_le_left _ _)
  have hrc : r < Real.exp c / 2 := lt_of_lt_of_le hrδ (min_le_right _ _)
  have ha : ‖a‖ * r < 1 / 2 := by
    calc ‖a‖ * r ≤ ‖a‖ * (1 / (2 * (‖a‖ + 1))) := mul_le_mul_of_nonneg_left hra.le (norm_nonneg _)
      _ < 1 / 2 := by
        rw [mul_one_div, div_lt_iff₀ (by positivity)]; nlinarith [norm_nonneg a]
  have h1 := one_sub_ne ha hr.le
  refine ⟨ha, ?_⟩
  have hz0 : (r : ℂ) / (1 - a * r) ≠ 0 := div_ne_zero (Complex.ofReal_ne_zero.2 hr.ne') h1
  rw [wc, Complex.log_re]
  have hlow : 1 / 2 < ‖1 - a * (r : ℂ)‖ :=
    lt_of_lt_of_le (re_one_sub_pos ha hr.le) (Complex.re_le_norm _)
  have hnz : ‖(r : ℂ) / (1 - a * r)‖ < Real.exp c := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hr.le, div_lt_iff₀ (by linarith)]
    nlinarith
  exact (Real.log_lt_iff_lt_exp (norm_pos_iff.2 hz0)).2 hnz

theorem qbar_of_alg {x : ℂ} (h : IsAlgebraic ℚ x) : x ∈ KZ.Qbar := mem_algebraicClosure_iff.mpr h

/-! ### Lemma mg(1) at the punctures and at infinity -/

section Mg

variable {n : ℕ} {M : ℕ → ℂ} {S : Set ℂ} {B : ℂ → (ℂ → ℂ) → Prop} {ρ : ℝ} {t₀ : ℂ}

/-- **Lemma mg(1) at a finite puncture.** -/
theorem nilsAt_chartAt (hM : HasPres n M) (hS : S.Finite) (hB : BranchSys Sᶜ B)
    (hρ : 0 < ρ) (hG : ∀ t : ℂ, ‖t‖ < ρ → HasSum (fun m => M m * t ^ m) (∑' m, M m * t ^ m))
    (ht₀ρ : ‖t₀‖ < ρ) (hGB : B t₀ (fun z => ∑' m, M m * z ^ m))
    {p : ℂ} (hp : p ∈ S) (hpa : IsAlgebraic ℚ p) (hpt : p ≠ 0 → ‖t₀‖ < ‖p‖)
    (φ : O S t₀) (hφ : rep φ =ᶠ[𝓝 t₀] fun z => ∑' m, M m * z ^ m) :
    NilsAt φ (chartAt p) := by
  set G : ℂ → ℂ := fun z => ∑' m, M m * z ^ m with hGdef
  have hGa : AnalyticAt ℂ G t₀ := chk_analytic hρ hG t₀ (mem_ball_zero_iff.2 ht₀ρ)
  obtain ⟨c, hc⟩ := chartAt_avoid hS p
  refine ⟨c, hc, fun w₀ hw₀ δ hδ F hF hF0 => ?_⟩
  have hF0' : F 0 =ᶠ[𝓝 t₀] G := hF0.trans hφ
  obtain ⟨u, hu, hu0, hall⟩ :=
    exists_u hB (differentiable_chartAt p) hc hGa hGB hw₀ δ hδ hF hF0'
  refine ⟨u, ?_, hu, hu0.symm⟩
  set a : ℂ := p⁻¹ with ha
  obtain ⟨η, hη, hηs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (eventually_wc a c)
  have hη0 : (0 : ℝ) < η := hη
  set t₁ : ℝ := η / 2 with ht₁def
  have ht₁ : 0 < t₁ := by positivity
  have hcur : ∀ x : ℝ, 0 < x → x ≤ t₁ → ‖a‖ * x < 1 / 2 ∧ (wc a x).re < c := fun x hx hx' =>
    hηs ⟨hx, by linarith⟩
  set ℓ : ℂ → ℂ := fun t => Complex.log (t - p) with hℓ
  have hpt_eq : ∀ x : ℝ, 0 < x → ‖a‖ * x < 1 / 2 →
      chartAt p (wc a x) - p = (x : ℂ) / (1 - a * x) := by
    intro x hx h; simp only [ThmE.Analytic.chartAt, add_sub_cancel_left]; exact wc_exp hx h
  have hℓw : ∀ x : ℝ, 0 < x → ‖a‖ * x < 1 / 2 → ℓ (chartAt p (wc a x)) = wc a x := by
    intro x hx h; simp only [hℓ]; rw [hpt_eq x hx h]; rfl
  have hℓA : ∀ x : ℝ, 0 < x → ‖a‖ * x < 1 / 2 → AnalyticAt ℂ ℓ (chartAt p (wc a x)) := by
    intro x hx h
    have hs : chartAt p (wc a x) - p ∈ slitPlane := by
      rw [hpt_eq x hx h]; exact wc_mem_slit h hx
    exact (analyticAt_id.sub analyticAt_const).clog hs
  have hℓe : ∀ x : ℝ, 0 < x → ‖a‖ * x < 1 / 2 →
      ∀ᶠ t in 𝓝 (chartAt p (wc a x)), chartAt p (ℓ t) = t := by
    intro x hx h
    have hne : chartAt p (wc a x) ≠ p := by
      intro he
      have := hpt_eq x hx h
      rw [he, sub_self] at this
      exact div_ne_zero (Complex.ofReal_ne_zero.2 hx.ne') (one_sub_ne h hx.le) this.symm
    filter_upwards [continuousAt_id.eventually_ne hne] with t ht
    have ht' : t ≠ p := ht
    simp only [hℓ, ThmE.Analytic.chartAt]
    rw [Complex.exp_log (sub_ne_zero.2 ht')]; ring
  obtain ⟨h1a, h1c⟩ := hcur t₁ ht₁ le_rfl
  obtain ⟨γ, hγS, F', hF', hF'0, hF'1⟩ := branch_along hB (differentiable_chartAt p) hc hGa hGB
    hw₀ δ hδ hF hF0' hall h1c (hℓA t₁ ht₁ h1a).continuousAt (hℓw t₁ ht₁ h1a) (hℓe t₁ ht₁ h1a)
  have huc : ∀ x : ℝ, 0 < x → x ≤ t₁ →
      AnalyticAt ℂ (fun t => u (ℓ t)) (chartAt p (wc a x)) := by
    intro x hx hx'
    obtain ⟨h1, h2⟩ := hcur x hx hx'
    have : AnalyticAt ℂ u (ℓ (chartAt p (wc a x))) := by rw [hℓw x hx h1]; exact hu _ h2
    exact this.comp (hℓA x hx h1)
  have hcontU : ContinuousOn (fun r : ℝ => u (wc a r)) (Ioo 0 t₁) := by
    intro x hx
    obtain ⟨h1, h2⟩ := hcur x hx.1 hx.2.le
    exact ((hu _ h2).continuousAt.comp (continuousAt_wc hx.1 h1)).continuousWithinAt
  have hpoint : ∀ x : ℝ, 0 < x → ‖a‖ * x < 1 / 2 →
      chartAt p (wc a x) = p + (x : ℂ) / (1 - a * x) := fun x hx h =>
    (eq_add_of_sub_eq' (hpt_eq x hx h))
  have hevr : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r ∧ r < t₁ := Ioo_mem_nhdsGT ht₁
  by_cases hp0 : p = 0
  · -- the puncture `0`: the ray `t = r`
    have ha0 : a = 0 := by rw [ha, hp0, inv_zero]
    have hpt1 : ∀ x : ℝ, 0 < x → x ≤ t₁ → chartAt p (wc a x) = 1 * (x : ℂ) := by
      intro x hx hx'
      rw [hpoint x hx (hcur x hx hx').1, hp0, ha0]; simp
    have hOne : OneOfRay M 1 (fun r => u (wc a r)) := by
      refine ⟨G, ρ, t₀, t₁, γ, F', fun t => u (ℓ t), hG, ht₀ρ, ht₁, γ.continuous, γ.source,
        by rw [γ.target, hpt1 t₁ ht₁ le_rfl], hF', hF'0, fun x hx hx' => ?_, ?_, ?_⟩
      · rw [← hpt1 x hx hx']; exact huc x hx hx'
      · rw [← hpt1 t₁ ht₁ le_rfl]; exact hF'1.symm
      · filter_upwards [hevr] with r hr
        rw [← hpt1 r hr.1 hr.2.le, hℓw r hr.1 (hcur r hr.1 hr.2.le).1]
    have hI := rays1_ray hM (qbar_of_alg isAlgebraic_one) one_ne_zero hOne
    exact nils_from_InI hu a 1 0 ht₁ hI hcontU (Eventually.of_forall fun r => by ring)
  · -- the puncture `p = 1/a`: the ray `s = a - a² r`
    have ha0 : a ≠ 0 := inv_ne_zero hp0
    set ξ : ℂ := -(a ^ 2) with hξ
    have hξ0 : ξ ≠ 0 := neg_ne_zero.2 (pow_ne_zero 2 ha0)
    have hsne : ∀ x : ℝ, 0 < x → ‖a‖ * x < 1 / 2 → a + ξ * x ≠ 0 := by
      intro x hx h
      have : a + ξ * x = a * (1 - a * x) := by rw [hξ]; ring
      rw [this]; exact mul_ne_zero ha0 (one_sub_ne h hx.le)
    have hpt1 : ∀ x : ℝ, 0 < x → x ≤ t₁ → chartAt p (wc a x) = (a + ξ * x)⁻¹ := by
      intro x hx hx'
      have h := (hcur x hx hx').1
      rw [hpoint x hx h]
      have h1 := one_sub_ne h hx.le
      have hp : p = a⁻¹ := by rw [ha, inv_inv]
      have key : (a + ξ * x) * (p + x / (1 - a * x)) = 1 := by
        have e1 : (a + ξ * x) * (p + x / (1 - a * x)) =
            (1 - a * x) * (a * p) + a * x * ((1 - a * x) * (1 - a * x)⁻¹) := by
          rw [hξ, div_eq_mul_inv]; ring
        rw [e1, mul_inv_cancel₀ h1, hp, mul_inv_cancel₀ ha0]; ring
      exact eq_inv_of_mul_eq_one_right key
    have hat : ‖a * t₀‖ < 1 := by
      have hpn : 0 < ‖p‖ := norm_pos_iff.2 hp0
      rw [norm_mul, ha, norm_inv, inv_mul_lt_iff₀ hpn, mul_one]
      exact hpt hp0
    have hOne : OneOfAff M a ξ (fun r => (a + ξ * r)⁻¹ * u (wc a r)) := by
      refine ⟨G, ρ, t₀, t₁, γ, F', fun t => u (ℓ t), hG, ht₀ρ, hat, ht₁, γ.continuous,
        γ.source, by rw [γ.target, hpt1 t₁ ht₁ le_rfl], fun τ hτ => ?_, hF', hF'0,
        fun x hx hx' => ⟨hsne x hx (hcur x hx hx').1, ?_⟩, ?_, ?_⟩
      · apply hγS τ
        have : γ τ = a⁻¹ := eq_inv_of_mul_eq_one_right hτ
        rw [this, ha, inv_inv]; exact hp
      · rw [← hpt1 x hx hx']; exact huc x hx hx'
      · rw [← hpt1 t₁ ht₁ le_rfl]; exact hF'1.symm
      · filter_upwards [hevr] with r hr
        rw [← hpt1 r hr.1 hr.2.le, hℓw r hr.1 (hcur r hr.1 hr.2.le).1]
    have haq : a ∈ KZ.Qbar := qbar_of_alg hpa.inv
    have hξq : ξ ∈ KZ.Qbar := by
      rw [hξ]; exact neg_mem (pow_mem haq 2)
    have hI := rays1_aff hM haq hξq hξ0 hOne
    have hβc : ContinuousOn (fun r : ℝ => (a + ξ * r)⁻¹ * u (wc a r)) (Ioo 0 t₁) := by
      intro x hx
      have h := (hcur x hx.1 hx.2.le).1
      refine ContinuousWithinAt.mul ?_ (hcontU x hx)
      exact ((continuousAt_const.add (continuousAt_const.mul
        Complex.continuous_ofReal.continuousAt)).inv₀ (hsne x hx.1 h)).continuousWithinAt
    refine nils_from_InI hu a a ξ ht₁ hI hβc ?_
    filter_upwards [hevr] with r hr
    rw [← mul_assoc, mul_inv_cancel₀ (hsne r hr.1 (hcur r hr.1 hr.2.le).1), one_mul]

/-- **Lemma mg(1) at infinity.** -/
theorem nilsAt_chartInf (hM : HasPres n M) (hS : S.Finite) (hB : BranchSys Sᶜ B)
    (hρ : 0 < ρ) (hG : ∀ t : ℂ, ‖t‖ < ρ → HasSum (fun m => M m * t ^ m) (∑' m, M m * t ^ m))
    (ht₀ρ : ‖t₀‖ < ρ) (hGB : B t₀ (fun z => ∑' m, M m * z ^ m))
    (φ : O S t₀) (hφ : rep φ =ᶠ[𝓝 t₀] fun z => ∑' m, M m * z ^ m) :
    NilsAt φ chartInf := by
  set G : ℂ → ℂ := fun z => ∑' m, M m * z ^ m with hGdef
  have hGa : AnalyticAt ℂ G t₀ := chk_analytic hρ hG t₀ (mem_ball_zero_iff.2 ht₀ρ)
  obtain ⟨c, hc⟩ := chartInf_avoid hS
  refine ⟨c, hc, fun w₀ hw₀ δ hδ F hF hF0 => ?_⟩
  have hF0' : F 0 =ᶠ[𝓝 t₀] G := hF0.trans hφ
  obtain ⟨u, hu, hu0, hall⟩ := exists_u hB differentiable_chartInf hc hGa hGB hw₀ δ hδ hF hF0'
  refine ⟨u, ?_, hu, hu0.symm⟩
  obtain ⟨η, hη, hηs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (eventually_wc 0 c)
  have hη0 : (0 : ℝ) < η := hη
  set t₁ : ℝ := η / 2 with ht₁def
  have ht₁ : 0 < t₁ := by positivity
  have hcur : ∀ x : ℝ, 0 < x → x ≤ t₁ → ‖(0 : ℂ)‖ * x < 1 / 2 ∧ (wc 0 x).re < c :=
    fun x hx hx' => hηs ⟨hx, by linarith⟩
  have h0 : ∀ x : ℝ, ‖(0 : ℂ)‖ * x < 1 / 2 := fun x => by simp
  set ℓ : ℂ → ℂ := fun t => Complex.log t⁻¹ with hℓ
  have hexp : ∀ x : ℝ, 0 < x → cexp (wc 0 x) = x := fun x hx => by
    rw [wc_exp hx (h0 x)]; simp
  have hpt1 : ∀ x : ℝ, 0 < x → chartInf (wc 0 x) = ((0 : ℂ) + 1 * x)⁻¹ := by
    intro x hx; simp only [chartInf]; rw [hexp x hx]; simp
  have hℓw : ∀ x : ℝ, 0 < x → ℓ (chartInf (wc 0 x)) = wc 0 x := by
    intro x hx; simp only [hℓ, chartInf, inv_inv]; rw [wc_exp hx (h0 x)]; rfl
  have hne : ∀ x : ℝ, 0 < x → chartInf (wc 0 x) ≠ 0 := fun x hx => by
    simp only [chartInf]; exact inv_ne_zero (Complex.exp_ne_zero _)
  have hℓA : ∀ x : ℝ, 0 < x → AnalyticAt ℂ ℓ (chartInf (wc 0 x)) := by
    intro x hx
    have hs : (chartInf (wc 0 x))⁻¹ ∈ slitPlane := by
      simp only [chartInf, inv_inv]; rw [wc_exp hx (h0 x)]; exact wc_mem_slit (h0 x) hx
    exact (analyticAt_inv (hne x hx)).clog hs
  have hℓe : ∀ x : ℝ, 0 < x → ∀ᶠ t in 𝓝 (chartInf (wc 0 x)), chartInf (ℓ t) = t := by
    intro x hx
    filter_upwards [continuousAt_id.eventually_ne (hne x hx)] with t ht
    have ht' : t ≠ 0 := ht
    simp only [hℓ, chartInf]
    rw [Complex.exp_log (inv_ne_zero ht'), inv_inv]
  obtain ⟨-, h1c⟩ := hcur t₁ ht₁ le_rfl
  obtain ⟨γ, hγS, F', hF', hF'0, hF'1⟩ := branch_along hB differentiable_chartInf hc hGa hGB
    hw₀ δ hδ hF hF0' hall h1c (hℓA t₁ ht₁).continuousAt (hℓw t₁ ht₁) (hℓe t₁ ht₁)
  have huc : ∀ x : ℝ, 0 < x → x ≤ t₁ →
      AnalyticAt ℂ (fun t => u (ℓ t)) (chartInf (wc 0 x)) := by
    intro x hx hx'
    have : AnalyticAt ℂ u (ℓ (chartInf (wc 0 x))) := by
      rw [hℓw x hx]; exact hu _ (hcur x hx hx').2
    exact this.comp (hℓA x hx)
  have hcontU : ContinuousOn (fun r : ℝ => u (wc 0 r)) (Ioo 0 t₁) := by
    intro x hx
    exact ((hu _ (hcur x hx.1 hx.2.le).2).continuousAt.comp
      (continuousAt_wc hx.1 (h0 x))).continuousWithinAt
  have hevr : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r ∧ r < t₁ := Ioo_mem_nhdsGT ht₁
  have hsne : ∀ x : ℝ, 0 < x → (0 : ℂ) + 1 * x ≠ 0 := fun x hx => by
    simpa using Complex.ofReal_ne_zero.2 hx.ne'
  have hOne : OneOfAff M 0 1 (fun r => ((0 : ℂ) + 1 * r)⁻¹ * u (wc 0 r)) := by
    refine ⟨G, ρ, t₀, t₁, γ, F', fun t => u (ℓ t), hG, ht₀ρ, by simp, ht₁, γ.continuous,
      γ.source, by rw [γ.target, hpt1 t₁ ht₁], fun τ => by simp, hF', hF'0,
      fun x hx hx' => ⟨hsne x hx, ?_⟩, ?_, ?_⟩
    · rw [← hpt1 x hx]; exact huc x hx hx'
    · rw [← hpt1 t₁ ht₁]; exact hF'1.symm
    · filter_upwards [hevr] with r hr
      rw [← hpt1 r hr.1, hℓw r hr.1]
  have hI := rays1_aff hM (qbar_of_alg isAlgebraic_zero) (qbar_of_alg isAlgebraic_one)
    one_ne_zero hOne
  have hβc : ContinuousOn (fun r : ℝ => ((0 : ℂ) + 1 * r)⁻¹ * u (wc 0 r)) (Ioo 0 t₁) := by
    intro x hx
    refine ContinuousWithinAt.mul ?_ (hcontU x hx)
    exact ((continuousAt_const.add (continuousAt_const.mul
      Complex.continuous_ofReal.continuousAt)).inv₀ (hsne x hx.1)).continuousWithinAt
  refine nils_from_InI hu 0 0 1 ht₁ hI hβc ?_
  filter_upwards [hevr] with r hr
  rw [← mul_assoc, mul_inv_cancel₀ (hsne r hr.1), one_mul]

end Mg

/-- **Lemma mg(1).** For a presentation of dimension at most `n`, there are a finite set `S` of
algebraic numbers containing `0` and `ρ₀ > 0` such that the moment series converges on the disc
of radius `ρ₀`, and for every base point `0 < |t₀| < ρ₀` the germ of its sum lies in the Nilsson
ring: it continues along every path avoiding `S`, and every continuation is of Nilsson class at
every point of `S` and at `∞`. -/
theorem mg1 {n : ℕ} {M : ℕ → ℂ} (hM : HasPres n M) :
    ∃ (S : Set ℂ) (hS : S.Finite) (ρ₀ : ℝ), (0 : ℂ) ∈ S ∧ (∀ p ∈ S, IsAlgebraic ℚ p) ∧
      0 < ρ₀ ∧ (∀ t : ℂ, ‖t‖ < ρ₀ → HasSum (fun m => M m * t ^ m) (∑' m, M m * t ^ m)) ∧
      ∀ t₀ : ℂ, t₀ ≠ 0 → ‖t₀‖ < ρ₀ → t₀ ∉ S ∧
        ∃ φ : NR t₀ hS, rep (φ : O S t₀) =ᶠ[𝓝 t₀] fun z => ∑' m, M m * z ^ m := by
  obtain ⟨S, B, hS, h0S, hSa, hB, hseed⟩ := pres_branch hM
  obtain ⟨ρ, hρ, hG⟩ := pres_hasSum hM
  obtain ⟨ε, hε, hεs⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 hseed)
  have hcl : IsClosed (S \ {0}) := (hS.subset Set.sdiff_subset).isClosed
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hcl.isOpen_compl 0 (by simp)
  have hfar : ∀ p ∈ S, p ≠ 0 → r ≤ ‖p‖ := by
    intro p hp hp0
    by_contra hlt
    push Not at hlt
    exact hball (by simpa [mem_ball, dist_zero_right] using hlt) ⟨hp, hp0⟩
  refine ⟨S, hS, min (min ρ ε) r, h0S, hSa, lt_min (lt_min hρ hε) hr,
    fun t ht => hG t (lt_of_lt_of_le ht ((min_le_left _ _).trans (min_le_left _ _))), ?_⟩
  intro t₀ ht₀ ht₀ρ
  have h1 : ‖t₀‖ < ρ := lt_of_lt_of_le ht₀ρ ((min_le_left _ _).trans (min_le_left _ _))
  have h2 : ‖t₀‖ < ε := lt_of_lt_of_le ht₀ρ ((min_le_left _ _).trans (min_le_right _ _))
  have h3 : ‖t₀‖ < r := lt_of_lt_of_le ht₀ρ (min_le_right _ _)
  have hnS : t₀ ∉ S := fun h => absurd (hfar t₀ h ht₀) (not_le.2 h3)
  refine ⟨hnS, ?_⟩
  set G : ℂ → ℂ := fun z => ∑' m, M m * z ^ m with hGdef
  have hGB : B t₀ G := hεs (by simpa [dist_zero_right] using h2) ht₀
  have hGa : AnalyticAt ℂ G t₀ := chk_analytic hρ hG t₀ (mem_ball_zero_iff.2 h1)
  have hcont : Cont S t₀ G := by
    refine ⟨hGa, fun x δ hδ => ?_⟩
    obtain ⟨F, hF, hF0, -⟩ := hB.exists_continuation δ.continuous (fun t => hδ t)
      (by rw [δ.source]; exact hGa) (by rw [δ.source]; exact hGB)
    exact ⟨F, hF, by rw [hF0]⟩
  let φ₀ : O S t₀ := ⟨(G : Germ (𝓝 t₀) ℂ), G, hcont, rfl⟩
  have hrep : rep φ₀ =ᶠ[𝓝 t₀] G := Germ.coe_eq.1 (rep_coe φ₀)
  have hN : NilsCond S φ₀ :=
    ⟨fun p hp => nilsAt_chartAt hM hS hB hρ hG h1 hGB hp (hSa p hp)
      (fun hp0 => lt_of_lt_of_le h3 (hfar p hp hp0)) φ₀ hrep,
    nilsAt_chartInf hM hS hB hρ hG h1 hGB φ₀ hrep⟩
  exact ⟨⟨φ₀, hN⟩, hrep⟩

end SemialgMoments.MG
