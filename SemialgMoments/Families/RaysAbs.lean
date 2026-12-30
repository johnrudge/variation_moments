module

public import SemialgMoments.Families.RaysN1
public import SemialgMoments.Families.LiftProof
public import SemialgMoments.Families.TubeFinal

/-!
# Corollary `rays`(2) on the ray `s = r` for an abstract Cauchy-type transform

A copy of `RaysN2.raysHyp_all` in which the Cauchy transform `C ∫ dμ/(s - f₀)` is replaced by any
`H` analytic off the real axis whose expansion at infinity is the moment series. This is used for
arbitrary complex measures (`ThmCW`). The original header follows.

**`raysHyp_all n : RaysHyp n`**, unconditionally.  For a semialgebraic pair with all terms of
dimension `≤ n` whose moments are those of `C · (f₀)_* μ` (`f₀ > 0` a.e., bounded), the Cauchy
transform `H(s) = C ∫ dμ/(s - f₀)` continues across an interval `(0, ε)` from above and from below,
and `(H⁻ - H⁺)/(2πi) ∈ ℐ_{n-1}` (and `H⁺ = H⁻` on `(0, ε)` if `n = 0`).

Route, in the variable `t = 1/s`: by Lemma lift (`LiftProof.liftHyp`) the moment series is, near
`0`, a branch of the local system `tB` (period germs `Bper` of finitely many cube data plus a
rational function).  `t⁻¹ H(1/t)` is analytic off the real axis and equals the moment series near
`0`, so its germs on each half-plane minus a finite set lie in `tB` (`BranchSys.propagate`,
`isPreconnected_half_diff`).  At a point `1/x`, `x ∈ (0, ε)`, the system gives continuations from
both half-planes (`local_cont`); their difference is a sum of fibre-period germs by the Leray
residue formula (`tB_diff`, `TubeOps.lerayHyp`).  Back in `s` (`inv_local`), the local
continuations are patched along `(0, ε)` (`exists_patch`), and the jump is in `2πi ℐ_{n-1}` by the
transport lemma on the ray `s = r` (`transport0`).
-/

@[expose] public section
noncomputable section

open Complex Filter Topology Set Metric Polynomial MeasureTheory Problem26

namespace SemialgMoments.ArithVar.VarN

open CubeDatum

/-- **Corollary `rays`(2) on the ray `s = r`, for an abstract `H`.** If `H` is analytic off the
real axis and `t⁻¹ H(1/t)` is the moment series of a presentation of dimension `≤ n` near `0`, then
`H` continues across some `(0, ε)` from above and below, with jump in `ℐ_{n-1}`. -/
theorem raysAbs (n : ℕ) (P : SemialgPair) (hN : ∀ i, P.N i ≤ n) (H : ℂ → ℂ)
    (hHa : ∀ s : ℂ, s.im ≠ 0 → AnalyticAt ℂ H s) {ρ0 : ℝ} (hρ0p : 0 < ρ0)
    (hser0 : ∀ t : ℂ, ‖t‖ < ρ0 → t.im ≠ 0 → BranchClaim.seriesSum P.moment t = t⁻¹ * H t⁻¹) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ (U : Set ℂ) (Hp Hm : ℂ → ℂ), IsOpen U ∧
      (∀ x ∈ Ioo 0 ε, (x : ℂ) ∈ U) ∧ ContinuousOn Hp U ∧ ContinuousOn Hm U ∧
      (∀ s ∈ U, 0 < s.im → Hp s = H s) ∧ (∀ s ∈ U, s.im < 0 → Hm s = H s) ∧
      (n = 0 → ∀ x ∈ Ioo 0 ε, Hp x = Hm x) ∧ (∀ q, n = q + 1 → InI q (jumpDens Hp Hm)) := by
  set Gi : ℂ → ℂ := fun t => t⁻¹ * H t⁻¹ with hGi
  have hGa : ∀ t : ℂ, t.im ≠ 0 → AnalyticAt ℂ Gi t := fun t ht => by
    have ht0 : t ≠ 0 := fun h => by rw [h, Complex.zero_im] at ht; exact ht rfl
    have hi : (t⁻¹).im ≠ 0 := by
      rw [Complex.inv_im]
      exact div_ne_zero (neg_ne_zero.2 ht) (Complex.normSq_pos.2 ht0).ne'
    exact (analyticAt_inv ht0).mul ((hHa _ hi).comp (analyticAt_inv ht0))
  have hser : ∀ t : ℂ, ‖t‖ < ρ0 → t.im ≠ 0 → BranchClaim.seriesSum P.moment t = Gi t := hser0
  -- Lemma lift and the local systems
  obtain ⟨J, 𝔇, Pn, Pd, hPd, hdim, halg, hserL⟩ :=
    LiftProof.liftHyp n P.moment ⟨P, hN, fun m => rfl⟩
  have hLoc := fun j => locSysHyp_of_ctrlLift (WKOS.ctrlLiftHyp (𝔇 j))
  choose E₁ hE₁ hB₁ using hLoc
  have hLer := fun j => TubeOps.lerayHyp (𝔇 j)
  choose E₂ hE₂ hLe using hLer
  haveI : ∀ j, (𝔇 j).CoeffK ∅ := fun j => (halg j).coeffK
  obtain ⟨ET, hET, hTr⟩ := transport0 (kp := ∅) 𝔇 hdim
  set R : ℂ → ℂ := fun z => Pn.eval z / Pd.eval z with hRdef
  set Ω : Set ℂ := {t | t ≠ 0 ∧ Pd.eval t ≠ 0 ∧ ∀ j, t⁻¹ ∉ E₁ j ∪ E₂ j} with hΩ
  have hroots : {t : ℂ | Pd.eval t = 0}.Finite := Polynomial.finite_setOfPred_isRoot hPd
  have hfin : Ωᶜ.Finite := by
    refine (((finite_singleton (0 : ℂ)).union hroots).union
      (finite_iUnion fun j => finite_inv_preimage ((hE₁ j).union (hE₂ j)))).subset ?_
    intro t ht
    simp only [hΩ, mem_compl_iff, mem_ofPred_eq, not_and_or, not_not, not_forall] at ht
    rcases ht with h | h | ⟨j, h⟩
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr (mem_iUnion.2 ⟨j, h⟩)
  have hΩo : IsOpen Ω := isOpen_of_finite_compl hfin
  have hR : ∀ z, z ∈ Ω → AnalyticAt ℂ R z := fun z hz =>
    (Polynomial.differentiable Pn).analyticAt z |>.div
      ((Polynomial.differentiable Pd).analyticAt z) hz.2.1
  have hBt : BranchSys Ω (tB 𝔇 R) :=
    tB_branchSys (E := fun j => E₁ j ∪ E₂ j)
      (fun j => (hB₁ j).mono (compl_subset_compl.2 subset_union_left)) hR hΩo
      fun t ht => ⟨ht.1, ht.2.2⟩
  -- the seed near `t = 0`
  have hfar := fun j => bper_σc_far (𝔇 j)
  choose K hK using hfar
  have hseed : ∀ᶠ t in 𝓝[≠] (0 : ℂ), tB 𝔇 R t fun t => ∑' m, P.moment m * t ^ m := by
    set K' : ℝ := ∑ j, |K j| + 1 with hK'
    have hK'p : 0 < K' := by positivity
    have hKj : ∀ j, K j < K' := fun j => by
      have : |K j| ≤ ∑ j, |K j| :=
        Finset.single_le_sum (f := fun j => |K j|) (fun j _ => abs_nonneg _) (Finset.mem_univ j)
      linarith [le_abs_self (K j)]
    have hsmall : ∀ᶠ t in 𝓝[≠] (0 : ℂ), ‖t‖ < K'⁻¹ := nhdsWithin_le_nhds
      (continuous_norm.continuousAt.eventually_lt continuousAt_const (by simpa using hK'p))
    filter_upwards [eventually_nhdsNE_germ hserL, hsmall, self_mem_nhdsWithin] with t ht hts ht0
    refine ⟨fun j => (𝔇 j).per (𝔇 j).σc, fun j => hK j _ ?_, ht⟩
    have ht0' : t ≠ 0 := ht0
    have hnt : 0 < ‖t‖ := norm_pos_iff.2 ht0'
    rw [norm_inv]
    calc K j < K' := hKj j
      _ = (K'⁻¹)⁻¹ := (inv_inv K').symm
      _ < ‖t‖⁻¹ := (inv_lt_inv₀ (inv_pos.2 hK'p) hnt).2 hts
  have hdiff : ∀ s ∈ Ω, ∀ f g : ℂ → ℂ, tB 𝔇 R s f → tB 𝔇 R s g → tA 𝔇 s fun z => f z - g z :=
    fun s hs f g hf hg => tB_diff (E := fun j => E₁ j ∪ E₂ j)
      (fun j s' hs' => hLe j s' fun h => hs' (Or.inr h)) hs.1 hs.2.2 hf hg
  -- the germs of `Gi` on the two half-planes
  have hhalf : ∀ ς : ℝ, (ς = 1 ∨ ς = -1) → ∀ t ∈ Ω, 0 < ς * t.im → tB 𝔇 R t Gi := by
    intro ς hς
    have hς2 : ς * ς = 1 := by rcases hς with rfl | rfl <;> norm_num
    have hς1 : |ς| = 1 := by rcases hς with rfl | rfl <;> norm_num
    have hς0 : ς ≠ 0 := by rcases hς with rfl | rfl <;> norm_num
    set V : Set ℂ := {t : ℂ | 0 < ς * t.im} \ Ωᶜ with hV
    have hVo : IsOpen V := (isOpen_half ς).sdiff hfin.isClosed
    have hVc : IsPreconnected V := isPreconnected_half_diff hς hfin
    have hVΩ : V ⊆ Ω := fun t ht => not_not.1 ht.2
    have hf : AnalyticOnNhd ℂ Gi V := fun t ht => hGa t (ne_zero_of_half ht.1)
    -- a seed point
    obtain ⟨δ, hδ, hδs⟩ : ∃ δ > 0, ∀ t : ℂ, t ≠ 0 → ‖t‖ < δ →
        tB 𝔇 R t fun t => ∑' m, P.moment m * t ^ m := by
      obtain ⟨U, hU, hUs⟩ := mem_nhdsWithin.1 hseed |> fun ⟨U, hUo, h0U, hUs⟩ =>
        (⟨U, ⟨hUo, h0U⟩, hUs⟩ : ∃ U, (IsOpen U ∧ (0 : ℂ) ∈ U) ∧ U ∩ {(0 : ℂ)}ᶜ ⊆ _)
      obtain ⟨δ, hδ, hδU⟩ := Metric.isOpen_iff.1 hU.1 0 hU.2
      refine ⟨δ, hδ, fun t ht0 ht => hUs ⟨hδU (by rwa [mem_ball, dist_zero_right]), ht0⟩⟩
    set pt : ℝ → ℂ := fun c => ((ς * c : ℝ) : ℂ) * I with hpt
    have hptim : ∀ c, (pt c).im = ς * c := fun c => by
      simp only [hpt, mul_im, ofReal_re, ofReal_im, I_re, I_im, mul_zero, mul_one, zero_add,
        add_zero]
    have hptn : ∀ c, 0 < c → ‖pt c‖ = c := fun c hc => by
      rw [hpt, norm_mul, norm_real, norm_I, mul_one, Real.norm_eq_abs, abs_mul, hς1, one_mul,
        abs_of_pos hc]
    have hbad : {c : ℝ | pt c ∉ Ω}.Finite := by
      refine hfin.preimage fun c _ c' _ h => ?_
      have h1 := congrArg Complex.im h
      rw [hptim, hptim] at h1
      exact mul_left_cancel₀ hς0 h1
    obtain ⟨ε', hε', hεx, hεB'⟩ := Incl.exists_Ioo_avoid hbad (lt_min hδ hρ0p)
    set c := ε' / 2 with hc
    have hcI : c ∈ Ioo 0 ε' := ⟨by positivity, by linarith⟩
    have hcδ : c < δ := hcI.2.trans_le (hεx.trans (min_le_left _ _))
    have hcρ : c < ρ0 := hcI.2.trans_le (hεx.trans (min_le_right _ _))
    have hsΩ : pt c ∈ Ω := by
      have := hεB' c hcI
      simpa only [mem_ofPred_eq, not_not] using this
    have hsh : 0 < ς * (pt c).im := by rw [hptim, ← mul_assoc, hς2, one_mul]; exact hcI.1
    have hs0 : pt c ≠ 0 := fun h => by rw [h, Complex.zero_im, mul_zero] at hsh; exact lt_irrefl _ hsh
    have hseed₀ : tB 𝔇 R (pt c) Gi := by
      refine hBt.congr (hδs _ hs0 (by rw [hptn c hcI.1]; exact hcδ)) ?_
      have hW : IsOpen {t : ℂ | ‖t‖ < ρ0 ∧ 0 < ς * t.im} :=
        (isOpen_lt continuous_norm continuous_const).inter (isOpen_half ς)
      filter_upwards [hW.mem_nhds ⟨by rw [hptn c hcI.1]; exact hcρ, hsh⟩] with t ht
      exact hser t ht.1 (ne_zero_of_half ht.2)
    exact fun t htΩ ht => hBt.propagate hVo hVc hVΩ hf ⟨hsh, not_not.2 hsΩ⟩ hseed₀ t
      ⟨ht, not_not.2 htΩ⟩
  -- the interval
  have hbad : ({x : ℝ | ((x : ℂ))⁻¹ ∉ Ω} ∪ {x : ℝ | (x : ℂ) ∈ ET}).Finite := by
    refine Finite.union ?_ ?_
    · exact hfin.preimage fun x _ y _ h => Complex.ofReal_injective (inv_injective h)
    · exact hET.preimage fun x _ y _ h => Complex.ofReal_injective h
  obtain ⟨ε, hε, -, hεB⟩ := Incl.exists_Ioo_avoid hbad one_pos
  have hxΩ : ∀ x ∈ Ioo 0 ε, ((x : ℂ))⁻¹ ∈ Ω := fun x hx => by
    by_contra h; exact hεB x hx (Or.inl h)
  have hxT : ∀ x ∈ Ioo 0 ε, (x : ℂ) ∉ ET := fun x hx h => hεB x hx (Or.inr h)
  -- the local data at each point of the interval
  have hdat : ∀ x ∈ Ioo 0 ε, ∃ ρs > 0, ∃ Φp Φm : ℂ → ℂ,
      AnalyticOnNhd ℂ Φp (ball (x : ℂ) ρs) ∧ AnalyticOnNhd ℂ Φm (ball (x : ℂ) ρs) ∧
      (∀ s ∈ ball (x : ℂ) ρs, 0 < s.im → Φp s = H s) ∧
      (∀ s ∈ ball (x : ℂ) ρs, s.im < 0 → Φm s = H s) ∧
      ∃ a : Fin J → ℂ → ℂ, (∀ j, (𝔇 j).Afib (x : ℂ) (a j)) ∧
        (fun s => Φm s - Φp s) =ᶠ[𝓝 (x : ℂ)] fun s => ∑ j, a j s := by
    intro x hx
    have hx0 : (x : ℂ) ≠ 0 := by exact_mod_cast hx.1.ne'
    have ht₁ : (((x⁻¹ : ℝ)) : ℂ) ∈ Ω := by rw [Complex.ofReal_inv]; exact hxΩ x hx
    have hcont : ∀ ς : ℝ, (ς = 1 ∨ ς = -1) → ∃ r > 0, ∃ Ψ : ℂ → ℂ,
        AnalyticOnNhd ℂ Ψ (ball (x : ℂ)⁻¹ r) ∧
        (∀ s ∈ ball (x : ℂ)⁻¹ r, 0 < ς * s.im → Ψ s = s⁻¹ * H s⁻¹) ∧ tB 𝔇 R (x : ℂ)⁻¹ Ψ := by
      intro ς hς
      obtain ⟨r, hr, Ψ, hΨa, hΨG, hΨB⟩ := local_cont hBt hfin hς
        (fun t ht => hGa t (ne_zero_of_half ht)) (hhalf ς hς) ht₁
      rw [Complex.ofReal_inv] at hΨa hΨG hΨB
      exact ⟨r, hr, Ψ, hΨa, hΨG, hΨB⟩
    obtain ⟨rL, hrL, ΨL, hΨLa, hΨLG, hΨLB⟩ := hcont (-1) (Or.inr rfl)
    obtain ⟨rU, hrU, ΨU, hΨUa, hΨUG, hΨUB⟩ := hcont 1 (Or.inl rfl)
    obtain ⟨ρ₁, hρ₁, hin₁, hpa, hpH⟩ := inv_local hx.1 hrL hΨLa hΨLG
    obtain ⟨ρ₂, hρ₂, hin₂, hma, hmH⟩ := inv_local hx.1 hrU hΨUa hΨUG
    obtain ⟨a, ha, hae⟩ := hdiff _ (hxΩ x hx) ΨU ΨL hΨUB hΨLB
    rw [inv_inv] at ha
    refine ⟨min ρ₁ ρ₂, lt_min hρ₁ hρ₂, fun s => s⁻¹ * ΨL s⁻¹, fun s => s⁻¹ * ΨU s⁻¹,
      hpa.mono (ball_subset_ball (min_le_left _ _)), hma.mono (ball_subset_ball (min_le_right _ _)),
      fun s hs h => hpH s (ball_subset_ball (min_le_left _ _) hs) (by linarith),
      fun s hs h => hmH s (ball_subset_ball (min_le_right _ _) hs) (by linarith), a, ha, ?_⟩
    have h1 := eventuallyEq_comp_inv hx0 (show _ =ᶠ[𝓝 ((x : ℂ)⁻¹)] _ from hae)
    filter_upwards [h1, continuousAt_id.eventually_ne hx0] with s hs hs0
    beta_reduce at hs ⊢
    rw [← mul_sub, hs, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [inv_inv, ← mul_assoc, inv_mul_cancel₀ (show s ≠ 0 from hs0), one_mul]
  choose! ρs hρs Φp Φm hpa hma hpH hmH hjump using hdat
  obtain ⟨Hp, hHpΦ, hHpH⟩ := exists_patch (ς := 1) one_ne_zero hpa
    (fun x hx s hs h => hpH x hx s hs (by linarith))
  obtain ⟨Hm, hHmΦ, hHmH⟩ := exists_patch (ς := -1) (by norm_num) hma
    (fun x hx s hs h => hmH x hx s hs (by linarith))
  set U : Set ℂ := ⋃ x ∈ Ioo 0 ε, ball (x : ℂ) (ρs x) with hU
  have hUo : IsOpen U := isOpen_biUnion fun _ _ => isOpen_ball
  have hHpa : ∀ s ∈ U, AnalyticAt ℂ Hp s := fun s hs => by
    obtain ⟨x, hx, hsx⟩ := mem_iUnion₂.1 hs
    refine (hpa x hx s hsx).congr ?_
    filter_upwards [isOpen_ball.mem_nhds hsx] with z hz using (hHpΦ x hx z hz).symm
  have hHma : ∀ s ∈ U, AnalyticAt ℂ Hm s := fun s hs => by
    obtain ⟨x, hx, hsx⟩ := mem_iUnion₂.1 hs
    refine (hma x hx s hsx).congr ?_
    filter_upwards [isOpen_ball.mem_nhds hsx] with z hz using (hHmΦ x hx z hz).symm
  have hxU : ∀ x ∈ Ioo 0 ε, (x : ℂ) ∈ U := fun x hx =>
    mem_iUnion₂.2 ⟨x, hx, mem_ball_self (hρs x hx)⟩
  -- the jump near each point
  have hJ : ∀ x ∈ Ioo 0 ε, ∃ a : Fin J → ℂ → ℂ, (∀ j, (𝔇 j).Afib (x : ℂ) (a j)) ∧
      (fun s => Hm s - Hp s) =ᶠ[𝓝 (x : ℂ)] fun s => ∑ j, a j s := fun x hx => by
    obtain ⟨a, ha, hae⟩ := hjump x hx
    refine ⟨a, ha, ?_⟩
    filter_upwards [hae, isOpen_ball.mem_nhds (mem_ball_self (hρs x hx))] with s h1 h2
    rw [hHpΦ x hx s h2, hHmΦ x hx s h2]; exact h1
  refine ⟨ε, hε, U, Hp, Hm, hUo, hxU, fun s hs => (hHpa s hs).continuousAt.continuousWithinAt,
    fun s hs => (hHma s hs).continuousAt.continuousWithinAt,
    fun s _ h => hHpH s (by linarith), fun s _ h => hHmH s (by linarith), fun h0 x hx => ?_,
    fun q hq => ?_⟩
  · -- `n = 0`: there are no cube data
    have hJ0 : IsEmpty (Fin J) := ⟨fun j => by have := hdim j; omega⟩
    obtain ⟨a, -, hae⟩ := hJ x hx
    have := hae.self_of_nhds
    simp only [Finset.univ_eq_empty, Finset.sum_empty, sub_eq_zero] at this
    exact this.symm
  · -- `n = q + 1`: the transport lemma on the ray `s = r`
    set x₁ := ε / 2 with hx₁
    have hx₁I : x₁ ∈ Ioo 0 ε := ⟨by positivity, by linarith⟩
    obtain ⟨a, ha, hae⟩ := hJ x₁ hx₁I
    have hI := hTr x₁ (fun s => Hm s - Hp s) a hx₁I.1
      (fun x hx hx' => hxT x ⟨hx, by linarith⟩) ha hae
      (fun x hx hx' => (hHma _ (hxU x ⟨hx, by linarith⟩)).sub (hHpa _ (hxU x ⟨hx, by linarith⟩)))
    subst hq
    obtain ⟨Pq, hPq, hev⟩ := hI
    refine hPq.congr ?_
    filter_upwards [hev] with r hr
    simp only [jumpDens] at hr ⊢
    rw [hr]
    have h2 : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    field_simp

end SemialgMoments.ArithVar.VarN
