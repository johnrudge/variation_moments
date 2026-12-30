module

public import SemialgMoments.Families.HomTransportEx
public import SemialgMoments.Families.MG1
public import SemialgMoments.Families.RaysN1
public import SemialgMoments.Families.ThmDRay
public import Mathlib.Analysis.Normed.Module.Ball.Homeomorph

/-!
# Proposition `continuation`, literal form

For a presentation of dimension at most `n`, with `G(t) = Σ M_m t^m` and `H(s) = s⁻¹ G(1/s)`:

* `G` converges near zero;
* near infinity `H` is the sum of the constant pieces `Σ c_k/(s - u_k)` and of the pieces
  `∫_{σ_j(Q_p)} ω_j/(s - U_j)`;
* the germ of `H` at a point `s₁` with `|s₁|` large continues along every path in `ℂ ∖ E`; the
  continuation is the sum of the constant pieces and of `⟨κ^j_τ⟩(s_τ)`, where `κ^j_τ` is the
  transport of the class of `σ_j(Q_p)` in `Λ^j_{s₁}`;
* in the coordinate `t = 1/s`, `G` continues along every path which avoids `0` and
  `{1/a : a ∈ E, a ≠ 0}` and starts in a disc on which the series converges.
-/

open Filter Topology Metric Set unitInterval

@[expose] public section
noncomputable section

namespace SemialgMoments.ArithVar.VarN

namespace HomTransport

open CubeDatum TrivChains TrivHyp Monodromy

/-- A disc minus a finite set is preconnected. -/
theorem isPreconnected_ball_diff_finite (c : ℂ) {r : ℝ} (hr : 0 < r) {S : Set ℂ}
    (hS : S.Finite) : IsPreconnected (ball c r \ S) := by
  set e := OpenPartialHomeomorph.univBall (E := ℂ) c r with he
  have hsrc : e.source = univ := OpenPartialHomeomorph.univBall_source c r
  have hinj : Function.Injective e := by
    intro x y h
    exact e.injOn (by rw [hsrc]; trivial) (by rw [hsrc]; trivial) h
  have hcont : Continuous e := by
    rw [← continuousOn_univ, ← hsrc]; exact e.continuousOn
  have hrange : range e = ball c r := by
    rw [← image_univ, ← hsrc, e.image_source_eq_target,
      OpenPartialHomeomorph.univBall_target c hr]
  have hconn : IsConnected (e ⁻¹' S)ᶜ :=
    (hS.countable.preimage hinj).isConnected_compl_of_one_lt_rank
      (by rw [Complex.rank_real_complex]; norm_num)
  have himg : e '' (e ⁻¹' S)ᶜ = ball c r \ S := by rw [image_compl_preimage, hrange]
  rw [← himg]
  exact (hconn.image e hcont.continuousOn).isPreconnected

theorem LocTrivOff.mono {𝔇 : CubeDatum} {E E' : Set ℂ} (h : LocTrivOff 𝔇 E) (hE : E ⊆ E') :
    LocTrivOff 𝔇 E' := fun s₀ hs₀ => h s₀ fun h' => hs₀ (hE h')

/-- Algebraic data are locally trivial off a finite set of algebraic numbers. -/
theorem locTrivOff_alg (𝔇 : CubeDatum) (h𝔇 : 𝔇.Alg) :
    ∃ E : Set ℂ, E.Finite ∧ (∀ s ∈ E, IsAlgebraic ℚ s) ∧ LocTrivOff 𝔇 E := by
  have hfin : (WKOS.Kbad 𝔇).Finite :=
    WKOS.Kbad_finite_of 𝔇 (fun w => WKOS.Kσ_finite 𝔇 (by simp) w)
      (fun w => WKOS.Kσ_finite 𝔇 (by simp) w)
  refine ⟨WKOS.Kbad 𝔇, hfin, WKOS.Kbad_alg 𝔇 h𝔇, ?_⟩
  refine locTrivOn_of_ctrlLiftOn (ctrlLiftOn_of_wmalgrangeOn ?_)
  intro s₀ hs₀
  simp only [WKOS.Kbad, mem_ofPred_eq, not_forall, not_exists, not_and, not_lt] at hs₀
  obtain ⟨δ, hδ, r, hr, hall⟩ := hs₀
  exact ⟨r, hr, δ, hδ, fun y hy hd => hall y hy hd⟩

/-- For `|s|` large, the standard cube is a relative cycle of `(Y ∖ F_s, D ∖ F_s)`. -/
theorem σc_mem_CRel (𝔇 : CubeDatum) : ∃ K : ℝ, ∀ s : ℂ, K < ‖s‖ → 𝔇.σc ∈ CRel 𝔇 s := by
  have hc : ContinuousOn (fun x => MvPolynomial.eval (𝔇.σ x) 𝔇.U) (cube (𝔇.q + 1)) :=
    ((MvPolynomial.continuous_eval 𝔇.U).comp 𝔇.σ_smooth.continuous).continuousOn
  obtain ⟨K, hK⟩ := (isCompact_Icc : IsCompact (cube (𝔇.q + 1))).exists_bound_of_continuousOn hc
  have hsupp : ∀ c ∈ 𝔇.σc.support, c = 𝔇.σ := fun c hc' => by
    unfold CubeDatum.σc at hc'
    exact Finset.mem_singleton.1 (Finsupp.support_single_subset hc')
  refine ⟨K, fun s hs => ⟨fun c hc' => ?_, fun c hc' => ?_⟩⟩
  · obtain rfl := hsupp c hc'
    refine ⟨𝔇.σ_smooth, fun x hx => ⟨𝔇.σ_mem x hx, fun heq => ?_⟩⟩
    have := hK x hx
    rw [heq] at this
    linarith
  · have hD := suppIn_bdry_of_homRel 𝔇 (Z := 𝔇.σc) ⟨0, 0, suppIn_zero' _, suppIn_zero' _, by simp⟩
    refine ⟨(hD c hc').1, fun x hx => ⟨(hD c hc').2 x hx, fun heq => ?_⟩⟩
    obtain ⟨c₀, hc₀, x₀, hx₀, he⟩ := mem_swept_iff.1 (bdry_mem_swept hc' hx)
    obtain rfl := hsupp c₀ hc₀
    have := hK x₀ hx₀
    rw [he, heq] at this
    linarith

theorem germ_sum {l : Filter ℂ} {ι : Type*} (s : Finset ι) (f : ι → ℂ → ℂ) :
    (((∑ j ∈ s, f j : ℂ → ℂ)) : Germ l ℂ) = ∑ j ∈ s, ((f j : ℂ → ℂ) : Germ l ℂ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]; rfl

theorem isContinuation_sum {γ : I → ℂ} {ι : Type*} (s : Finset ι) {F : ι → I → ℂ → ℂ}
    (h : ∀ i ∈ s, IsContinuation γ (F i)) : IsContinuation γ (fun t => ∑ i ∈ s, F i t) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact Monodromy.isContinuation_const (γ := γ) (f := 0) fun t => analyticAt_const
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- `H(s) = s⁻¹ G(1/s) = Σ M_m s^{-m-1}`. -/
def Hser (M : ℕ → ℂ) (s : ℂ) : ℂ := s⁻¹ * ∑' m, M m * s⁻¹ ^ m

/-- **Proposition `continuation`.** -/
theorem continuation_lit {n : ℕ} {M : ℕ → ℂ} (hM : HasPres n M) :
    ∃ (J : ℕ) (𝔇 : Fin J → CubeDatum) (K : ℕ) (c u : Fin K → ℂ) (E : Set ℂ),
      (∀ k, c k ∈ Problem26.KZ.Qbar) ∧ (∀ k, u k ∈ Problem26.KZ.Qbar) ∧ (∀ j, (𝔇 j).q + 1 ≤ n) ∧
      (∀ j, (𝔇 j).Alg) ∧ E.Finite ∧ (∀ a ∈ E, IsAlgebraic ℚ a) ∧ (0 : ℂ) ∈ E ∧
      (∀ k, u k ∈ E) ∧
      -- `G` converges near zero
      (∃ ρ > 0, ∀ t : ℂ, ‖t‖ < ρ → HasSum (fun m => M m * t ^ m) (∑' m, M m * t ^ m)) ∧
      -- near infinity, `H` is the sum of its pieces
      (∃ R : ℝ, ∀ s : ℂ, R < ‖s‖ →
        Hser M s = (∑ k, c k / (s - u k)) + ∑ j, (𝔇 j).per (𝔇 j).σc s) ∧
      -- continuation of `H` along paths in `ℂ ∖ E`, via the transported classes
      (∃ R : ℝ, ∀ γ : I → ℂ, Continuous γ → (∀ τ, γ τ ∉ E) → R < ‖γ 0‖ →
        ∃ hσ : ∀ j, (𝔇 j).σc ∈ CRel (𝔇 j) (γ 0),
          (∃ κ : ∀ j τ, Lam (𝔇 j) (γ τ), (∀ j, IsTransport (𝔇 j) γ (κ j)) ∧
            ∀ j, κ j 0 = cls (𝔇 j) (𝔇 j).σc (hσ j)) ∧
          ∀ κ : ∀ j τ, Lam (𝔇 j) (γ τ), (∀ j, IsTransport (𝔇 j) γ (κ j)) →
            (∀ j, κ j 0 = cls (𝔇 j) (𝔇 j).σc (hσ j)) →
            ∃ F : I → ℂ → ℂ, IsContinuation γ F ∧ F 0 =ᶠ[𝓝 (γ 0)] Hser M ∧
              ∀ τ, ((F τ : ℂ → ℂ) : Germ (𝓝 (γ τ)) ℂ) =
                ((fun s => ∑ k, c k / (s - u k) : ℂ → ℂ) : Germ (𝓝 (γ τ)) ℂ) +
                  ∑ j, pair (𝔇 j) (γ τ) (κ j τ)) ∧
      -- continuation of `G` in the coordinate `t = 1/s`
      ∀ ρ : ℝ, (∀ t : ℂ, ‖t‖ < ρ → HasSum (fun m => M m * t ^ m) (∑' m, M m * t ^ m)) →
        ∀ γ : I → ℂ, Continuous γ → (∀ τ, γ τ ≠ 0 ∧ ∀ a ∈ E, a ≠ 0 → γ τ ≠ a⁻¹) →
          ‖γ 0‖ < ρ →
          ∃ F : I → ℂ → ℂ, IsContinuation γ F ∧ F 0 =ᶠ[𝓝 (γ 0)] fun t => ∑' m, M m * t ^ m := by
  obtain ⟨J, 𝔇, K, c, u, hc, hu, hq, halg, hser⟩ := LiftProof.liftHypQ n M hM
  obtain ⟨S, B, hS, h0S, hSa, hB, hseed⟩ := MG.pres_branch hM
  have hT := fun j => locTrivOff_alg (𝔇 j) (halg j)
  choose E0 hE0f hE0a hE0T using hT
  set E : Set ℂ := ({0} ∪ range u) ∪ ((⋃ j, E0 j) ∪ (fun p => p⁻¹) '' (S \ {0})) with hEdef
  have hEf : E.Finite :=
    ((finite_singleton _).union (finite_range u)).union
      ((finite_iUnion fun j => hE0f j).union ((hS.subset sdiff_subset).image _))
  have hEa : ∀ a ∈ E, IsAlgebraic ℚ a := by
    rintro a ((rfl | ⟨k, rfl⟩) | (ha | ⟨p, hp, rfl⟩))
    · exact isAlgebraic_zero
    · exact mem_algebraicClosure_iff.1 (hu k)
    · obtain ⟨j, hj⟩ := mem_iUnion.1 ha
      exact hE0a j a hj
    · exact (hSa p hp.1).inv
  have h0E : (0 : ℂ) ∈ E := Or.inl (Or.inl rfl)
  have huE : ∀ k, u k ∈ E := fun k => Or.inl (Or.inr ⟨k, rfl⟩)
  have hE0E : ∀ j, E0 j ⊆ E := fun j a ha => Or.inr (Or.inl (mem_iUnion.2 ⟨j, ha⟩))
  -- the expansion near infinity
  obtain ⟨ε, hε, hεs⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 hser)
  have hpieces : ∀ s : ℂ, 1 / ε < ‖s‖ →
      Hser M s = (∑ k, c k / (s - u k)) + ∑ j, (𝔇 j).per (𝔇 j).σc s := by
    intro s hs
    have hs0 : s ≠ 0 := by
      intro h; rw [h, norm_zero] at hs; exact absurd hs (not_lt.2 (by positivity))
    have hts : dist s⁻¹ 0 < ε := by
      rw [dist_zero_right, norm_inv]
      have hpos : 0 < ‖s‖ := norm_pos_iff.2 hs0
      rw [inv_lt_comm₀ hpos hε]
      rwa [one_div] at hs
    have h1 := hεs hts (inv_ne_zero hs0)
    unfold Hser
    rw [h1, mul_add, Finset.mul_sum, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun k _ => ?_
      have e1 : s * (1 - u k * s⁻¹) = s - u k := by field_simp
      rw [← e1, ← div_div, div_eq_inv_mul (c k) s, mul_div_assoc]
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [inv_inv, ← mul_assoc, inv_mul_cancel₀ hs0, one_mul]
  have hσ := fun j => σc_mem_CRel (𝔇 j)
  choose Kσ hKσ using hσ
  set R : ℝ := 1 / ε + ∑ j, |Kσ j| with hRdef
  have hR1 : 1 / ε ≤ R := le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => abs_nonneg _)
  have hR2 : ∀ j, Kσ j ≤ R := fun j =>
    (le_abs_self _).trans ((Finset.single_le_sum (fun j _ => abs_nonneg (Kσ j))
      (Finset.mem_univ j)).trans (le_add_of_nonneg_left (by positivity)))
  have hGa : ∀ ρ : ℝ, (∀ t : ℂ, ‖t‖ < ρ → HasSum (fun m => M m * t ^ m) (∑' m, M m * t ^ m)) →
      AnalyticOnNhd ℂ (fun t => ∑' m, M m * t ^ m) (ball 0 ρ) := fun ρ hρ =>
    ThmE.Analytic.analyticOnNhd_of_hasSum hρ
  refine ⟨J, 𝔇, K, c, u, E, hc, hu, hq, halg, hEf, hEa, h0E, huE, MG.pres_hasSum hM,
    ⟨1 / ε, hpieces⟩, ⟨R, fun γ hγ hγE hR => ?_⟩, ?_⟩
  · -- the `s`-plane
    have hσ0 : ∀ j, (𝔇 j).σc ∈ CRel (𝔇 j) (γ 0) := fun j =>
      hKσ j _ (lt_of_le_of_lt (hR2 j) hR)
    refine ⟨hσ0, ?_, fun κ hκ hκ0 => ?_⟩
    · have hex := fun j => exists_transport (𝔇 j) ((hE0T j).mono (hE0E j)) hγ hγE
        (cls (𝔇 j) (𝔇 j).σc (hσ0 j))
      choose κ hκ hκ0 using hex
      exact ⟨κ, hκ, hκ0⟩
    have hpair := fun j => pairing (𝔇 j) (hκ j)
    choose Fj hFj hgerm using hpair
    set Fc : ℂ → ℂ := fun s => ∑ k, c k / (s - u k) with hFc
    have hFca : ∀ τ, AnalyticAt ℂ Fc (γ τ) := by
      intro τ
      have : Fc = ∑ k, fun s => c k / (s - u k) := by
        funext s; simp [hFc, Finset.sum_apply]
      rw [this]
      refine Finset.analyticAt_sum _ fun k _ => ?_
      refine analyticAt_const.div (analyticAt_id.sub analyticAt_const) ?_
      intro h
      exact hγE τ (by have h' : γ τ = u k := sub_eq_zero.1 h; rw [h']; exact huE k)
    refine ⟨fun τ => Fc + ∑ j, Fj j τ,
      (Monodromy.isContinuation_const hFca).add (isContinuation_sum _ fun j _ => hFj j), ?_,
      fun τ => ?_⟩
    · have hg : ((Fc + ∑ j, Fj j 0 : ℂ → ℂ) : Germ (𝓝 (γ 0)) ℂ) =
          ((Fc + ∑ j, (𝔇 j).per (𝔇 j).σc : ℂ → ℂ) : Germ (𝓝 (γ 0)) ℂ) := by
        change ((Fc : ℂ → ℂ) : Germ (𝓝 (γ 0)) ℂ) + (((∑ j, Fj j 0 : ℂ → ℂ)) : Germ _ ℂ) =
          ((Fc : ℂ → ℂ) : Germ (𝓝 (γ 0)) ℂ) + (((∑ j, (𝔇 j).per (𝔇 j).σc : ℂ → ℂ)) : Germ _ ℂ)
        rw [germ_sum, germ_sum]
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hgerm j 0, hκ0 j, pair_cls]
      refine (Germ.coe_eq.1 hg).trans ?_
      have hev : ∀ᶠ s in 𝓝 (γ 0), 1 / ε < ‖s‖ :=
        continuousAt_const.eventually_lt continuous_norm.continuousAt (lt_of_le_of_lt hR1 hR)
      filter_upwards [hev] with s hs
      rw [hpieces s hs]
      simp [hFc, Finset.sum_apply]
    · change ((Fc : ℂ → ℂ) : Germ (𝓝 (γ τ)) ℂ) + (((∑ j, Fj j τ : ℂ → ℂ)) : Germ _ ℂ) = _
      rw [germ_sum]
      congr 1
      exact Finset.sum_congr rfl fun j _ => hgerm j τ
  · -- the `t`-plane
    intro ρ hρ γ hγ hγT hγ0
    have hρ0 : 0 < ρ := lt_of_le_of_lt (norm_nonneg _) hγ0
    have hγS : ∀ τ, γ τ ∉ S := by
      intro τ hτ
      by_cases h0 : γ τ = 0
      · exact (hγT τ).1 h0
      · refine (hγT τ).2 (γ τ)⁻¹ (Or.inr (Or.inr ⟨γ τ, ⟨hτ, h0⟩, rfl⟩)) (inv_ne_zero h0) ?_
        rw [inv_inv]
    set V : Set ℂ := ball 0 ρ \ S with hV
    have hVo : IsOpen V := isOpen_ball.sdiff hS.isClosed
    have hVc : IsPreconnected V := isPreconnected_ball_diff_finite 0 hρ0 hS
    have hVΩ : V ⊆ Sᶜ := fun t ht => ht.2
    have hGV : AnalyticOnNhd ℂ (fun t => ∑' m, M m * t ^ m) V :=
      (hGa ρ hρ).mono sdiff_subset
    have hnear : ∀ᶠ t in 𝓝[≠] (0 : ℂ), t ∈ V := by
      have h1 : ∀ᶠ t in 𝓝[≠] (0 : ℂ), t ∈ ball (0 : ℂ) ρ :=
        nhdsWithin_le_nhds (ball_mem_nhds 0 hρ0)
      have h2 : ∀ᶠ t in 𝓝[≠] (0 : ℂ), t ∉ S \ {0} :=
        nhdsWithin_le_nhds ((hS.subset sdiff_subset).isClosed.isOpen_compl.mem_nhds
          (fun h => h.2 rfl))
      have h3 : ∀ᶠ t in 𝓝[≠] (0 : ℂ), t ≠ 0 := self_mem_nhdsWithin
      filter_upwards [h1, h2, h3] with t ht1 ht2 ht3
      exact ⟨ht1, fun hS' => ht2 ⟨hS', ht3⟩⟩
    obtain ⟨t₁, ht₁B, ht₁V⟩ := (hseed.and hnear).exists
    have hγ0V : γ 0 ∈ V := ⟨mem_ball_zero_iff.2 hγ0, hγS 0⟩
    have hB0 := BranchSys.propagate hB hVo hVc hVΩ hGV ht₁V ht₁B (γ 0) hγ0V
    obtain ⟨F, hF, hF0, -⟩ := hB.exists_continuation hγ hγS (hGV _ hγ0V) hB0
    exact ⟨F, hF, by rw [hF0]⟩

end HomTransport

end SemialgMoments.ArithVar.VarN
