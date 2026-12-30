module

public import SemialgMoments.Families.WKOS4
public import SemialgMoments.New.ArithVarNFibLocTriv

/-!
# The exceptional set of the local system is algebraic

`fibLocSysHyp_alg`: for every cube datum the fibre-period germs form a branch system off a
finite set of **algebraic** numbers (the bad set `Kbad` of the weighted KOS argument, which is
semialgebraic over `ℚ̄`, hence consists of algebraic points by `SA.const_of_finite`). This is
what makes the punctures of the branch representation algebraic (paper: `E` in
Proposition continuation; Lemma mg(1) uses that `a` is algebraic).

The first three theorems are the chain `WMalgrangeHyp → CtrlLiftHyp → LocTrivHyp →
FibLocSysHyp`, restated with the exceptional set kept explicit (the proofs are copied).
-/

@[expose] public section
noncomputable section

open Set Filter Topology Metric Matrix ComplexConjugate MeasureTheory
open scoped ContDiff NNReal

namespace SemialgMoments.ArithVar.VarN

section Ctrl
open CubeDatum LerayCalc SemialgMoments.Families CtrlIso ExplLift QLin QLift MatCD

theorem ctrlLiftOn_of_wmalgrangeOn {𝔇 : CubeDatum} {E : Set ℂ}
    (hM : ∀ s₀ ∉ E, ∃ r > 0, ∃ δ > 0, ∀ y ∈ 𝔇.Y,
      dist (MvPolynomial.eval y 𝔇.U) s₀ ≤ 3 * r →
        δ ≤ Real.sqrt (NQy 𝔇 y) * (1 + ‖y‖ + ‖(MvPolynomial.eval y 𝔇.h)⁻¹‖)) :
    ∀ s₀ ∉ E, ∃ r > 0, Nonempty (CtrlLift 𝔇 s₀ r) := by
  intro s₀ hs₀
  obtain ⟨r, hr, δ, hδ, hC⟩ := hM s₀ hs₀
  have hpos : ∀ y ∈ 𝔇.Y, dist (MvPolynomial.eval y 𝔇.U) s₀ ≤ 3 * r → 0 < NQy 𝔇 y := by
    intro y hy hd
    have h1 := hC y hy hd
    have h2 : 0 < Real.sqrt (NQy 𝔇 y) := by
      by_contra h0
      have : Real.sqrt (NQy 𝔇 y) = 0 := le_antisymm (not_lt.1 h0) (Real.sqrt_nonneg _)
      rw [this, zero_mul] at h1; linarith
    exact Real.sqrt_pos.1 h2
  exact ⟨r, hr, ⟨
    { G₀ := GQ 𝔇
      ξ := ξQ 𝔇
      b := bQ 𝔇
      C := 3 / δ
      isOpen := isOpen_GQ 𝔇
      smooth := contDiffOn_ξQ 𝔇
      cont_b := fun j => (contDiffOn_bQ 𝔇 j).continuousOn
      h_ne := fun y hy => hy.1.1
      cover := fun y hy hd => ⟨⟨hy.2, dJ_ne_of_mem_Y 𝔇 hy⟩, hpos y hy hd⟩
      tangent := fun y hy i => QLift.tangent 𝔇 hy.1.2 i
      lift := fun y hy => QLift.lift_one 𝔇 (ne_of_gt hy.2)
      face := fun y _ j => QLift.face_eq 𝔇 y j
      growth := fun y hy hd => by
        have hN := hpos y hy hd
        have hs := Real.sqrt_pos.2 hN
        refine (growth_le 𝔇 hN).trans ?_
        have h1 := hC y hy hd
        rw [div_le_iff₀ hs]
        calc (3 : ℝ) = 3 / δ * δ := by field_simp
          _ ≤ 3 / δ * (Real.sqrt (NQy 𝔇 y) * (1 + ‖y‖ + ‖(MvPolynomial.eval y 𝔇.h)⁻¹‖)) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = _ := by ring }⟩⟩

end Ctrl

section Triv
open CubeDatum LerayCalc SemialgMoments.Families CtrlIso

theorem locTrivOn_of_ctrlLiftOn {𝔇 : CubeDatum} {E : Set ℂ}
    (hlift : ∀ s₀ ∉ E, ∃ r > 0, Nonempty (CtrlLift 𝔇 s₀ r)) :
    ∀ s₀ ∉ E, ∃ r > 0, ∀ K : Set (Fin 𝔇.N → ℂ), IsCompact K → K ⊆ 𝔇.Y →
      ∃ φ : ℂ → (Fin 𝔇.N → ℂ) → (Fin 𝔇.N → ℂ),
        ContDiff ℝ (⊤ : ℕ∞) (fun p : ℂ × (Fin 𝔇.N → ℂ) => φ p.1 p.2) ∧ φ s₀ = id ∧
        ∀ a ∈ ball s₀ r, ∀ y ∈ K, φ a y ∈ 𝔇.Y ∧ (y ∈ 𝔇.D → φ a y ∈ 𝔇.D) ∧
          ∀ u ∈ ball s₀ r,
            (MvPolynomial.eval (φ a y) 𝔇.U = u + (a - s₀) ↔ MvPolynomial.eval y 𝔇.U = u) := by
  intro s₀ hs₀
  obtain ⟨r, hr, ⟨L⟩⟩ := hlift s₀ hs₀
  refine ⟨r, hr, fun K hK hKY => ?_⟩
  have hev : ∀ P : MvPolynomial (Fin 𝔇.N) ℂ, Continuous fun y : Fin 𝔇.N → ℂ =>
      MvPolynomial.eval y P := fun P => MvPolynomial.continuous_eval _
  have hKc : ContinuousOn (fun y : Fin 𝔇.N → ℂ => (y, (MvPolynomial.eval y 𝔇.h)⁻¹)) K :=
    continuousOn_id.prodMk ((hev _).continuousOn.inv₀ fun y hy => (hKY hy).2)
  obtain ⟨M₁, hM₁⟩ := hK.exists_bound_of_continuousOn hKc
  set M := max M₁ 0 with hM
  set R := gronwallBound M (2 * r * max L.C 0) (r * max L.C 0) 1 with hR
  set Kc : Set (Fin 𝔇.N → ℂ) := (⋂ i, {z | MvPolynomial.eval z (𝔇.eqs i) = 0}) ∩
    {z | ‖z‖ ≤ R} ∩ {z | 1 ≤ R * ‖MvPolynomial.eval z 𝔇.h‖} ∩
    {z | dist (MvPolynomial.eval z 𝔇.U) s₀ ≤ 3 * r} with hKcdef
  have hKcl : IsClosed Kc :=
    (((isClosed_iInter fun i => isClosed_eq (hev _) continuous_const).inter
      (isClosed_le continuous_norm continuous_const)).inter
      (isClosed_le continuous_const (continuous_const.mul (hev _).norm))).inter
      (isClosed_le ((hev _).dist continuous_const) continuous_const)
  have hKcc : IsCompact Kc := Metric.isCompact_of_isClosed_isBounded hKcl
    (isBounded_closedBall (x := (0 : Fin 𝔇.N → ℂ)) (r := R) |>.subset fun z hz =>
      mem_closedBall_zero_iff.2 hz.1.1.2)
  have hKcY : ∀ z ∈ Kc, z ∈ 𝔇.Y := fun z hz => ⟨fun i => mem_iInter.1 hz.1.1.1 i, fun h0 => by
    have := hz.1.2; simp only [mem_ofPred_eq, h0, norm_zero, mul_zero] at this; linarith⟩
  have hKcG : Kc ⊆ L.G₀ := fun z hz => L.cover z (hKcY z hz) hz.2
  obtain ⟨χ, hχ, hχc, hχs, hχ01, hχ1⟩ := exists_cutoff_compact hKcc L.isOpen hKcG
  let ρb : ContDiffBump s₀ := ⟨2 * r, 3 * r, by positivity, by linarith⟩
  let βb : ContDiffBump s₀ := ⟨r, 2 * r, hr, by linarith⟩
  let S : Setup L :=
    { β := βb, ρ := ρb, χ := χ, hβ := βb.contDiff, hρ := ρb.contDiff, hχ := hχ,
      hβc := βb.hasCompactSupport, hρc := ρb.hasCompactSupport, hχc := hχc,
      β01 := fun x => ⟨βb.nonneg, βb.le_one⟩, ρ01 := fun x => ⟨ρb.nonneg, ρb.le_one⟩,
      χ01 := hχ01, χs := hχs,
      ρs := fun w hw => by
        have : w ∈ Function.support ρb := hw
        rw [ρb.support_eq, mem_ball] at this
        exact this.le
      ρ1 := fun w hw => ρb.one_of_mem_closedBall (mem_closedBall.2 hw.le)
      β1 := fun a ha => βb.one_of_mem_closedBall (mem_closedBall.2 (mem_ball.1 ha).le)
      M := M, M0 := le_max_right _ _
      χ1 := fun z hz hz1 hz2 hz3 => by
        apply hχ1
        have hne : ‖MvPolynomial.eval z 𝔇.h‖ ≠ 0 := norm_ne_zero_iff.2 hz.2
        have h1 : 1 ≤ R * ‖MvPolynomial.eval z 𝔇.h‖ := by
          rw [norm_inv] at hz2
          have := mul_le_mul_of_nonneg_right hz2 (norm_nonneg (MvPolynomial.eval z 𝔇.h))
          rwa [inv_mul_cancel₀ hne] at this
        exact ⟨⟨⟨mem_iInter.2 hz.1, hz1⟩, h1⟩, hz3⟩ }
  have hXd := field_contDiff L S.hβ S.hρ S.hχ S.χs
  have hXc := field_supp (ρ := S.ρ) L S.hβc S.hχc
  obtain ⟨C, hC⟩ := cs_bound hXd hXc
  obtain ⟨Kl, hKl⟩ := cs_lip hXd hXc
  refine ⟨fun a y => flow1 (S.X a) y, contDiff_flow1_param hXd hXc, ?_, ?_⟩
  · funext y
    have hz : ∀ y', field L S.β S.ρ S.χ (s₀, y') = 0 := fun y' => by simp [field]
    have := flow1_eq (fun y' => hC (s₀, y')) (lipschitz_slice hKl s₀) (y := y)
      (α := fun _ => y) ⟨rfl, fun t _ => by
        simpa [hz] using hasDerivWithinAt_const t (Icc (0 : ℝ) 1) y⟩
    simpa using this
  · intro a ha y hy
    have hα := isTraj_traj (fun y' => hC (a, y')) (lipschitz_slice hKl a) y
    have hyM : ‖(y, (MvPolynomial.eval y 𝔇.h)⁻¹)‖ ≤ S.M := (hM₁ y hy).trans (le_max_left _ _)
    exact ⟨S.mem_Y hα (hKY hy) ⟨zero_le_one, le_rfl⟩, fun hD => S.face hα (hKY hy) hD,
      fun u hu => S.fibre hα (hKY hy) ha hyM hu⟩

end Triv

section Fib
open FibLoc TrivHyp LerayTube

theorem branchSys_of_locTrivOn {𝔇 : CubeDatum} {E : Set ℂ}
    (hT : ∀ s₀ ∉ E, ∃ r > 0, ∀ K : Set (Fin 𝔇.N → ℂ), IsCompact K → K ⊆ 𝔇.Y →
      ∃ φ : ℂ → (Fin 𝔇.N → ℂ) → (Fin 𝔇.N → ℂ),
        ContDiff ℝ (⊤ : ℕ∞) (fun p : ℂ × (Fin 𝔇.N → ℂ) => φ p.1 p.2) ∧ φ s₀ = id ∧
        ∀ a ∈ ball s₀ r, ∀ y ∈ K, φ a y ∈ 𝔇.Y ∧ (y ∈ 𝔇.D → φ a y ∈ 𝔇.D) ∧
          ∀ u ∈ ball s₀ r,
            (MvPolynomial.eval (φ a y) 𝔇.U = u + (a - s₀) ↔ MvPolynomial.eval y 𝔇.U = u)) :
    BranchSys Eᶜ 𝔇.Afib := by
  refine ⟨fun {s f g} ⟨Φ, hΦ⟩ hfg => ⟨Φ, hfg.symm.trans hΦ⟩, ?_⟩
  intro s₀ hs₀
  obtain ⟨r, hr, hK⟩ := hT s₀ hs₀
  refine ⟨r / 2, half_pos hr, fun s hs f ⟨Φ, hfΦ⟩ => ?_⟩
  have hs2 : dist s s₀ < r / 2 := hs
  have hsr : s ∈ ball s₀ r := ball_subset_ball (by linarith) hs
  obtain ⟨δ₀, hδ₀, hgood₀⟩ := Metric.eventually_nhds_iff_ball.1 (Φ.mem.and Φ.cycle)
  set δ : ℝ := min (δ₀ / 2) ((r / 2 - dist s s₀) / 2) with hδ
  have hδ0 : 0 < δ := lt_min (by linarith) (by linarith)
  have hδδ₀ : δ < δ₀ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hδr : δ + dist s s₀ < r := by
    have := min_le_right (δ₀ / 2) ((r / 2 - dist s s₀) / 2)
    linarith
  -- the compact set swept out near `s`, and the isotopy over it
  set K : Set (Fin 𝔇.N → ℂ) := ⋃ j, (fun p : ℂ × (Fin 𝔇.q → ℝ) => Φ.Ψ j p.1 p.2) ''
    (closedBall s δ ×ˢ cube 𝔇.q) with hKdef
  have hKc : IsCompact K := isCompact_iUnion fun j =>
    ((isCompact_closedBall s δ).prod isCompact_Icc).image (Φ.smooth j).continuous
  have hKmem : ∀ u ∈ closedBall s δ, ∀ j, ∀ x ∈ cube 𝔇.q, Φ.Ψ j u x ∈ K :=
    fun u hu j x hx => mem_iUnion.2 ⟨j, (u, x), ⟨hu, hx⟩, rfl⟩
  have hgood : ∀ u ∈ closedBall s δ, (∀ j, ∀ x ∈ cube 𝔇.q, Φ.Ψ j u x ∈ 𝔇.F u) ∧
      RelCycle 𝔇.q (∑ j, Φ.coef j • Finsupp.single (Φ.Ψ j u) 1) (𝔇.D ∩ 𝔇.F u) :=
    fun u hu => hgood₀ u (closedBall_subset_ball hδδ₀ hu)
  have hKY : K ⊆ 𝔇.Y := by
    intro y hy
    obtain ⟨j, hj⟩ := mem_iUnion.1 hy
    obtain ⟨⟨u, x⟩, ⟨hu, hx⟩, rfl⟩ := hj
    exact ((hgood u hu).1 j x hx).1
  obtain ⟨φ, hsm, hinit, hprop⟩ := hK K hKc hKY
  let I : Iso 𝔇 s₀ r K := ⟨φ, hsm, hinit, fun a ha y hy => (hprop a ha y hy).1,
    fun a ha y hy => (hprop a ha y hy).2.1, fun a ha y hy => (hprop a ha y hy).2.2⟩
  have hKs : ∀ j, ∀ x ∈ cube 𝔇.q, Φ.Ψ j s x ∈ K := hKmem s (mem_closedBall_self hδ0.le)
  have hball : ∀ s' ∈ ball s₀ (r / 2), s' ∈ ball s r := fun s' hs' => by
    have : dist s' s₀ < r / 2 := hs'
    rw [mem_ball]; linarith [dist_triangle_right s' s s₀]
  refine ⟨fun s' => 2 * Real.pi * Complex.I * trPer I Φ s', ?_, ?_,
    fun s' hs' => ⟨trFam I Φ hsr hKs s' (hball s' hs'), EventuallyEq.rfl⟩⟩
  · -- the continuation is holomorphic: locally a tube period
    intro s₁ hs₁
    have hs₁r : dist s₁ s < r := hball s₁ hs₁
    set ε₁ : ℝ := (r - dist s₁ s) / 2 with hε₁def
    have hε₁ : 0 < ε₁ := by linarith
    have hb : ball s₁ (2 * ε₁) ⊆ ball s r := by
      intro w hw
      rw [mem_ball] at hw ⊢
      linarith [dist_triangle w s₁ s]
    have heq : (fun s' => 2 * Real.pi * Complex.I * trPer I Φ s') =ᶠ[𝓝 s₁] fun s' =>
        2 * Real.pi * Complex.I * (-(2 * Real.pi * Complex.I)⁻¹ * 𝔇.per (trTube I Φ s₁ ε₁) s') := by
      filter_upwards [ball_mem_nhds s₁ hε₁] with s' hs'
      rw [trPer_eq_per I Φ hsr hKs hε₁ hb hs']
    refine AnalyticAt.congr ?_ heq.symm
    refine analyticAt_const.mul (analyticAt_const.mul ?_)
    refine TrivPer.analyticAt_per (trTube I Φ s₁ ε₁) (fun c hc => ?_) (fun c hc v hv => ?_)
    · obtain ⟨j, rfl⟩ := support_chain_subset _ _ hc
      exact (contDiff_trΨ I Φ j).comp ((contDiff_circ_cube s₁ ε₁).prodMk
        (contDiff_pi.2 fun i => contDiff_apply ℝ ℝ _))
    · obtain ⟨j, rfl⟩ := support_chain_subset _ _ hc
      have hcb : circ s₁ ε₁ (v 0) ∈ ball s r := hb (by
        rw [mem_ball, dist_circ, abs_of_pos hε₁]; linarith)
      have hm := trΨ_mem I Φ hsr hKs hcb j (x := Fin.tail v) ⟨fun i => hv.1 _, fun i => hv.2 _⟩
      intro he
      have := dist_circ s₁ ε₁ (v 0)
      rw [← hm.2, show MvPolynomial.eval (trΨ I Φ j (circ s₁ ε₁ (v 0)) (Fin.tail v)) 𝔇.U = s₁
        from he, dist_self, abs_of_pos hε₁] at this
      linarith
  · -- the continuation agrees with `f` near `s`
    have hgood' : ∀ u ∈ ball s δ, (∀ j, ∀ x ∈ cube 𝔇.q, Φ.Ψ j u x ∈ 𝔇.F u ∧ Φ.Ψ j u x ∈ K) ∧
        RelCycle 𝔇.q (∑ j, Φ.coef j • Finsupp.single (Φ.Ψ j u) 1) (𝔇.D ∩ 𝔇.F u) :=
      fun u hu => ⟨fun j x hx => ⟨(hgood u (ball_subset_closedBall hu)).1 j x hx,
        hKmem u (ball_subset_closedBall hu) j x hx⟩, (hgood u (ball_subset_closedBall hu)).2⟩
    filter_upwards [ball_mem_nhds s (half_pos hδ0), hfΦ] with u hu hfu
    rw [hfu, fibPer_eq_trPer I Φ hsr hδ0 hδr hgood' hu]


end Fib

namespace WKOS
open OAI.NumberTheory.Transcendence.Geo OAI.NumberTheory.Transcendence.Geo.SA
open CubeDatum LerayCalc ExplLift QLin QLift SemialgMoments.Families.OMin
open OAI.NumberTheory.Transcendence Problem26

variable (𝔇 : CubeDatum)

/-- `Kσ` is semialgebraic over `kp` when the data and `κ` are. -/
theorem saK_Kσ {kp : Set ℝ} [𝔇.CoeffK kp] {κ : ℂ} (hk : SA.Const kp κ) (σ : Strat 𝔇) :
    SA kp fun c => c ∈ Kσ 𝔇 κ σ := by
  have h1 : SA kp (fun y : Fin 𝔇.N → ℂ => MvPolynomial.eval y 𝔇.U) := 𝔇.sa_U SA.self
  have h2 : SA kp (fun y : Fin 𝔇.N → ℂ => MvPolynomial.eval y 𝔇.h) := 𝔇.sa_h SA.self
  have h3 : ∀ i, SA kp (fun y : Fin 𝔇.N → ℂ => MvPolynomial.eval y (𝔇.eqs i)) := fun i =>
    𝔇.sa_eqs i SA.self
  have h4 := SANQ.sa_NQy (𝔇 := 𝔇) (kp := kp)
  have h5 : SA kp fun y : Fin 𝔇.N → ℂ => y ∈ 𝔇.Y ∧ inStrat 𝔇 σ y := by
    simp only [CubeDatum.Y, inStrat, CubeDatum.z, mem_ofPred_eq]
    sadef
  have h7 : SA kp (ρ 𝔇) := by unfold ρ; sadef
  simp only [Kσ, Lκ, mem_ofPred_eq]; sadef

theorem sa0_Kσ (h𝔇 : 𝔇.Alg) {κ : ℂ} (hκ : IsAlgebraic ℚ κ) (σ : Strat 𝔇) :
    SA ∅ fun c => c ∈ Kσ 𝔇 κ σ :=
  haveI := h𝔇.coeffK; saK_Kσ 𝔇 (complex_alg hκ) σ

theorem Kbad_alg (h𝔇 : 𝔇.Alg) : ∀ s ∈ Kbad 𝔇, IsAlgebraic ℚ s := by
  intro s hs
  have key : ∀ κ : ℂ, ‖κ‖ = 1 → IsAlgebraic ℚ κ → IsAlgebraic ℚ (Lκ κ s) := by
    intro κ hκ1 hκ
    obtain ⟨σ, hσ⟩ := mem_iUnion.1 (image_Kbad_sub 𝔇 hκ1 ⟨s, hs, rfl⟩)
    exact const_real_empty_iff.mp ((sa0_Kσ 𝔇 h𝔇 hκ σ).const_of_finite (Kσ_finite 𝔇 hκ1 σ) hσ)
  have hI : IsAlgebraic ℚ Complex.I :=
    .of_pow (n := 2) (by decide) (by rw [Complex.I_sq]; exact isAlgebraic_one.neg)
  have hre : IsAlgebraic ℚ s.re := by
    have := key 1 (by simp) isAlgebraic_one
    simpa [Lκ] using this
  have him : IsAlgebraic ℚ s.im := by
    have := key (-Complex.I) (by simp) hI.neg
    simpa [Lκ] using this
  rw [← Complex.re_add_im s]
  exact (hre.algebraMap (A := ℂ)).add ((him.algebraMap (A := ℂ)).mul hI)

end WKOS

/-- **The fibre-period germs form a branch system off a finite set of algebraic numbers.** -/
theorem fibLocSysHyp_alg (𝔇 : CubeDatum) (h𝔇 : 𝔇.Alg) :
    ∃ E : Set ℂ, E.Finite ∧ (∀ s ∈ E, IsAlgebraic ℚ s) ∧ BranchSys Eᶜ 𝔇.Afib := by
  have hfin : (WKOS.Kbad 𝔇).Finite :=
    WKOS.Kbad_finite_of 𝔇 (fun σ => WKOS.Kσ_finite 𝔇 (by simp) σ)
      (fun σ => WKOS.Kσ_finite 𝔇 (by simp) σ)
  refine ⟨WKOS.Kbad 𝔇, hfin, WKOS.Kbad_alg 𝔇 h𝔇, ?_⟩
  refine branchSys_of_locTrivOn (locTrivOn_of_ctrlLiftOn (ctrlLiftOn_of_wmalgrangeOn ?_))
  intro s₀ hs₀
  simp only [WKOS.Kbad, mem_ofPred_eq, not_forall, not_exists, not_and, not_lt] at hs₀
  obtain ⟨δ, hδ, r, hr, hall⟩ := hs₀
  exact ⟨r, hr, δ, hδ, fun y hy hd => hall y hy hd⟩

end SemialgMoments.ArithVar.VarN
