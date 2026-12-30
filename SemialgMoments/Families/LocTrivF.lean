module

public import SemialgMoments.Families.RayTop7

/-!
# Face-wise local triviality

`LocTrivHypF`: the isotopies of `LocTrivHyp` can be taken to preserve each face `{z_j = 0}` and
`{z_j = 1}` separately, not only their union `D` (`faceF`: the `z_j`-component of the flow
satisfies a linear ODE `ż_j = c z_j (z_j - 1) b_j`). **`locTrivHypF 𝔇`** holds for every cube datum
(from `WKOS.ctrlLiftHyp`).
-/

@[expose] public section
noncomputable section

open Set Filter Topology Metric
open scoped NNReal ContDiff

namespace SemialgMoments.ArithVar.VarN

open CubeDatum LerayCalc SemialgMoments.Families

/-- **Face-wise local triviality.** -/
def LocTrivHypF (𝔇 : CubeDatum) : Prop :=
  ∃ E : Set ℂ, E.Finite ∧ ∀ s₀ ∉ E, ∃ r > 0, ∀ K : Set (Fin 𝔇.N → ℂ), IsCompact K → K ⊆ 𝔇.Y →
    ∃ φ : ℂ → (Fin 𝔇.N → ℂ) → (Fin 𝔇.N → ℂ),
      ContDiff ℝ (⊤ : ℕ∞) (fun p : ℂ × (Fin 𝔇.N → ℂ) => φ p.1 p.2) ∧ φ s₀ = id ∧
      ∀ a ∈ ball s₀ r, ∀ y ∈ K, φ a y ∈ 𝔇.Y ∧
        (∀ j (ε : ℂ), (ε = 0 ∨ ε = 1) → 𝔇.z y j = ε → 𝔇.z (φ a y) j = ε) ∧
        ∀ u ∈ ball s₀ r,
          (MvPolynomial.eval (φ a y) 𝔇.U = u + (a - s₀) ↔ MvPolynomial.eval y 𝔇.U = u)

namespace CtrlIso

variable {𝔇 : CubeDatum} {s₀ : ℂ} {r : ℝ}

namespace Setup

variable {L : CtrlLift 𝔇 s₀ r} (S : Setup L)
variable {a : ℂ} {y : Fin 𝔇.N → ℂ} {α : ℝ → Fin 𝔇.N → ℂ}

/-- **Each face `{z_j = 0}`, `{z_j = 1}` is preserved.** -/
theorem faceF (hα : IsTraj (S.X a) y α) (hy : y ∈ 𝔇.Y) (j : Fin (𝔇.q + 1)) (ε : ℂ)
    (hε : ε = 0 ∨ ε = 1) (hj : 𝔇.z y j = ε) : 𝔇.z (α 1) j = ε := by
  have h1I : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  set f : ℝ → ℂ := fun s => α s (Fin.castAdd 𝔇.k j) with hf
  have hfd : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt f
      (S.c a (α s) * L.ξ (α s) (Fin.castAdd 𝔇.k j)) (Icc 0 1) s := fun s hs => by
    have := hasDerivWithinAt_pi.1 (hα.2 s hs) (Fin.castAdd 𝔇.k j)
    simpa [X, field_eq] using this
  have hz : ∀ s, 𝔇.z (α s) j = f s := fun s => rfl
  -- the continuous coefficients
  have hcont : ∀ g : (Fin 𝔇.N → ℂ) → ℂ, Continuous g →
      Continuous fun y => S.c a y * g y * L.b j y := fun g hg => by
    have heq : (fun y => S.c a y * g y * L.b j y) = fun y =>
        (((S.β a * S.ρ (MvPolynomial.eval y 𝔇.U) : ℝ) : ℂ) * (a - s₀)) * g y *
          (S.χ y • L.b j y) := by
      funext y; simp only [c, coef, Complex.real_smul]; push_cast; ring
    rw [heq]
    exact (((Complex.continuous_ofReal.comp (continuous_const.mul
      (S.hρ.continuous.comp (MvPolynomial.continuous_eval _)))).mul continuous_const).mul
        hg).mul (continuous_smul_of_tsupport L.isOpen S.hχ.continuous S.χs (L.cont_b j))
  rcases hε with rfl | rfl
  · have h0 := hj
    have hc := hcont (fun y => 𝔇.z y j - 1) ((continuous_apply _).sub continuous_const)
    have := linODE_zero_fwd (f := f) (hc.comp_continuousOn hα.continuousOn) (fun s hs => by
      convert hfd s hs using 1
      by_cases hcs : S.c a (α s) = 0
      · simp [hcs]
      · simp only [Function.comp_apply]; rw [L.face _ (S.c_ne hcs).1, hz]; ring)
      (by simp only [hf, hα.1]; exact h0) 1 h1I
    exact this
  · have h1 := hj
    have hc := hcont (fun y => 𝔇.z y j) (continuous_apply _)
    have := linODE_zero_fwd (f := fun s => f s - 1) (hc.comp_continuousOn hα.continuousOn)
      (fun s hs => by
        have := (hfd s hs).sub_const 1
        convert this using 1
        by_cases hcs : S.c a (α s) = 0
        · simp [hcs]
        · simp only [Function.comp_apply]; rw [L.face _ (S.c_ne hcs).1, hz]; ring)
      (by simp only [hf, hα.1]; rw [← sub_eq_zero] at h1; exact h1) 1 h1I
    exact sub_eq_zero.1 this

end Setup

end CtrlIso

open CtrlIso in
/-- **`LocTrivHypF` from controlled lifts.** -/
theorem locTrivHypF_of_ctrlLift {𝔇 : CubeDatum} (h : CtrlLiftHyp 𝔇) : LocTrivHypF 𝔇 := by
  obtain ⟨E, hE, hlift⟩ := h
  refine ⟨E, hE, fun s₀ hs₀ => ?_⟩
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
    have := hz.1.2; simp only [Set.mem_ofPred_eq, h0, norm_zero, mul_zero] at this; linarith⟩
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
    exact ⟨S.mem_Y hα (hKY hy) ⟨zero_le_one, le_rfl⟩, fun j ε hε hj => S.faceF hα (hKY hy) j ε hε hj,
      fun u hu => S.fibre hα (hKY hy) ha hyM hu⟩

/-- **Face-wise local triviality holds for every cube datum.** -/
theorem locTrivHypF (𝔇 : CubeDatum) : LocTrivHypF 𝔇 :=
  locTrivHypF_of_ctrlLift (WKOS.ctrlLiftHyp 𝔇)

end SemialgMoments.ArithVar.VarN
