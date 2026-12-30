module

public import SemialgMoments.New.ArithVarLeraySys
public import SemialgMoments.New.ArithVarLerayLift
public import SemialgMoments.New.ArithVarLerayTent
public import SemialgMoments.New.ArithVarLerayAnalytic

/-!
# Extending a path on an algebraic curve to a continuous family of paths

`exists_fam_ext`: near a good parameter `t₀`, every path on the curve over a parameter `s` close
to `t₀` (avoiding the roots of `B`, with end points at roots of `E`) is the member at `s` of a
family of paths `IsFam 𝒟 (ball t₀ r) γ`.

The `x`-projection of the family is obtained by a tent isotopy moving the roots of `B` and `E`
along their local branches; the `w`-coordinate is obtained by lifting, starting from the local
branch of `F` through the initial point.
-/

@[expose] public section
noncomputable section

open Filter Topology Set Polynomial unitInterval Problem26
open OAI.NumberTheory.Transcendence

namespace SemialgMoments.ArithVar.Leray

open SemialgMoments.OneVar SemialgMoments.Monodromy SemialgMoments.ArithVar.Two

/-- A simple root of `P(s, e(s), ·)` continues to a continuous root of `P(z, e(z), ·)`. -/
theorem exists_root_cont {𝒟 : PerDatum} {s : ℂ} (hs : 𝒟.Good s) {e : ℂ → ℂ}
    (he : ContinuousAt e s) (hB : bev 𝒟.B s (e s) ≠ 0) {w : ℂ}
    (hw : Two.evC 𝒟.P ((s, e s), w) = 0) :
    ∃ u : ℂ → ℂ, ContinuousAt u s ∧ u s = w ∧ ∀ᶠ z in 𝓝 s, Two.evC 𝒟.P ((z, e z), u z) = 0 := by
  have hd := evC_derivative_ne_zero (hs.curve _ hB) hw
  obtain ⟨N, hN, huN, M, hM, g, hg, h1, h2⟩ := exists_local_graphC 𝒟.P ((s, e s), w) hw hd
  obtain ⟨hsM, hgs⟩ := h1 _ huN hw
  have hc1 : ContinuousAt (fun z => (z, e z)) s := continuousAt_id.prodMk he
  have hu : ContinuousAt (fun z => g (z, e z)) s :=
    (hg.continuousAt (hM.mem_nhds hsM)).comp (f := fun z => (z, e z)) hc1
  refine ⟨fun z => g (z, e z), hu, hgs, ?_⟩
  have hc2 : ContinuousAt (fun z => ((z, e z), g (z, e z))) s := hc1.prodMk hu
  have hN' : ∀ᶠ z in 𝓝 s, ((z, e z), g (z, e z)) ∈ N := by
    refine hc2.eventually_mem (hN.mem_nhds ?_)
    simp only [hgs]; exact huN
  have hM' : ∀ᶠ z in 𝓝 s, (z, e z) ∈ M := hc1.eventually_mem (hM.mem_nhds hsM)
  filter_upwards [hN', hM'] with z hzN hzM
  exact (h2 _ hzM hzN).1

theorem exists_fam_ext {𝒟 : PerDatum} {t₀ : ℂ} (hΩ : ∀ᶠ z in 𝓝 t₀, 𝒟.Good z) :
    ∃ r > 0, ∀ s ∈ Metric.ball t₀ r, ∀ c : I → ℂ × ℂ, Continuous c →
      (∀ τ, Two.evC 𝒟.P ((s, (c τ).1), (c τ).2) = 0) → (∀ τ, bev 𝒟.B s (c τ).1 ≠ 0) →
      bev 𝒟.E s (c 0).1 = 0 → bev 𝒟.E s (c 1).1 = 0 →
      ∃ γ : ℂ → I → ℂ × ℂ, IsFam 𝒟 (Metric.ball t₀ r) γ ∧ γ s = c := by
  classical
  have hg0 : 𝒟.Good t₀ := hΩ.self_of_nhds
  obtain ⟨LB⟩ : Nonempty (LocalBranches (toC 𝒟.B) t₀) := ⟨localBranches hg0.regB⟩
  obtain ⟨LE⟩ : Nonempty (LocalBranches (toC 𝒟.E) t₀) := ⟨localBranches hg0.regE⟩
  obtain ⟨LF⟩ : Nonempty (LocalBranches (toC 𝒟.F) t₀) := ⟨localBranches hg0.regF⟩
  have hBr : ∀ z ∈ Metric.ball t₀ LB.ε, ∀ j, bev 𝒟.B z (LB.φ j z) = 0 := fun z hz j => by
    rw [← toC_eval]; exact LB.root z hz j
  have hEr : ∀ z ∈ Metric.ball t₀ LE.ε, ∀ j, bev 𝒟.E z (LE.φ j z) = 0 := fun z hz j => by
    rw [← toC_eval]; exact LE.root z hz j
  set nB := (toC 𝒟.B).natDegree
  set nE := (toC 𝒟.E).natDegree
  set n := nB + nE with hn
  obtain ⟨p, hp⟩ : ∃ p : Fin n → ℂ → ℂ, p = Fin.append LB.φ LE.φ := ⟨_, rfl⟩
  have hpL : ∀ j, p (Fin.castAdd nE j) = LB.φ j := fun j => by rw [hp, Fin.append_left]
  have hpR : ∀ j, p (Fin.natAdd nB j) = LE.φ j := fun j => by rw [hp, Fin.append_right]
  -- the centres are distinct at `t₀`
  have hpinj : ∀ i j, i ≠ j → p i t₀ ≠ p j t₀ := by
    intro i j
    induction i using Fin.addCases with
    | left i =>
      induction j using Fin.addCases with
      | left j =>
        rw [hpL, hpL]; intro h1 h2
        exact h1 (congrArg _ (LB.inj t₀ LB.center_mem h2))
      | right j =>
        rw [hpL, hpR]; intro _ h2
        exact hg0.disj _ (hBr t₀ LB.center_mem i) (h2 ▸ hEr t₀ LE.center_mem j)
    | right i =>
      induction j using Fin.addCases with
      | left j =>
        rw [hpL, hpR]; intro _ h2
        exact hg0.disj _ (hBr t₀ LB.center_mem j) (h2 ▸ hEr t₀ LE.center_mem i)
      | right j =>
        rw [hpR, hpR]; intro h1 h2
        exact h1 (congrArg _ (LE.inj t₀ LE.center_mem h2))
  have hδev : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ i j, i ≠ j → δ ≤ ‖p i t₀ - p j t₀‖ := by
    refine eventually_all.2 fun i => eventually_all.2 fun j => ?_
    by_cases hij : i = j
    · exact Eventually.of_forall fun _ h => (h hij).elim
    · have hpos : 0 < ‖p i t₀ - p j t₀‖ := norm_pos_iff.2 (sub_ne_zero.2 (hpinj i j hij))
      exact (Filter.Eventually.filter_mono nhdsWithin_le_nhds
        (show ∀ᶠ δ in 𝓝 (0 : ℝ), δ < ‖p i t₀ - p j t₀‖ from Iio_mem_nhds hpos)).mono
          fun δ h _ => le_of_lt h
  obtain ⟨δ, hδsep, hδ⟩ := (hδev.and self_mem_nhdsWithin).exists
  have hδ0 : (0 : ℝ) < δ := hδ
  set ρ : ℝ := δ / 4 with hρdef
  have hρ : 0 < ρ := by positivity
  set η : ℝ := ρ / (2 * ((n : ℝ) + 1)) with hηdef
  have hη : 0 < η := by positivity
  have hη2 : 2 * η ≤ ρ := by
    rw [hηdef, mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
  have hηn : (n : ℝ) * (2 * η) < ρ := by
    rw [hηdef, mul_div_assoc', mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith
  have hpcont : ∀ i, ContinuousAt (p i) t₀ := by
    intro i
    induction i using Fin.addCases with
    | left j => rw [hpL]; exact (LB.analytic j t₀ LB.center_mem).continuousAt
    | right j => rw [hpR]; exact (LE.analytic j t₀ LE.center_mem).continuousAt
  have hmove : ∀ᶠ z in 𝓝 t₀, ∀ i, ‖p i z - p i t₀‖ < η := by
    refine eventually_all.2 fun i => ?_
    filter_upwards [(hpcont i).eventually_mem (Metric.ball_mem_nhds _ hη)] with z hz
    rwa [Metric.mem_ball, dist_eq_norm] at hz
  have hbB : ∀ᶠ z in 𝓝 t₀, z ∈ Metric.ball t₀ LB.ε := Metric.ball_mem_nhds _ LB.pos
  have hbE : ∀ᶠ z in 𝓝 t₀, z ∈ Metric.ball t₀ LE.ε := Metric.ball_mem_nhds _ LE.pos
  have hbF : ∀ᶠ z in 𝓝 t₀, z ∈ Metric.ball t₀ LF.ε := Metric.ball_mem_nhds _ LF.pos
  obtain ⟨r, hr, hH⟩ := Metric.eventually_nhds_iff_ball.1
    (hΩ.and (hbB.and (hbE.and (hbF.and hmove))))
  refine ⟨r, hr, ?_⟩
  intro s hs c hc hcurve havoid hE0 hE1
  set U := Metric.ball t₀ r with hU
  have hUB : U ⊆ Metric.ball t₀ LB.ε := fun z hz => (hH z hz).2.1
  have hUE : U ⊆ Metric.ball t₀ LE.ε := fun z hz => (hH z hz).2.2.1
  have hUF : U ⊆ Metric.ball t₀ LF.ε := fun z hz => (hH z hz).2.2.2.1
  have hUg : ∀ z ∈ U, 𝒟.Good z := fun z hz => (hH z hz).1
  have hUm : ∀ z ∈ U, ∀ i, ‖p i z - p i t₀‖ < η := fun z hz => (hH z hz).2.2.2.2
  have hpc : ∀ i, ContinuousOn (p i) U := by
    intro i
    induction i using Fin.addCases with
    | left j => rw [hpL]; exact (LB.continuousOn j).mono hUB
    | right j => rw [hpR]; exact (LE.continuousOn j).mono hUE
  -- the tent isotopy
  obtain ⟨d, hd⟩ : ∃ d : ℂ → Fin n → ℂ, d = fun z i => p i z - p i s := ⟨_, rfl⟩
  obtain ⟨ψ, hψ⟩ : ∃ ψ : ℂ → ℂ → ℂ, ψ = fun z => tentMove (fun i => p i s) (d z) ρ :=
    ⟨_, rfl⟩
  have hsep : ∀ i j, i ≠ j → ρ ≤ ‖p i s - p j s‖ := by
    intro i j hij
    have h1 : ‖p i t₀ - p j t₀‖ ≤ ‖p i s - p j s‖ + ‖p i s - p i t₀‖ + ‖p j s - p j t₀‖ := by
      calc ‖p i t₀ - p j t₀‖ = ‖(p i s - p j s) - (p i s - p i t₀) + (p j s - p j t₀)‖ := by
            congr 1; ring
        _ ≤ _ := (norm_add_le _ _).trans (add_le_add_left (norm_sub_le _ _) _)
    have := hδsep i j hij
    have := hUm s hs i
    have := hUm s hs j
    rw [hρdef]; linarith
  have hdsum : ∀ z ∈ U, ∑ i, ‖d z i‖ < ρ := by
    intro z hz
    have h1 : ∀ i, ‖d z i‖ ≤ 2 * η := by
      intro i
      rw [hd]
      calc ‖p i z - p i s‖ = ‖(p i z - p i t₀) - (p i s - p i t₀)‖ := by congr 1; ring
        _ ≤ ‖p i z - p i t₀‖ + ‖p i s - p i t₀‖ := norm_sub_le _ _
        _ ≤ 2 * η := by linarith [hUm z hz i, hUm s hs i]
    calc ∑ i, ‖d z i‖ ≤ ∑ _i : Fin n, 2 * η := Finset.sum_le_sum fun i _ => h1 i
      _ = (n : ℝ) * (2 * η) := by simp
      _ < ρ := hηn
  have hψc : ∀ z, ∀ i, ψ z (p i s) = p i z := by
    intro z i
    rw [hψ]
    have := tentMove_center (c := fun i => p i s) (d z) hρ hsep i
    refine this.trans ?_
    simp only [hd]; ring
  have hψinj : ∀ z ∈ U, Function.Injective (ψ z) := fun z hz => by
    rw [hψ]; exact tentMove_injective _ _ hρ (hdsum z hz)
  have hψs : ∀ x, ψ s x = x := by
    intro x
    have : d s = 0 := by rw [hd]; funext i; simp
    rw [hψ]; show tentMove _ (d s) ρ x = x; rw [this]; exact tentMove_zero _ _ _
  -- the parameter space
  let T := U
  have hdc : Continuous (fun z : T => d z.1) := by
    rw [hd]
    exact continuous_pi fun i =>
      ((hpc i).comp_continuous continuous_subtype_val fun z => z.2).sub continuous_const
  have hψcont : Continuous (fun q : T × ℂ => ψ q.1.1 q.2) := by
    rw [hψ]
    exact (continuous_tentMove (fun i => p i s) ρ).comp
      ((hdc.comp continuous_fst).prodMk continuous_snd)
  have hxcont : Continuous (fun q : T × I => ψ q.1.1 (c q.2).1) :=
    hψcont.comp (continuous_fst.prodMk ((continuous_fst.comp hc).comp continuous_snd))
  -- avoiding the roots of `B`
  have havz : ∀ z ∈ U, ∀ τ, bev 𝒟.B z (ψ z (c τ).1) ≠ 0 := by
    intro z hz τ h
    obtain ⟨j, hj⟩ := LB.exists_eq (hUB hz) (by rw [toC_eval]; exact h)
    rw [← hpL, ← hψc z] at hj
    have := hψinj z hz hj
    rw [hpL] at this
    exact havoid τ (this ▸ hBr s (hUB hs) j)
  have hregz : ∀ z ∈ U, ∀ τ, ψ z (c τ).1 ∈ Regular (spec3C 𝒟.P z) := fun z hz τ =>
    (hUg z hz).curve _ (havz z hz τ)
  -- end points
  have hend : ∀ τ, bev 𝒟.E s (c τ).1 = 0 →
      ∃ i, (c τ).1 = LE.φ i s ∧ ∀ z, ψ z (c τ).1 = LE.φ i z := by
    intro τ h
    obtain ⟨i, hi⟩ := LE.exists_eq (hUE hs) (by rw [toC_eval]; exact h)
    refine ⟨i, hi, fun z => ?_⟩
    rw [hi, ← hpR, hψc]
  obtain ⟨i0, hi0s, hi0⟩ := hend 0 hE0
  obtain ⟨i1, -, hi1⟩ := hend 1 hE1
  -- the initial `w`-value
  have hF0 : bev 𝒟.F s (c 0).2 = 0 := (hUg s hs).endF _ _ hE0 (hcurve 0)
  obtain ⟨k, hk⟩ := LF.exists_eq (hUF hs) (by rw [toC_eval]; exact hF0)
  have hroot0 : ∀ z ∈ U, Two.evC 𝒟.P ((z, LE.φ i0 z), LF.φ k z) = 0 := by
    have hB0 : bev 𝒟.B s (LE.φ i0 s) ≠ 0 := hi0s ▸ havoid 0
    have hw0 : Two.evC 𝒟.P ((s, LE.φ i0 s), (c 0).2) = 0 := hi0s ▸ hcurve 0
    obtain ⟨u, hu, hus, huev⟩ := exists_root_cont (hUg s hs)
      (LE.analytic i0 s (hUE hs)).continuousAt hB0 hw0
    have hne : ∀ᶠ z in 𝓝 s, ∀ j, j ≠ k → u z ≠ LF.φ j z := by
      refine eventually_all.2 fun j => ?_
      by_cases hjk : j = k
      · exact Eventually.of_forall fun _ h => (h hjk).elim
      · have hcj : ContinuousAt (fun z => u z - LF.φ j z) s :=
          hu.sub (LF.analytic j s (hUF hs)).continuousAt
        have h0 : u s - LF.φ j s ≠ 0 := by
          rw [hus, hk, sub_ne_zero]
          exact fun h => hjk (LF.inj s (hUF hs) h).symm
        filter_upwards [hcj.eventually_ne h0] with z hz _
        exact sub_ne_zero.1 hz
    have hloc : (fun z => Two.evC 𝒟.P ((z, LE.φ i0 z), LF.φ k z)) =ᶠ[𝓝 s] 0 := by
      filter_upwards [huev, hne, Metric.isOpen_ball.mem_nhds hs] with z hz1 hz2 hz3
      have hEz : bev 𝒟.E z (LE.φ i0 z) = 0 := hEr z (hUE hz3) i0
      have hFz : bev 𝒟.F z (u z) = 0 := (hUg z hz3).endF _ _ hEz hz1
      obtain ⟨j, hj⟩ := LF.exists_eq (hUF hz3) (by rw [toC_eval]; exact hFz)
      by_cases hjk : j = k
      · subst hjk; rw [← hj]; exact hz1
      · exact (hz2 j hjk hj).elim
    have han : AnalyticOnNhd ℂ (fun z => Two.evC 𝒟.P ((z, LE.φ i0 z), LF.φ k z)) U := by
      intro z hz
      exact (analyticAt_evC 𝒟.P _).comp (f := fun z => ((z, LE.φ i0 z), LF.φ k z))
        (AnalyticAt.prod (AnalyticAt.prod analyticAt_id (LE.analytic i0 z (hUE hz)))
          (LF.analytic k z (hUF hz)))
    intro z hz
    exact han.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (convex_ball t₀ r).isPreconnected hs hloc hz
  -- the lift
  obtain ⟨θ, hθc, hθroot, hθ0⟩ := exists_continuous_lift_param (T := T) 𝒟.P
    (fun z => z.1) continuous_subtype_val (fun z τ => ψ z.1 (c τ).1) hxcont
    (fun z τ => hregz z.1 z.2 τ) (fun z => LF.φ k z.1)
    ((LF.continuousOn k).comp_continuous continuous_subtype_val fun z => hUF z.2)
    (fun z => by rw [hi0]; exact hroot0 z.1 z.2)
  let γ : ℂ → I → ℂ × ℂ := fun z τ =>
    if h : z ∈ U then (ψ z (c τ).1, θ ⟨z, h⟩ τ) else c τ
  have hγU : ∀ z (h : z ∈ U) τ, γ z τ = (ψ z (c τ).1, θ ⟨z, h⟩ τ) := fun z h τ => by
    simp only [γ, h, dite_true]
  refine ⟨γ, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    change Continuous (fun q : ↥(U ×ˢ (univ : Set I)) => γ (q : ℂ × I).1 (q : ℂ × I).2)
    have e : (fun q : ↥(U ×ˢ (univ : Set I)) => γ (q : ℂ × I).1 (q : ℂ × I).2) =
        (fun q : T × I => (ψ q.1.1 (c q.2).1, θ q.1 q.2)) ∘
          (fun q : (U ×ˢ (univ : Set I)) => ((⟨q.1.1, q.2.1⟩ : T), q.1.2)) := by
      funext q
      exact hγU _ _ _
    rw [e]
    refine (hxcont.prodMk hθc).comp ?_
    exact ((continuous_fst.comp continuous_subtype_val).subtype_mk _).prodMk
      (continuous_snd.comp continuous_subtype_val)
  · intro z hz τ
    rw [hγU z hz]; exact hθroot ⟨z, hz⟩ τ
  · intro z hz τ
    rw [hγU z hz]; exact havz z hz τ
  · intro z hz
    rw [hγU z hz, hi0]; exact hEr z (hUE hz) i0
  · intro z hz
    rw [hγU z hz, hi1]; exact hEr z (hUE hz) i1
  · -- `γ s = c`
    have hγs : γ s = fun τ => ((c τ).1, θ ⟨s, hs⟩ τ) := by
      funext τ; rw [hγU s hs, hψs]
    rw [hγs]
    have hθs : Continuous (θ ⟨s, hs⟩) := hθc.comp (Continuous.prodMk_right _)
    refine path_eq_of_proj_eq (p := spec3C 𝒟.P s) ((continuous_fst.comp hc).prodMk hθs) hc
      (fun τ => ⟨?_, ?_⟩) (fun τ => ⟨?_, ?_⟩) (fun _ => rfl) ?_
    · exact (hUg s hs).curve _ (havoid τ)
    · have := hθroot ⟨s, hs⟩ τ
      simp only [hψs] at this
      exact this
    · exact (hUg s hs).curve _ (havoid τ)
    · exact hcurve τ
    · show ((c 0).1, θ ⟨s, hs⟩ 0) = c 0
      rw [hθ0]; exact Prod.ext rfl hk.symm

end SemialgMoments.ArithVar.Leray
