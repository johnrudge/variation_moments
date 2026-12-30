module

public import SemialgMoments.Families.SingPairing
public import SemialgMoments.Families.ContinuationLit

/-!
# Proposition `continuation` on singular homology

As `HomTransport.continuation_lit`, with `Λ^j_s = H_{q_j+1}(Y_j ∖ F_s, D_j ∖ F_s; ℤ)` the singular
homology (`LamS`), transport in the sense of `IsTransportS` (deformation through maps of pairs),
and the pairing `pairCS` on singular homology.

A transport in the old sense (locally one fixed smooth relative cycle) gives one in the singular
sense (`isTransportS_of_isTransport`), with the deformation `Ψ = id`.
-/

open Filter Topology Metric Set unitInterval

@[expose] public section
noncomputable section

namespace SemialgMoments.ArithVar.VarN.RayTop.Sing

open CubeDatum TrivChains CubHom Monodromy HomTransport

variable {𝔇 : CubeDatum}

theorem suppIn_SC_of_YF {r : ℕ} {Z : Chain r 𝔇.N} {s : ℂ} (h : SuppIn Z (HomTransport.YF 𝔇 s)) :
    SuppIn Z (SC 𝔇 s) := by rwa [YF_eq] at h

theorem suppIn_DSC_of_DF {r : ℕ} {Z : Chain r 𝔇.N} {s : ℂ} (h : SuppIn Z (HomTransport.DF 𝔇 s)) :
    SuppIn Z (𝔇.D ∩ SC 𝔇 s) := fun c hc =>
  ⟨(h c hc).1, fun x hx => ⟨((h c hc).2 x hx).1,
    mem_SC_of_eval_ne ((h c hc).2 x hx).1.1 ((h c hc).2 x hx).2⟩⟩

theorem smoothRelD_of_CRel {s : ℂ} {Z : Chain (𝔇.q + 1) 𝔇.N} (h : Z ∈ CRel 𝔇 s) :
    SmoothRelD 𝔇 (𝔇.q + 1) Z (SC 𝔇 s) :=
  ⟨suppIn_SC_of_YF h.1, bdry Z, 0, by rw [add_zero], suppIn_DSC_of_DF h.2, suppIn_zeroS _,
    by simp⟩

theorem ΦS_mem_of_CRel {s : ℂ} {Z : Chain (𝔇.q + 1) 𝔇.N} (h : Z ∈ CRel 𝔇 s) :
    ΦS (SC 𝔇 s) Z ∈ ZS (SC 𝔇 s) 𝔇.D (𝔇.q + 1) := relD_smooth_mem (smoothRelD_of_CRel h)

theorem ΦS_sub_mem_of_BRel {s : ℂ} {Z Z' : Chain (𝔇.q + 1) 𝔇.N} (h : Z - Z' ∈ BRel 𝔇 s) :
    ΦS (SC 𝔇 s) Z - ΦS (SC 𝔇 s) Z' ∈ relBnd (Tsub (SC 𝔇 s) 𝔇.D) (𝔇.q + 1) := by
  obtain ⟨e, d, he, hd, heq⟩ := h
  rw [← map_sub, heq, show bdry e + d = bdry e + d + 0 by rw [add_zero]]
  refine ΦS_relBnd (allGoodS_of_suppInC (suppInC_of_suppIn (suppIn_SC_of_YF he)))
    (fun c hc => ?_) (fun c hc => by simp at hc)
  have h' := suppIn_DSC_of_DF hd c hc
  exact ⟨h'.1.continuous.continuousOn, fun x hx => ⟨(h'.2 x hx).2, (h'.2 x hx).1⟩⟩

/-- **An old transport gives a singular one.** -/
theorem isTransportS_of_isTransport {γ : I → ℂ} {κ : ∀ τ, Lam 𝔇 (γ τ)}
    (hκ : IsTransport 𝔇 γ κ) : ∃ κ' : ∀ τ, LamS 𝔇 (γ τ), IsTransportS 𝔇 γ κ' ∧
      ∀ τ (Z : Chain (𝔇.q + 1) 𝔇.N) (h : Z ∈ CRel 𝔇 (γ τ)), κ τ = cls 𝔇 Z h →
        κ' τ = clsS 𝔇.D (ΦS (SC 𝔇 (γ τ)) Z) (ΦS_mem_of_CRel h) := by
  classical
  choose Z hZ using hκ
  have hself : ∀ τ, ∃ h : Z τ ∈ CRel 𝔇 (γ τ), κ τ = cls 𝔇 (Z τ) h := fun τ => (hZ τ).self_of_nhds
  choose hmem heq using hself
  have hrel : ∀ τ (Z' : Chain (𝔇.q + 1) 𝔇.N) (h : Z' ∈ CRel 𝔇 (γ τ)), κ τ = cls 𝔇 Z' h →
      ΦS (SC 𝔇 (γ τ)) (Z τ) - ΦS (SC 𝔇 (γ τ)) Z' ∈ relBnd (Tsub (SC 𝔇 (γ τ)) 𝔇.D) (𝔇.q + 1) := by
    intro τ Z' h hκZ
    have h1 := (heq τ).symm.trans hκZ
    have h2 : Z τ - Z' ∈ BRel 𝔇 (γ τ) := by
      have := QuotientAddGroup.eq.1 h1
      rw [AddSubgroup.mem_addSubgroupOf] at this
      have e : (-(⟨Z τ, hmem τ⟩ : CRel 𝔇 (γ τ)) + ⟨Z', h⟩ : CRel 𝔇 (γ τ)).1 = -(Z τ - Z') := by
        simp only [AddSubgroup.coe_add, AddSubgroup.coe_neg]; abel
      rw [e] at this
      simpa using (BRel 𝔇 (γ τ)).neg_mem this
    exact ΦS_sub_mem_of_BRel h2
  refine ⟨fun τ => clsS 𝔇.D (ΦS (SC 𝔇 (γ τ)) (Z τ)) (ΦS_mem_of_CRel (hmem τ)), fun τ₀ => ?_,
    fun τ Z' h hκZ => (clsS_eq_iff _ _).2 (hrel τ Z' h hκZ)⟩
  refine ⟨Z τ₀, bdry (Z τ₀), 0, fun _ y => y, fun c hc => ((hmem τ₀).1 c hc).1.continuous.continuousOn,
    fun c hc => ((hmem τ₀).2 c hc).1.continuous.continuousOn, fun c hc => by simp at hc,
    by rw [add_zero], fun c hc => by simp at hc, continuous_snd, fun y => rfl, ?_⟩
  filter_upwards [hZ τ₀] with τ ⟨h, hκτ⟩
  refine ⟨fun y hy => ?_, fun y hy => ?_, ?_⟩
  · rcases hy with hy | hy
    · simp only [chainImg, mem_iUnion] at hy
      obtain ⟨c, hc, x, hx, rfl⟩ := hy
      exact (suppIn_SC_of_YF h.1 c hc).2 x hx
    · simp only [chainImg, mem_iUnion] at hy
      obtain ⟨c, hc, -⟩ := hy
      simp at hc
  · simp only [chainImg, mem_iUnion] at hy
    obtain ⟨c, hc, x, hx, rfl⟩ := hy
    have := (suppIn_DSC_of_DF h.2 c hc).2 x hx
    exact ⟨this.2, this.1⟩
  · have hp : TrivChains.push (fun y : Fin 𝔇.N → ℂ => y) (Z τ₀) = Z τ₀ := push_id _
    refine ⟨by rw [hp]; exact ΦS_mem_of_CRel h, ?_⟩
    simp only [hp]
    exact (clsS_eq_iff _ _).2 (hrel τ (Z τ₀) h hκτ)

/-- **Proposition `continuation`**, on singular homology. -/
theorem continuation_sing {n : ℕ} {M : ℕ → ℂ} (hM : HasPres n M) :
    ∃ (J : ℕ) (𝔇 : Fin J → CubeDatum) (K : ℕ) (c u : Fin K → ℂ) (E : Set ℂ),
      (∀ k, c k ∈ Problem26.KZ.Qbar) ∧ (∀ k, u k ∈ Problem26.KZ.Qbar) ∧ (∀ j, (𝔇 j).q + 1 ≤ n) ∧
      (∀ j, (𝔇 j).Alg) ∧ E.Finite ∧ (∀ a ∈ E, IsAlgebraic ℚ a) ∧ (0 : ℂ) ∈ E ∧
      (∀ k, u k ∈ E) ∧
      -- `G` converges near zero
      (∃ ρ > 0, ∀ t : ℂ, ‖t‖ < ρ → HasSum (fun m => M m * t ^ m) (∑' m, M m * t ^ m)) ∧
      -- near infinity, `H` is the sum of its pieces
      (∃ R : ℝ, ∀ s : ℂ, R < ‖s‖ →
        Hser M s = (∑ k, c k / (s - u k)) + ∑ j, (𝔇 j).per (𝔇 j).σc s) ∧
      -- continuation of `H` along paths in `ℂ ∖ E`, via the transported singular classes
      (∃ R : ℝ, ∀ γ : I → ℂ, Continuous γ → (∀ τ, γ τ ∉ E) → R < ‖γ 0‖ →
        ∃ hσ : ∀ j, ΦS (SC (𝔇 j) (γ 0)) (𝔇 j).σc ∈ ZS (SC (𝔇 j) (γ 0)) (𝔇 j).D ((𝔇 j).q + 1),
          (∃ κ : ∀ j τ, LamS (𝔇 j) (γ τ), (∀ j, IsTransportS (𝔇 j) γ (κ j)) ∧
            ∀ j, κ j 0 = clsS (𝔇 j).D _ (hσ j)) ∧
          ∀ κ : ∀ j τ, LamS (𝔇 j) (γ τ), (∀ j, IsTransportS (𝔇 j) γ (κ j)) →
            (∀ j, κ j 0 = clsS (𝔇 j).D _ (hσ j)) →
            ∃ F : I → ℂ → ℂ, IsContinuation γ F ∧ F 0 =ᶠ[𝓝 (γ 0)] Hser M ∧
              ∀ τ, ((F τ : ℂ → ℂ) : Germ (𝓝 (γ τ)) ℂ) =
                ((fun s => ∑ k, c k / (s - u k) : ℂ → ℂ) : Germ (𝓝 (γ τ)) ℂ) +
                  ∑ j, pairCS (𝔇 j) (γ τ) (κ j τ)) ∧
      -- continuation of `G` in the coordinate `t = 1/s`
      ∀ ρ : ℝ, (∀ t : ℂ, ‖t‖ < ρ → HasSum (fun m => M m * t ^ m) (∑' m, M m * t ^ m)) →
        ∀ γ : I → ℂ, Continuous γ → (∀ τ, γ τ ≠ 0 ∧ ∀ a ∈ E, a ≠ 0 → γ τ ≠ a⁻¹) →
          ‖γ 0‖ < ρ →
          ∃ F : I → ℂ → ℂ, IsContinuation γ F ∧ F 0 =ᶠ[𝓝 (γ 0)] fun t => ∑' m, M m * t ^ m := by
  obtain ⟨J, 𝔇, K, c, u, E, hc, hu, hq, halg, hEf, hEa, h0E, huE, hconv, hinf, ⟨R, hR⟩, ht⟩ :=
    continuation_lit hM
  refine ⟨J, 𝔇, K, c, u, E, hc, hu, hq, halg, hEf, hEa, h0E, huE, hconv, hinf,
    ⟨R, fun γ hγ hγE hRγ => ?_⟩, ht⟩
  obtain ⟨hσ, ⟨κo, hκo, hκo0⟩, hold⟩ := hR γ hγ hγE hRγ
  refine ⟨fun j => ΦS_mem_of_CRel (hσ j), ?_, fun κ hκ hκ0 => ?_⟩
  · -- existence, from the old transports
    have hex := fun j => isTransportS_of_isTransport (hκo j)
    choose κ' hκ' hκ'0 using hex
    exact ⟨κ', hκ', fun j => hκ'0 j 0 _ (hσ j) (hκo0 j)⟩
  · obtain ⟨Fo, hFo, hFo0, hFog⟩ := hold κo hκo hκo0
    have hpair := fun j => pairing_sing hγ (hκ j)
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
    have hgermF : ∀ τ, ((Fc + ∑ j, Fj j τ : ℂ → ℂ) : Germ (𝓝 (γ τ)) ℂ) =
        ((Fc : ℂ → ℂ) : Germ (𝓝 (γ τ)) ℂ) + ∑ j, pairCS (𝔇 j) (γ τ) (κ j τ) := fun τ => by
      change ((Fc : ℂ → ℂ) : Germ (𝓝 (γ τ)) ℂ) + (((∑ j, Fj j τ : ℂ → ℂ)) : Germ _ ℂ) = _
      rw [germ_sum]
      congr 1
      exact Finset.sum_congr rfl fun j _ => hgerm j τ
    refine ⟨fun τ => Fc + ∑ j, Fj j τ,
      (Monodromy.isContinuation_const hFca).add (isContinuation_sum _ fun j _ => hFj j), ?_,
      hgermF⟩
    -- the germ at the start agrees with the old continuation, hence with `H`
    have hg : ((Fc + ∑ j, Fj j 0 : ℂ → ℂ) : Germ (𝓝 (γ 0)) ℂ) = ((Fo 0 : ℂ → ℂ) : Germ _ ℂ) := by
      rw [hgermF, hFog 0]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hκ0 j, hκo0 j, pair_cls,
        pairCS_cls (𝔇 j) _ (smoothRelD_of_CRel (hσ j)) (by rw [sub_self]; exact zero_mem _)]
    exact (Germ.coe_eq.1 hg).trans hFo0

end SemialgMoments.ArithVar.VarN.RayTop.Sing
