module

public import SemialgMoments.New.OneVarRegGrowth
public import SemialgMoments.Monodromy.General

/-!
# Regular singularities, IV: uniformly bounded branches have moderate growth

`modGrowth_of_envelope`: let `g` be a germ which continues along all paths avoiding the finite
set `S`, and suppose that the values of *all* its continuations are bounded by a function `Φ` of
the end point alone (an *envelope*; e.g. the Cauchy bound for the roots of a polynomial, for an
algebraic function), `Φ` being `O(|z - s| ^ (-N))` at the points of `S` and `O(|z| ^ N)` at
infinity.  Then `g` has moderate growth (`ModGrowth`), derivatives included.

Proof.  Fix a branch `k` at a point `z₂`.  On a disc around `z₂` not meeting `S` the branch
extends to a holomorphic function (`exists_extension_of_pathIndep`; independence of the path in
the disc is the monodromy theorem, `Monodromy.monodromy_theorem`, for the straight homotopy),
which is bounded by the envelope; the derivatives at `z₂` are bounded by the Cauchy estimates.
-/

@[expose] public section
noncomputable section

open Filter Topology Metric Set unitInterval Polynomial

namespace SemialgMoments.OneVar

open Monodromy BranchClaim

variable {S : Set ℂ} {t₀ : ℂ}

/-- A branch of a path-continuable germ is path-continuable. -/
theorem PathCont.transport {g : GermAt t₀} (hg : PathCont S t₀ g) {b : ℂ} {γ : Path t₀ b}
    (hγ : ∀ t, γ t ∉ S) {h : GermAt b} (hh : PCont γ g h) : PathCont S b h := by
  intro c δ hδ
  obtain ⟨m, hm⟩ := hg c (γ.trans δ) (path_trans_avoid (U := Sᶜ) hγ hδ)
  obtain ⟨m', hm1, hm2⟩ := hm.split
  rw [hm1.unique hh] at hm2
  exact ⟨m, hm2⟩

/-- The values of all continuations of `g` are bounded by `Φ`. -/
def Envelope (S : Set ℂ) (t₀ : ℂ) (g : GermAt t₀) (Φ : ℂ → ℝ) : Prop :=
  ∀ (b : ℂ) (γ : Path t₀ b), (∀ t, γ t ∉ S) → ∀ f : ℂ → ℂ,
    PCont γ g ((f : ℂ → ℂ) : GermAt b) → ‖f b‖ ≤ Φ b

theorem Envelope.transport {g : GermAt t₀} {Φ : ℂ → ℝ} (he : Envelope S t₀ g Φ)
    (hg : PathCont S t₀ g) {b : ℂ} {γ : Path t₀ b} (hγ : ∀ t, γ t ∉ S) {h : GermAt b}
    (hh : PCont γ g h) : Envelope S b h Φ := by
  intro c δ hδ f hf
  have hav := path_trans_avoid (U := Sᶜ) hγ hδ
  obtain ⟨m, hm⟩ := hg c (γ.trans δ) hav
  obtain ⟨m', hm1, hm2⟩ := hm.split
  rw [hm1.unique hh] at hm2
  rw [hm2.unique hf] at hm
  exact he c _ hav f hm

/-- **Independence of the path in a convex set** (monodromy theorem). -/
theorem pathIndep_convex {Ω : Set ℂ} (hΩ : Convex ℝ Ω) (hΩS : Ω ⊆ Sᶜ) {z : ℂ} {k : GermAt z}
    (hk : PathCont S z k) (c : ℂ) (δ δ' : Path z c) (hδ : ∀ t, δ t ∈ Ω) (hδ' : ∀ t, δ' t ∈ Ω)
    (m m' : GermAt c) (hm : PCont δ k m) (hm' : PCont δ' k m') : m = m' := by
  set H : I × I → ℂ := fun x => δ x.2 + (x.1 : ℝ) • (δ' x.2 - δ x.2) with hHdef
  have hH : Continuous H := by
    have h1 : Continuous fun x : I × I => δ x.2 := δ.continuous.comp continuous_snd
    have h2 : Continuous fun x : I × I => δ' x.2 := δ'.continuous.comp continuous_snd
    have h3 : Continuous fun x : I × I => ((x.1 : ℝ)) :=
      continuous_subtype_val.comp continuous_fst
    exact h1.add (h3.smul (h2.sub h1))
  have hmem : ∀ s t, H (s, t) ∈ Ω := fun s t => hΩ.add_smul_sub_mem (hδ t) (hδ' t) s.2
  let P : I → Path z c := fun s =>
    { toFun := fun t => H (s, t)
      continuous_toFun := hH.comp (Continuous.prodMk_right s)
      source' := by simp [hHdef]
      target' := by simp [hHdef] }
  have hex : ∀ s, ∃ F : I → ℂ → ℂ, IsContinuation (fun t => H (s, t)) F ∧
      ((F 0 : ℂ → ℂ) : GermAt z) = k := by
    intro s
    obtain ⟨h, F, hF, hF0, -⟩ := hk c (P s) fun t => hΩS (hmem s t)
    exact ⟨F, hF, hF0⟩
  choose F hF hF0 using hex
  have h00 : H (0, 0) = z := by simp [hHdef]
  have h01 : H (0, 1) = c := by simp [hHdef]
  have key := monodromy_theorem hH hF (fun s => by simp [hHdef]) (fun s => by simp [hHdef])
    (fun s => by
      rw [h00]
      exact Germ.coe_eq.1 ((hF0 s).trans (hF0 0).symm)) 1
  rw [h01] at key
  have e0 : (fun t => H (0, t)) = δ := by funext t; simp [hHdef]
  have e1 : (fun t => H (1, t)) = δ' := by funext t; simp [hHdef]
  have c0 : PCont δ k ((F 0 1 : ℂ → ℂ) : GermAt c) := ⟨F 0, e0 ▸ hF 0, hF0 0, rfl⟩
  have c1 : PCont δ' k ((F 1 1 : ℂ → ℂ) : GermAt c) := ⟨F 1, e1 ▸ hF 1, hF0 1, rfl⟩
  rw [hm.unique c0, hm'.unique c1]
  exact (Germ.coe_eq.2 key).symm

/-- **Cauchy estimate for a branch**, from an envelope on a disc. -/
theorem jet_bound_of_envelope {g : GermAt t₀} (hc : PathCont S t₀ g) {Φ : ℂ → ℝ}
    (henv : Envelope S t₀ g Φ) {z₁ : ℂ} {γ : Path t₀ z₁} (hγ : ∀ t, γ t ∉ S) {h : GermAt z₁}
    (hh : PCont γ g h) {z₂ : ℂ} (hseg : ∀ t, segPath z₁ z₂ t ∉ S) {K : I → ℂ → ℂ}
    (hK : IsContinuation (segPath z₁ z₂) K) (hK0 : ((K 0 : ℂ → ℂ) : GermAt z₁) = h)
    {ρ M : ℝ} (hρ : 0 < ρ) (hΩ : ∀ c, dist c z₂ < 2 * ρ → c ∉ S ∧ Φ c ≤ M) (j : ℕ) :
    ‖iteratedDeriv j (K 1) z₂‖ ≤ j.factorial * M / ρ ^ j := by
  have hk : PCont (segPath z₁ z₂) h ((K 1 : ℂ → ℂ) : GermAt z₂) := ⟨K, hK, hK0, rfl⟩
  have hkc : PathCont S z₂ ((K 1 : ℂ → ℂ) : GermAt z₂) :=
    (hc.transport hγ hh).transport hseg hk
  have hkenv : Envelope S z₂ ((K 1 : ℂ → ℂ) : GermAt z₂) Φ :=
    (henv.transport hc hγ hh).transport (hc.transport hγ hh) hseg hk
  have hΩS : ball z₂ (2 * ρ) ⊆ Sᶜ := fun c hc => (hΩ c (mem_ball.1 hc)).1
  have hcen : z₂ ∈ ball z₂ (2 * ρ) := mem_ball_self (by linarith)
  obtain ⟨G, hGa, hGc⟩ := exists_extension_of_pathIndep (Ω := ball z₂ (2 * ρ)) isOpen_ball
    (g := ((K 1 : ℂ → ℂ) : GermAt z₂))
    (fun b hb => ⟨segPath z₂ b, segPath_mem_of_convex (convex_ball _ _) hcen hb⟩)
    (fun b δ hδ => hkc b δ fun t => hΩS (hδ t))
    (pathIndep_convex (convex_ball _ _) hΩS hkc)
  have hKa : AnalyticAt ℂ (K 1) z₂ := by
    have := hK.analyticAt 1
    rwa [(segPath z₁ z₂).target] at this
  have e : K 1 =ᶠ[𝓝 z₂] G := by
    have h1 := hGc z₂ (Path.refl z₂) fun _ => hcen
    have h2 : PCont (Path.refl z₂) ((K 1 : ℂ → ℂ) : GermAt z₂) ((K 1 : ℂ → ℂ) : GermAt z₂) :=
      PCont.of_analytic _ fun _ => hKa
    exact Germ.coe_eq.1 (h2.unique h1)
  rw [e.iteratedDeriv_eq j]
  have hGb : ∀ c ∈ ball z₂ (2 * ρ), ‖G c‖ ≤ M := fun c hc =>
    (hkenv c (segPath z₂ c)
      (fun t => hΩS (segPath_mem_of_convex (convex_ball _ _) hcen hc t)) G
      (hGc c _ fun t => segPath_mem_of_convex (convex_ball _ _) hcen hc t)).trans
      (hΩ c (mem_ball.1 hc)).2
  have hd : DifferentiableOn ℂ G (ball z₂ (2 * ρ)) := fun c hc =>
    (hGa c hc).differentiableAt.differentiableWithinAt
  exact Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le j hρ
    (hd.diffContOnCl_ball (closedBall_subset_ball (by linarith)))
    fun c hc => hGb c (mem_ball.2 (by rw [mem_sphere.1 hc]; linarith))

/-- **Uniformly bounded branches have moderate growth.** -/
theorem modGrowth_of_envelope (hS : S.Finite) {g : GermAt t₀} (hc : PathCont S t₀ g)
    {Φ : ℂ → ℝ} (henv : Envelope S t₀ g Φ)
    (hfin : ∀ s ∈ S, ∃ (N : ℕ) (C ε : ℝ), 0 < ε ∧
      ∀ z, z ∉ S → dist z s < ε → Φ z ≤ C * (dist z s ^ N)⁻¹)
    (hinf : ∃ (N : ℕ) (C R : ℝ), ∀ z, z ∉ S → R < ‖z‖ → Φ z ≤ C * ‖z‖ ^ N) :
    ModGrowth S t₀ g := by
  refine ⟨fun s hs => ?_, ?_⟩
  · obtain ⟨N₀, C₀, ε₀, hε₀, hΦ⟩ := hfin s hs
    obtain ⟨ε₁, hε₁, hball⟩ : ∃ ε₁ : ℝ, 0 < ε₁ ∧ ∀ z ∈ S, dist z s < ε₁ → z = s := by
      have hcl : IsClosed (S \ {s}) := (hS.subset sdiff_subset).isClosed
      obtain ⟨ε₁, hε₁, hb⟩ := Metric.mem_nhds_iff.1
        (hcl.isOpen_compl.mem_nhds (show s ∈ (S \ {s})ᶜ by simp))
      exact ⟨ε₁, hε₁, fun z hz hd => by_contra fun hne => hb (mem_ball.2 hd) ⟨hz, hne⟩⟩
    refine ⟨min ε₀ ε₁ / 2, by positivity, fun z₁ γ hγ h hh j => ?_⟩
    refine ⟨N₀ + j, j.factorial * (|C₀| * 2 ^ N₀) * 4 ^ j, fun z₂ hz K hK hK0 => ?_⟩
    have hz₂ := segPath_one_mem hz
    have hzs : z₂ ≠ s := fun h => hz₂.2 (h ▸ hs)
    have hd0 : 0 < dist z₂ s := dist_pos.2 hzs
    have hdε : dist z₂ s < min ε₀ ε₁ / 2 := mem_ball.1 hz₂.1
    have hΩ : ∀ c, dist c z₂ < 2 * (dist z₂ s / 4) →
        c ∉ S ∧ Φ c ≤ |C₀| * ((dist z₂ s / 2) ^ N₀)⁻¹ := by
      intro c hc
      have h1 : dist z₂ s ≤ dist z₂ c + dist c s := dist_triangle _ _ _
      have h2 : dist c s ≤ dist c z₂ + dist z₂ s := dist_triangle _ _ _
      rw [dist_comm z₂ c] at h1
      have hlow : dist z₂ s / 2 ≤ dist c s := by linarith
      have hup : dist c s < min ε₀ ε₁ := by linarith
      have hcS : c ∉ S := fun hmem => by
        have := hball c hmem (lt_of_lt_of_le hup (min_le_right _ _))
        rw [this, dist_self] at hlow
        linarith
      refine ⟨hcS, (hΦ c hcS (lt_of_lt_of_le hup (min_le_left _ _))).trans ?_⟩
      have hpos : 0 < (dist z₂ s / 2) ^ N₀ := by positivity
      have hle : (dist c s ^ N₀)⁻¹ ≤ ((dist z₂ s / 2) ^ N₀)⁻¹ :=
        inv_anti₀ hpos (pow_le_pow_left₀ (by positivity) hlow _)
      calc C₀ * (dist c s ^ N₀)⁻¹ ≤ |C₀| * (dist c s ^ N₀)⁻¹ :=
            mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
        _ ≤ |C₀| * ((dist z₂ s / 2) ^ N₀)⁻¹ := mul_le_mul_of_nonneg_left hle (abs_nonneg _)
    have key := jet_bound_of_envelope hc henv hγ hh (fun t => (hz t).2) hK hK0
      (ρ := dist z₂ s / 4) (by positivity) hΩ j
    refine key.trans (le_of_eq ?_)
    show _ = _ * (dist z₂ s ^ (N₀ + j))⁻¹
    rw [div_pow, div_pow, pow_add]
    field_simp
  · obtain ⟨N₀, C₀, R₀, hΦ⟩ := hinf
    obtain ⟨R₁, hR₁⟩ := isBounded_iff_forall_norm_le.1 hS.isBounded
    refine ⟨2 * max (max R₀ R₁) 1, fun z₁ γ hγ h hh j => ?_⟩
    refine ⟨N₀, j.factorial * (|C₀| * 2 ^ N₀) * 2 ^ j, fun z₂ hz K hK hK0 => ?_⟩
    have hz₂ := segPath_one_mem hz
    have hzR : 2 * max (max R₀ R₁) 1 < ‖z₂‖ := hz₂.1
    have hm1 : (1 : ℝ) ≤ max (max R₀ R₁) 1 := le_max_right _ _
    have hm0 : R₀ ≤ max (max R₀ R₁) 1 := (le_max_left _ _).trans (le_max_left _ _)
    have hm2 : R₁ ≤ max (max R₀ R₁) 1 := (le_max_right _ _).trans (le_max_left _ _)
    have hΩ : ∀ c, dist c z₂ < 2 * (‖z₂‖ / 4) → c ∉ S ∧ Φ c ≤ |C₀| * (2 * ‖z₂‖) ^ N₀ := by
      intro c hc
      rw [dist_eq_norm] at hc
      have h1 : ‖z₂‖ ≤ ‖c‖ + ‖c - z₂‖ := by
        have := norm_sub_le c (c - z₂)
        rwa [sub_sub_cancel] at this
      have h2 : ‖c‖ ≤ ‖c - z₂‖ + ‖z₂‖ := by
        have := norm_add_le (c - z₂) z₂
        rwa [sub_add_cancel] at this
      have hlow : max (max R₀ R₁) 1 < ‖c‖ := by linarith
      have hcS : c ∉ S := fun hmem => absurd (hR₁ c hmem) (not_le.2 (lt_of_le_of_lt hm2 hlow))
      refine ⟨hcS, (hΦ c hcS (lt_of_le_of_lt hm0 hlow)).trans ?_⟩
      have hle : ‖c‖ ^ N₀ ≤ (2 * ‖z₂‖) ^ N₀ :=
        pow_le_pow_left₀ (norm_nonneg _) (by linarith) _
      calc C₀ * ‖c‖ ^ N₀ ≤ |C₀| * ‖c‖ ^ N₀ :=
            mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
        _ ≤ |C₀| * (2 * ‖z₂‖) ^ N₀ := mul_le_mul_of_nonneg_left hle (abs_nonneg _)
    have hρ : 0 < ‖z₂‖ / 4 := by linarith
    have key := jet_bound_of_envelope hc henv hγ hh (fun t => (hz t).2) hK hK0
      (ρ := ‖z₂‖ / 4) hρ hΩ j
    refine key.trans ?_
    rw [div_le_iff₀ (pow_pos hρ j)]
    have h1 : (1 : ℝ) ≤ (2 * (‖z₂‖ / 4)) ^ j := one_le_pow₀ (by linarith)
    have h0 : 0 ≤ (j.factorial : ℝ) * (|C₀| * (2 * ‖z₂‖) ^ N₀) := by positivity
    calc (j.factorial : ℝ) * (|C₀| * (2 * ‖z₂‖) ^ N₀)
        ≤ (j.factorial : ℝ) * (|C₀| * (2 * ‖z₂‖) ^ N₀) * (2 * (‖z₂‖ / 4)) ^ j :=
          le_mul_of_one_le_right h0 h1
      _ = j.factorial * (|C₀| * 2 ^ N₀) * 2 ^ j * ‖z₂‖ ^ N₀ * (‖z₂‖ / 4) ^ j := by
          rw [mul_pow, mul_pow]; ring

end SemialgMoments.OneVar

end
end
