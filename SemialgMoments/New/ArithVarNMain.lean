module

public import SemialgMoments.New.ArithVarNHyp

/-!
# `VarInclusion n` for every `n`, from the four classical inputs

**`varInclusion_of_hyps`**: `LiftHyp n`, `LocSysHyp`, `LerayHyp` (for the cube data of dimension
`≤ n`) and `TransportHyp n` imply `VarInclusion n`.

Proved here (paper Section 8.4): the seed (the standard cube avoids `F_s` for `|s|` large, so the
moment series is a `B`-germ near `t = 0`), the passage `t ↔ s = 1/t` and the sum over the pieces of
the local systems (`tSys_branchSys`), the comparison of two branches by the Leray hypothesis applied
to the difference of the two chains (`tSys_diff`), and, through `inTwoPiI_of_branchSys`, the
handling of the two paths of `VarOf` (through singular points as well) and of the ray.
-/

@[expose] public section
noncomputable section

open Filter Topology Metric Set MeasureTheory Problem26

namespace SemialgMoments.ArithVar.VarN

open CubeDatum

/-- A branch system restricts to smaller domains. -/
theorem BranchSys.mono {Ω Ω' : Set ℂ} {B : ℂ → (ℂ → ℂ) → Prop} (h : BranchSys Ω B)
    (hΩ : Ω' ⊆ Ω) : BranchSys Ω' B :=
  ⟨h.congr, fun s₀ hs₀ => h.loc s₀ (hΩ hs₀)⟩

/-! ## Chains: algebra -/

section chains

variable (𝔇 : CubeDatum)

theorem per_sub (Z Z' : Chain (𝔇.q + 1) 𝔇.N) (s : ℂ) :
    𝔇.per (Z - Z') s = 𝔇.per Z s - 𝔇.per Z' s := by
  unfold CubeDatum.per
  rw [Finsupp.sum_sub_index]
  intro c n₁ n₂
  push_cast
  ring

open Classical in
theorem suppIn_sub {q N : ℕ} {Z Z' : Chain q N} {S : Set (Fin N → ℂ)} (h : SuppIn Z S)
    (h' : SuppIn Z' S) : SuppIn (Z - Z') S := by
  intro c hc
  rcases Finset.mem_union.1 (Finsupp.support_sub hc) with hc | hc
  · exact h c hc
  · exact h' c hc

open Classical in
theorem avoids_sub {Z Z' : Chain (𝔇.q + 1) 𝔇.N} {s : ℂ} (h : 𝔇.Avoids Z s)
    (h' : 𝔇.Avoids Z' s) : 𝔇.Avoids (Z - Z') s := by
  filter_upwards [h, h'] with s' h1 h2 c hc
  rcases Finset.mem_union.1 (Finsupp.support_sub hc) with hc | hc
  · exact h1 c hc
  · exact h2 c hc

/-- Two chains homologous to the standard cube: their difference is a relative boundary. -/
theorem homRel_sub {Z Z' : Chain (𝔇.q + 1) 𝔇.N} (h : 𝔇.HomRel Z 𝔇.σc)
    (h' : 𝔇.HomRel Z' 𝔇.σc) :
    ∃ (e : Chain (𝔇.q + 2) 𝔇.N) (d : Chain (𝔇.q + 1) 𝔇.N),
      SuppIn e 𝔇.Y ∧ SuppIn d 𝔇.D ∧ Z - Z' = bdry e + d := by
  obtain ⟨e, d, he, hd, hZ⟩ := h
  obtain ⟨e', d', he', hd', hZ'⟩ := h'
  refine ⟨e - e', d - d', suppIn_sub he he', suppIn_sub hd hd', ?_⟩
  rw [map_sub]
  have : Z - Z' = (Z - 𝔇.σc) - (Z' - 𝔇.σc) := by abel
  rw [this, hZ, hZ']
  abel

/-- The standard cube is a `B`-germ far out. -/
theorem bper_σc_far : ∃ K : ℝ, ∀ w : ℂ, K < ‖w‖ → 𝔇.Bper w (𝔇.per 𝔇.σc) := by
  have hc : ContinuousOn (fun x => MvPolynomial.eval (𝔇.σ x) 𝔇.U) (cube (𝔇.q + 1)) :=
    ((MvPolynomial.continuous_eval 𝔇.U).comp 𝔇.σ_smooth.continuous).continuousOn
  obtain ⟨K, hK⟩ := (isCompact_Icc : IsCompact (cube (𝔇.q + 1))).exists_bound_of_continuousOn hc
  refine ⟨K + 1, fun w hw => ⟨𝔇.σc, ?_, ⟨0, 0, ?_, ?_, by simp⟩, ?_, EventuallyEq.rfl⟩⟩
  · intro c hc'
    have hcσ : c = 𝔇.σ := by
      unfold CubeDatum.σc at hc'
      exact Finset.mem_singleton.1 (Finsupp.support_single_subset hc')
    subst hcσ
    exact ⟨𝔇.σ_smooth, fun x hx => 𝔇.σ_mem x hx⟩
  · intro c hc'; simp at hc'
  · intro c hc'; simp at hc'
  · have hev : ∀ᶠ s' in 𝓝 w, K < ‖s'‖ := by
      exact continuousAt_const.eventually_lt continuous_norm.continuousAt
        (show K < ‖w‖ by linarith)
    filter_upwards [hev] with s' hs' c hc' x hx heq
    have hcσ : c = 𝔇.σ := by
      unfold CubeDatum.σc at hc'
      exact Finset.mem_singleton.1 (Finsupp.support_single_subset hc')
    subst hcσ
    have := hK x hx
    rw [heq] at this
    linarith

end chains

/-! ## The systems in the `t`-plane -/

section tplane

variable {J : ℕ} (𝔇 : Fin J → CubeDatum) (R : ℂ → ℂ)

/-- Branches in the `t`-plane: `R(t) + Σ_j t⁻¹ a_j(1/t)` with `a_j ∈ Bper (𝔇 j)` at `1/t`. -/
def tB (t : ℂ) (f : ℂ → ℂ) : Prop :=
  ∃ a : Fin J → ℂ → ℂ, (∀ j, (𝔇 j).Bper t⁻¹ (a j)) ∧
    f =ᶠ[𝓝 t] fun z => R z + ∑ j, z⁻¹ * a j z⁻¹

/-- Differences in the `t`-plane: `Σ_j t⁻¹ a_j(1/t)` with `a_j ∈ Afib (𝔇 j)` at `1/t`. -/
def tA (t : ℂ) (g : ℂ → ℂ) : Prop :=
  ∃ a : Fin J → ℂ → ℂ, (∀ j, (𝔇 j).Afib t⁻¹ (a j)) ∧
    g =ᶠ[𝓝 t] fun z => ∑ j, z⁻¹ * a j z⁻¹

variable {𝔇 R}

/-- Composition of a germ equality at `t⁻¹` with the inversion. -/
theorem eventuallyEq_comp_inv {t : ℂ} (ht : t ≠ 0) {a a' : ℂ → ℂ} (h : a =ᶠ[𝓝 t⁻¹] a') :
    (fun z => a z⁻¹) =ᶠ[𝓝 t] fun z => a' z⁻¹ :=
  ((continuousAt_inv₀ ht).tendsto).eventually h

/-- **The `t`-plane branch system.** -/
theorem tB_branchSys {Ω : Set ℂ} {E : Fin J → Set ℂ} (hB : ∀ j, BranchSys (E j)ᶜ (𝔇 j).Bper)
    (hR : ∀ z, z ∈ Ω → AnalyticAt ℂ R z) (hΩo : IsOpen Ω) (hΩ : ∀ t ∈ Ω, t ≠ 0 ∧ ∀ j, t⁻¹ ∉ E j) :
    BranchSys Ω (tB 𝔇 R) where
  congr := by
    rintro s f g ⟨a, ha, hf⟩ hfg
    exact ⟨a, ha, hfg.symm.trans hf⟩
  loc := by
    intro s₀ hs₀
    obtain ⟨hs₀0, hs₀E⟩ := hΩ s₀ hs₀
    have hloc := fun j => (hB j).loc s₀⁻¹ (hs₀E j)
    choose r hr hlocr using hloc
    set V : Set ℂ := Ω ∩ {z | z ≠ 0 ∧ ∀ j, z⁻¹ ∈ ball s₀⁻¹ (r j)} with hV
    have hVo : IsOpen V := by
      refine hΩo.inter ?_
      have h1 : IsOpen {z : ℂ | z ≠ 0} := isOpen_ne
      have : {z : ℂ | z ≠ 0 ∧ ∀ j, z⁻¹ ∈ ball s₀⁻¹ (r j)} =
          {z : ℂ | z ≠ 0} ∩ ⋂ j, ({z : ℂ | z ≠ 0} ∩ (fun z : ℂ => z⁻¹) ⁻¹' ball s₀⁻¹ (r j)) := by
        ext z; simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_preimage]
        constructor
        · rintro ⟨h0, h⟩; exact ⟨h0, fun j => ⟨h0, h j⟩⟩
        · rintro ⟨h0, h⟩; exact ⟨h0, fun j => (h j).2⟩
      rw [this]
      exact h1.inter (isOpen_iInter_of_finite fun j =>
        (continuousOn_inv₀.isOpen_inter_preimage h1 isOpen_ball))
    have hs₀V : s₀ ∈ V := ⟨hs₀, hs₀0, fun j => mem_ball_self (hr j)⟩
    obtain ⟨ρ, hρ, hρV⟩ := Metric.isOpen_iff.1 hVo s₀ hs₀V
    refine ⟨ρ, hρ, ?_⟩
    rintro s hs f ⟨a, ha, hf⟩
    have hsV := hρV hs
    have hs0 : s ≠ 0 := hsV.2.1
    have hext := fun j => hlocr j s⁻¹ (hsV.2.2 j) (a j) (ha j)
    choose a' ha'a ha'e ha'B using hext
    refine ⟨fun z => R z + ∑ j, z⁻¹ * a' j z⁻¹, ?_, ?_, ?_⟩
    · intro z hz
      have hzV := hρV hz
      refine (hR z hzV.1).add (Finset.analyticAt_fun_sum _ fun j _ => ?_)
      refine (analyticAt_inv hzV.2.1).mul ?_
      exact (ha'a j z⁻¹ (hzV.2.2 j)).comp (analyticAt_inv hzV.2.1)
    · refine EventuallyEq.symm (hf.trans ?_)
      have := fun j => eventuallyEq_comp_inv hs0 (ha'e j)
      filter_upwards [eventually_all.2 this] with z hz
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hz j]
    · intro s' hs'
      exact ⟨a', fun j => ha'B j s'⁻¹ ((hρV hs').2.2 j), EventuallyEq.rfl⟩

/-- **Comparison of two branches** by the Leray hypothesis. -/
theorem tB_diff {E : Fin J → Set ℂ}
    (hLer : ∀ j, ∀ s ∉ E j, ∀ Z : Chain ((𝔇 j).q + 1) (𝔇 j).N, SuppIn Z (𝔇 j).Y →
      (𝔇 j).Avoids Z s →
      (∃ (e : Chain ((𝔇 j).q + 2) (𝔇 j).N) (d : Chain ((𝔇 j).q + 1) (𝔇 j).N),
        SuppIn e (𝔇 j).Y ∧ SuppIn d (𝔇 j).D ∧ Z = bdry e + d) →
      (𝔇 j).Afib s ((𝔇 j).per Z))
    {s : ℂ} (hs0 : s ≠ 0) (hsE : ∀ j, s⁻¹ ∉ E j) {f g : ℂ → ℂ} (hf : tB 𝔇 R s f)
    (hg : tB 𝔇 R s g) : tA 𝔇 s fun z => f z - g z := by
  obtain ⟨a, ha, hfe⟩ := hf
  obtain ⟨a', ha', hge⟩ := hg
  have key : ∀ j, ∃ b : ℂ → ℂ, (𝔇 j).Afib s⁻¹ b ∧ (fun w => a j w - a' j w) =ᶠ[𝓝 s⁻¹] b := by
    intro j
    obtain ⟨Z, hZY, hZh, hZa, hZe⟩ := ha j
    obtain ⟨Z', hZY', hZh', hZa', hZe'⟩ := ha' j
    refine ⟨(𝔇 j).per (Z - Z'), hLer j s⁻¹ (hsE j) (Z - Z') (suppIn_sub hZY hZY')
      (avoids_sub _ hZa hZa') (homRel_sub _ hZh hZh'), ?_⟩
    filter_upwards [hZe, hZe'] with w h1 h2
    rw [per_sub, h1, h2]
  choose b hb hbe using key
  refine ⟨b, hb, ?_⟩
  have hinv := fun j => eventuallyEq_comp_inv hs0 (hbe j)
  filter_upwards [hfe, hge, eventually_all.2 hinv] with z h1 h2 h3
  rw [h1, h2, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← mul_sub, h3 j]

end tplane

/-! ## The main reduction -/

/-- Membership on a punctured neighbourhood upgrades to germs on a punctured neighbourhood. -/
theorem eventually_nhdsNE_germ {a : ℂ} {P : ℂ → Prop} (h : ∀ᶠ t in 𝓝[≠] a, P t) :
    ∀ᶠ t in 𝓝[≠] a, ∀ᶠ z in 𝓝 t, P z := by
  have h' : ∀ᶠ t in 𝓝 a, t ≠ a → P t := eventually_nhdsWithin_iff.1 h
  have h2 := (eventually_eventually_nhds.2 h').filter_mono (nhdsWithin_le_nhds (s := {a}ᶜ))
  filter_upwards [h2, self_mem_nhdsWithin] with t ht hta
  filter_upwards [ht, continuousAt_id.eventually_ne hta] with z hz hza using hz hza

/-- **`VarInclusion n` from the four classical inputs** (paper, Theorem 5.2 (2)): rectilinearisation
and Lemma lift (`LiftHyp n`), local triviality of the period local system (`LocSysHyp`), the Leray
residue formula (`LerayHyp`) and the transport along the ray (`TransportHyp n`). -/
theorem varInclusion_of_hyps {n : ℕ} (hL : LiftHyp n)
    (hLoc : ∀ 𝔇 : CubeDatum, 𝔇.q + 1 ≤ n → LocSysHyp 𝔇)
    (hLer : ∀ 𝔇 : CubeDatum, 𝔇.q + 1 ≤ n → LerayHyp 𝔇)
    (hT : TransportHyp n) : VarInclusion n := by
  rintro Δ ⟨M, hM, hV⟩
  obtain ⟨J, 𝔇, Pn, Pd, hPd, hdim, halg, hser⟩ := hL M hM
  have hLoc' := fun j => hLoc (𝔇 j) (hdim j)
  have hLer' := fun j => hLer (𝔇 j) (hdim j)
  choose E₁ hE₁ hB using hLoc'
  choose E₂ hE₂ hLe using hLer'
  obtain ⟨ET, hET, hTr⟩ := hT J 𝔇 hdim halg
  set R : ℂ → ℂ := fun z => Pn.eval z / Pd.eval z with hRdef
  set Ω : Set ℂ := {t | t ≠ 0 ∧ Pd.eval t ≠ 0 ∧ t⁻¹ ∉ ET ∧ ∀ j, t⁻¹ ∉ E₁ j ∪ E₂ j} with hΩ
  have hroots : {t : ℂ | Pd.eval t = 0}.Finite := Polynomial.finite_setOfPred_isRoot hPd
  have hinvfin : ∀ S : Set ℂ, S.Finite → {t : ℂ | t⁻¹ ∈ S}.Finite := fun S hS => by
    refine (hS.image fun w => w⁻¹).subset fun t ht => ⟨t⁻¹, ht, inv_inv t⟩
  have hfin : Ωᶜ.Finite := by
    refine ((((finite_singleton (0 : ℂ)).union hroots).union (hinvfin ET hET)).union
      (finite_iUnion fun j => hinvfin _ ((hE₁ j).union (hE₂ j)))).subset ?_
    intro t ht
    simp only [hΩ, mem_compl_iff, mem_ofPred_eq, not_and_or, not_not, not_forall] at ht
    rcases ht with h | h | h | ⟨j, h⟩
    · exact Or.inl (Or.inl (Or.inl h))
    · exact Or.inl (Or.inl (Or.inr h))
    · exact Or.inl (Or.inr h)
    · exact Or.inr (mem_iUnion.2 ⟨j, h⟩)
  have hΩo : IsOpen Ω := by
    have : Ω = (Ωᶜ)ᶜ := (compl_compl Ω).symm
    rw [this]; exact hfin.isClosed.isOpen_compl
  have hR : ∀ z, z ∈ Ω → AnalyticAt ℂ R z := fun z hz =>
    (Polynomial.differentiable Pn).analyticAt z |>.div
      ((Polynomial.differentiable Pd).analyticAt z) hz.2.1
  have hBt : BranchSys Ω (tB 𝔇 R) :=
    tB_branchSys (E := fun j => E₁ j ∪ E₂ j)
      (fun j => (hB j).mono (compl_subset_compl.2 subset_union_left)) hR hΩo
      fun t ht => ⟨ht.1, ht.2.2.2⟩
  -- the seed
  have hfar := fun j => bper_σc_far (𝔇 j)
  choose K hK using hfar
  have hseed : ∀ᶠ t in 𝓝[≠] (0 : ℂ), tB 𝔇 R t fun t => ∑' m, M m * t ^ m := by
    set K' : ℝ := ∑ j, |K j| + 1 with hK'
    have hK'p : 0 < K' := by positivity
    have hKj : ∀ j, K j < K' := fun j => by
      have : |K j| ≤ ∑ j, |K j| :=
        Finset.single_le_sum (f := fun j => |K j|) (fun j _ => abs_nonneg _) (Finset.mem_univ j)
      linarith [le_abs_self (K j)]
    have hsmall : ∀ᶠ t in 𝓝[≠] (0 : ℂ), ‖t‖ < K'⁻¹ := nhdsWithin_le_nhds
      (continuous_norm.continuousAt.eventually_lt continuousAt_const (by simpa using hK'p))
    filter_upwards [eventually_nhdsNE_germ hser, hsmall, self_mem_nhdsWithin] with t ht hts ht0
    refine ⟨fun j => (𝔇 j).per (𝔇 j).σc, fun j => hK j _ ?_, ht⟩
    have ht0' : t ≠ 0 := ht0
    have hnt : 0 < ‖t‖ := norm_pos_iff.2 ht0'
    rw [norm_inv]
    calc K j < K' := hKj j
      _ = (K'⁻¹)⁻¹ := (inv_inv K').symm
      _ < ‖t‖⁻¹ := (inv_lt_inv₀ (inv_pos.2 hK'p) hnt).2 hts
  -- the comparison of two branches
  have hdiff : ∀ s ∈ Ω, ∀ f g : ℂ → ℂ, tB 𝔇 R s f → tB 𝔇 R s g → tA 𝔇 s fun z => f z - g z :=
    fun s hs f g hf hg => tB_diff (E := fun j => E₁ j ∪ E₂ j)
      (fun j s' hs' => hLe j s' fun h => hs' (Or.inr h)) hs.1 hs.2.2.2 hf hg
  have hAc : ∀ {s : ℂ} {g g' : ℂ → ℂ}, tA 𝔇 s g → g =ᶠ[𝓝 s] g' → tA 𝔇 s g' := by
    rintro s g g' ⟨a, ha, hg⟩ he
    exact ⟨a, ha, he.symm.trans hg⟩
  -- the ray
  have hray : ∀ (g : ℂ → ℂ) (x₁ : ℝ), 0 < x₁ → (x₁ : ℂ) ∈ Ω → tA 𝔇 (x₁ : ℂ) g →
      (∀ x : ℝ, 0 < x → x ≤ x₁ → AnalyticAt ℂ g x) → InTwoPiI n fun r => g r := by
    rintro g x₁ hx₁ hxΩ ⟨a, ha, hg⟩ han
    exact hTr x₁ g a hx₁ hxΩ.2.2.1 ha hg han
  exact inTwoPiI_of_branchSys hV hfin hBt hseed hAc hdiff hray

/-- **`∀ n, VarInclusion n`** from the four classical inputs for all cube data. -/
theorem varInclusion_all_of_hyps (hL : ∀ n, LiftHyp n) (hLoc : ∀ 𝔇 : CubeDatum, LocSysHyp 𝔇)
    (hLer : ∀ 𝔇 : CubeDatum, LerayHyp 𝔇) (hT : ∀ n, TransportHyp n) :
    ∀ n, VarInclusion n := fun n =>
  varInclusion_of_hyps (hL n) (fun 𝔇 _ => hLoc 𝔇) (fun 𝔇 _ => hLer 𝔇) (hT n)

end SemialgMoments.ArithVar.VarN
