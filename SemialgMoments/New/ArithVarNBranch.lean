module

public import SemialgMoments.New.ArithVarInclAdm
public import SemialgMoments.New.ArithVarBranches
public import SemialgMoments.New.ArithVarInclSA
public import SemialgMoments.New.BranchClaimStatement

/-!
# `VarInclusion n`: the analytic glue for every `n`

This file isolates the purely analytic part of the proof of `𝒱_n ⊆ 2πi ℐ_{n-1}` (paper, Section
8.4): the handling of the two paths of `VarOf`, which may run through singular points, and the
passage from the difference of the two branches to the ray.  It is stated for an abstract **branch
system** `B` (a local system of germs on a cofinite open set `Ω`, in the paper the germs
`s ↦ ⟨Γ, ω_s⟩` of the periods of the cycles `Γ` homologous to the standard cube) and an abstract
**difference system** `A` (in the paper `2πi` times the fibre periods, paper (4.6)):

* `BranchSys Ω B`: `B` is closed under germ equality and every `B`-germ near a point `s₀ ∈ Ω`
  extends analytically to a fixed disc around `s₀`, with all its germs in `B`;
* `spread_punctured`: a function analytic on a disc whose germ at one point of the punctured disc
  is in `B` has its germ in `B` at every point of the punctured disc;
* `IsContinuation.branch_punctured`: along *any* analytic continuation (also through points of
  `Ωᶜ`), membership in `B` on a punctured neighbourhood of the path point propagates;
* `inTwoPiI_of_branchSys`: if the moment series is in `B` near `0`, two `B`-germs at a point of
  `Ω` differ by an `A`-germ, and `A`-germs at real points continue down the ray into
  `2πi ℐ_{n-1}`, then every element of `𝒱` for the moment sequence is in `2πi ℐ_{n-1}`.

Nothing here is specific to a dimension: `n` only enters through the ray hypothesis.
-/

@[expose] public section
noncomputable section

open Filter Topology Metric Set unitInterval

namespace SemialgMoments.ArithVar.VarN

open SemialgMoments.OneVar Monodromy

/-- A **branch system** on `Ω`: germs (represented by functions) at points of `ℂ`, closed under
germ equality, which form a local system on `Ω`. -/
structure BranchSys (Ω : Set ℂ) (B : ℂ → (ℂ → ℂ) → Prop) : Prop where
  congr : ∀ {s : ℂ} {f g : ℂ → ℂ}, B s f → f =ᶠ[𝓝 s] g → B s g
  loc : ∀ s₀ ∈ Ω, ∃ r > 0, ∀ s ∈ ball s₀ r, ∀ f, B s f →
    ∃ f', AnalyticOnNhd ℂ f' (ball s₀ r) ∧ f' =ᶠ[𝓝 s] f ∧ ∀ s' ∈ ball s₀ r, B s' f'

variable {Ω : Set ℂ} {B : ℂ → (ℂ → ℂ) → Prop}

/-- Near a point of `Ω`, a function analytic on an open set has its germs either all in `B`
or all outside `B`. -/
theorem BranchSys.ball_all (hB : BranchSys Ω B) {V : Set ℂ} (hVo : IsOpen V) {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f V) {s : ℂ} (hsV : s ∈ V) (hsΩ : s ∈ Ω) :
    ∃ ρ > 0, ball s ρ ⊆ V ∧ ∀ s' ∈ ball s ρ, B s' f → ∀ s'' ∈ ball s ρ, B s'' f := by
  obtain ⟨rA, hrA, hloc⟩ := hB.loc s hsΩ
  obtain ⟨r2, hr2, hr2V⟩ := Metric.isOpen_iff.1 hVo s hsV
  refine ⟨min rA r2, lt_min hrA hr2, (ball_subset_ball (min_le_right _ _)).trans hr2V, ?_⟩
  intro s' hs' hBs' s'' hs''
  have hsub : ball s (min rA r2) ⊆ ball s rA := ball_subset_ball (min_le_left _ _)
  obtain ⟨f', hf'a, hf'e, hf'B⟩ := hloc s' (hsub hs') f hBs'
  have hEq : EqOn f' f (ball s (min rA r2)) :=
    AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (hf'a.mono hsub)
      (hf.mono ((ball_subset_ball (min_le_right _ _)).trans hr2V))
      (convex_ball _ _).isPreconnected hs' hf'e
  exact hB.congr (hf'B s'' (hsub hs'')) (hEq.eventuallyEq_of_mem (isOpen_ball.mem_nhds hs''))

/-- **Spreading over a punctured disc.** -/
theorem BranchSys.spread_punctured (hB : BranchSys Ω B) {c : ℂ} {r : ℝ} {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (ball c r)) (hΩ : ball c r \ {c} ⊆ Ω)
    {s₁ : ℂ} (hs₁ : s₁ ∈ ball c r \ {c}) (h1 : B s₁ f) :
    ∀ s ∈ ball c r \ {c}, B s f := by
  set V := ball c r \ {c} with hV
  have hVo : IsOpen V := isOpen_ball.sdiff isClosed_singleton
  have hfV : AnalyticOnNhd ℂ f V := hf.mono sdiff_subset
  set u : Set ℂ := {s | ∃ ρ > 0, ∀ s'' ∈ ball s ρ, B s'' f} with hu
  have huo : IsOpen u := by
    refine isOpen_iff_mem_nhds.2 fun s ⟨ρ, hρ, hall⟩ => ?_
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hρ)] with s' hs'
    obtain ⟨ε, hε, hεb⟩ := Metric.isOpen_iff.1 isOpen_ball s' hs'
    exact ⟨ε, hε, fun s'' h => hall s'' (hεb h)⟩
  have hsu : V ⊆ u := by
    refine (Incl.isPreconnected_ball_diff_singleton c r).subset_of_closure_inter_subset huo ?_ ?_
    · obtain ⟨ρ, hρ, -, hall⟩ := hB.ball_all hVo hfV hs₁ (hΩ hs₁)
      exact ⟨s₁, hs₁, ρ, hρ, hall s₁ (mem_ball_self hρ) h1⟩
    · rintro s ⟨hcl, hsV⟩
      obtain ⟨ρ, hρ, -, hall⟩ := hB.ball_all hVo hfV hsV (hΩ hsV)
      obtain ⟨s', hs'b, ρ', hρ', hall'⟩ := mem_closure_iff.1 hcl (ball s ρ) isOpen_ball
        (mem_ball_self hρ)
      exact ⟨ρ, hρ, hall s' hs'b (hall' s' (mem_ball_self hρ'))⟩
  intro s hs
  obtain ⟨ρ, hρ, hall⟩ := hsu hs
  exact hall s (mem_ball_self hρ)

/-- **Branches along an arbitrary continuation.**  If `Ωᶜ` is finite and the initial germ is in
`B` at the points near (and different from) the start point, then every germ of the continuation
is in `B` at the points near (and different from) its point of the path. -/
theorem IsContinuation.branch_punctured (hB : BranchSys Ω B) (hfin : Ωᶜ.Finite)
    {γ : I → ℂ} (hγ : Continuous γ) {F : I → ℂ → ℂ} (hF : IsContinuation γ F)
    (h0 : ∀ᶠ s in 𝓝[≠] (γ 0), B s (F 0)) (t : I) :
    ∀ᶠ s in 𝓝[≠] (γ t), B s (F t) := by
  set W : I → Prop := fun t => ∀ᶠ s in 𝓝[≠] (γ t), B s (F t) with hW
  have hlc : ∀ t : I, ∀ᶠ t' in 𝓝 t, (W t' ↔ W t) := by
    intro t
    obtain ⟨r₀, hr₀, hFa⟩ := (hF.analyticAt t).exists_ball_analyticOnNhd
    have hfin' : IsClosed (Ωᶜ \ {γ t}) := (hfin.sdiff).isClosed
    obtain ⟨r₁, hr₁, hr₁b⟩ := Metric.isOpen_iff.1 hfin'.isOpen_compl (γ t) (fun h => h.2 rfl)
    set r := min r₀ r₁ with hr
    have hr0 : 0 < r := lt_min hr₀ hr₁
    have hBΩ : ball (γ t) r \ {γ t} ⊆ Ω := by
      rintro s ⟨hs, hsc⟩
      by_contra hsΩ
      exact hr₁b (ball_subset_ball (min_le_right _ _) hs) ⟨hsΩ, hsc⟩
    have hFr : AnalyticOnNhd ℂ (F t) (ball (γ t) r) := hFa.mono (ball_subset_ball (min_le_left _ _))
    set Z : Prop := ∀ s ∈ ball (γ t) r \ {γ t}, B s (F t) with hZ
    have key : ∀ t' : I, γ t' ∈ ball (γ t) r → F t' =ᶠ[𝓝 (γ t')] F t → (W t' ↔ Z) := by
      intro t' hb he
      have hne : ∀ᶠ s in 𝓝[≠] (γ t'), s ≠ γ t := by
        by_cases h : γ t' = γ t
        · rw [h]; exact self_mem_nhdsWithin
        · exact ((continuousAt_id.eventually_ne h)).filter_mono nhdsWithin_le_nhds
      have hball : ∀ᶠ s in 𝓝[≠] (γ t'), s ∈ ball (γ t) r :=
        nhdsWithin_le_nhds (isOpen_ball.mem_nhds hb)
      have hgerm : ∀ᶠ s in 𝓝[≠] (γ t'), F t' =ᶠ[𝓝 s] F t :=
        (eventually_eventually_nhds.2 he).filter_mono nhdsWithin_le_nhds
      constructor
      · intro hW'
        obtain ⟨s₁, h1, h2, h3, h4⟩ := (hW'.and (hne.and (hball.and hgerm))).exists
        exact hB.spread_punctured hFr hBΩ ⟨h3, h2⟩ (hB.congr h1 h4)
      · intro hZ'
        filter_upwards [hne, hball, hgerm] with s h1 h2 h3
        exact hB.congr (hZ' s ⟨h2, h1⟩) h3.symm
    have hN : ∀ᶠ t' in 𝓝 t, γ t' ∈ ball (γ t) r ∧ F t' =ᶠ[𝓝 (γ t')] F t :=
      (hγ.continuousAt.eventually (ball_mem_nhds _ hr0)).and
        ((hF.locally_eq t).mono fun _ h => h)
    filter_upwards [hN] with t' ht'
    rw [key t' ht'.1 ht'.2, key t (mem_ball_self hr0) EventuallyEq.rfl]
  have hclopen : IsClopen {t | W t} := by
    constructor
    · refine isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun t ht => ?_)
      filter_upwards [hlc t] with t' h h'
      exact ht (h.1 h')
    · refine isOpen_iff_mem_nhds.2 fun t ht => ?_
      filter_upwards [hlc t] with t' h
      exact h.2 ht
  have := hclopen.eq_univ ⟨0, h0⟩
  exact this.ge (mem_univ t)

/-- `InTwoPiI n` only depends on the germ at `0+`. -/
theorem InTwoPiIK.congr_eventually {k : Set ℝ} {n : ℕ} {Δ Δ' : ℝ → ℂ} (h : InTwoPiIK k n Δ)
    (he : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), Δ t = Δ' t) : InTwoPiIK k n Δ' := by
  cases n with
  | zero =>
    change ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), Δ' t = 0
    filter_upwards [(h : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), Δ t = 0), he] with t h1 h2
    rw [← h2, h1]
  | succ q =>
    obtain ⟨P, hP, hPe⟩ := h
    refine ⟨P, hP, ?_⟩
    filter_upwards [hPe, he] with t h1 h2
    rw [← h2, h1]

theorem InTwoPiI.congr_eventually {n : ℕ} {Δ Δ' : ℝ → ℂ} (h : InTwoPiI n Δ)
    (he : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), Δ t = Δ' t) : InTwoPiI n Δ' :=
  InTwoPiIK.congr_eventually h he

/-- Real points slightly to the left of `t₁ > 0` are near and different from `t₁` in `ℂ`. -/
theorem tendsto_ofReal_left (t₁ : ℝ) :
    Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[<] t₁) (𝓝[≠] (t₁ : ℂ)) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · exact (Complex.continuous_ofReal.tendsto t₁).mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with x hx
    exact fun h => (ne_of_lt hx) (Complex.ofReal_injective h)

/-- **The analytic glue for every `n`.**  Let `B` be a branch system on a cofinite open set
`Ω` containing the germs of the moment series at the points near (and different from) `0`,
such that two `B`-germs at a point of `Ω` differ by an `A`-germ, and such that every `A`-germ
at a real point `x₁ > 0` of `Ω` which is analytic along `(0, x₁]` is `2πi ℐ_{n-1}` near `0+`.
Then every difference of two branches of the moment series is in `2πi ℐ_{n-1}`. -/
theorem inTwoPiIK_of_branchSys {k : Set ℝ} {n : ℕ} {M : ℕ → ℂ} {Δ : ℝ → ℂ} (hV : VarOf M Δ)
    (hfin : Ωᶜ.Finite) {A : ℂ → (ℂ → ℂ) → Prop} (hB : BranchSys Ω B)
    (hseed : ∀ᶠ s in 𝓝[≠] (0 : ℂ), B s fun t => ∑' m, M m * t ^ m)
    (hAc : ∀ {s : ℂ} {g g' : ℂ → ℂ}, A s g → g =ᶠ[𝓝 s] g' → A s g')
    (hdiff : ∀ s ∈ Ω, ∀ f g : ℂ → ℂ, B s f → B s g → A s fun z => f z - g z)
    (hray : ∀ (g : ℂ → ℂ) (x₁ : ℝ), 0 < x₁ → (x₁ : ℂ) ∈ Ω → A x₁ g →
      (∀ x : ℝ, 0 < x → x ≤ x₁ → AnalyticAt ℂ g x) → InTwoPiIK k n fun r => g r) :
    InTwoPiIK k n Δ := by
  obtain ⟨G, ρ, t₀, t₁, γ, γ', F, F', Φ, Φ', hG, ht₀, ht₁, hγ, hγ', h0, h0', h1, h1', hF, hF',
    hF0, hF0', hΦ, hΦ1, hΦ1', hΔ⟩ := hV
  have hρ : 0 < ρ := (norm_nonneg _).trans_lt ht₀
  have hGa := chk_analytic hρ hG
  have hGt : ∀ t : ℂ, ‖t‖ < ρ → G t = ∑' m, M m * t ^ m := fun t ht => (hG t ht).tsum_eq.symm
  -- a base point near `0`
  have hseed' : ∀ᶠ s in 𝓝 (0 : ℂ), s ≠ 0 → B s G := by
    have hb : ∀ᶠ s in 𝓝[≠] (0 : ℂ), ∀ᶠ z in 𝓝 s, ‖z‖ < ρ := by
      refine (eventually_eventually_nhds.2 ?_).filter_mono nhdsWithin_le_nhds
      exact continuous_norm.continuousAt.eventually_lt continuousAt_const (by simpa using hρ)
    have : ∀ᶠ s in 𝓝[≠] (0 : ℂ), B s G := by
      filter_upwards [hseed, hb] with s hs hb
      refine hB.congr hs ?_
      filter_upwards [hb] with z hz using (hGt z hz).symm
    exact eventually_nhdsWithin_iff.1 this
  obtain ⟨s₀, hs₀B, hs₀ρ, hs₀0⟩ := (((eventually_eventually_nhds.2 hseed').filter_mono
    (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℂ)))).and
    (((show ∀ᶠ s in 𝓝 (0 : ℂ), s ∈ ball (0 : ℂ) ρ from ball_mem_nhds (0 : ℂ) hρ).filter_mono
      nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := ({0}ᶜ : Set ℂ))))).exists
  have hstart : ∀ᶠ s in 𝓝[≠] s₀, B s G := by
    refine nhdsWithin_le_nhds ?_
    filter_upwards [hs₀B, continuousAt_id.eventually_ne hs₀0] with z h1 h2 using h1 h2
  -- the segment from `s₀` to `t₀`
  set sg : I → ℂ := fun τ => s₀ + ((τ : ℝ) : ℂ) * (t₀ - s₀) with hsg
  have hsgc : Continuous sg := by
    refine continuous_const.add (Continuous.mul ?_ continuous_const)
    exact Complex.continuous_ofReal.comp continuous_subtype_val
  have hsgb : ∀ τ, sg τ ∈ ball (0 : ℂ) ρ := by
    intro τ
    have h2 : t₀ ∈ ball (0 : ℂ) ρ := mem_ball_zero_iff.2 ht₀
    have := (convex_ball (0 : ℂ) ρ).add_smul_sub_mem hs₀ρ h2 ⟨τ.2.1, τ.2.2⟩
    simpa [hsg, Complex.real_smul] using this
  have hsgF : IsContinuation sg (fun _ => G) :=
    Monodromy.isContinuation_const fun τ => hGa _ (hsgb τ)
  have hsg0 : sg 0 = s₀ := by simp [hsg]
  have hsg1 : sg 1 = t₀ := by simp [hsg]
  have hPs : ∀ᶠ s in 𝓝[≠] t₀, B s G := by
    have := IsContinuation.branch_punctured hB hfin hsgc hsgF (by rw [hsg0]; exact hstart) 1
    rwa [hsg1] at this
  -- along the two paths
  have hpath : ∀ {γ : I → ℂ} {F : I → ℂ → ℂ}, Continuous γ → γ 0 = t₀ → γ 1 = (t₁ : ℂ) →
      IsContinuation γ F → F 0 =ᶠ[𝓝 t₀] G → ∀ᶠ s in 𝓝[≠] (t₁ : ℂ), B s (F 1) := by
    intro γ F hγ h0 h1 hF hF0
    have hst : ∀ᶠ s in 𝓝[≠] (γ 0), B s (F 0) := by
      rw [h0]
      filter_upwards [hPs, (eventually_eventually_nhds.2 hF0).filter_mono nhdsWithin_le_nhds]
        with s hs he
      exact hB.congr hs (EventuallyEq.symm he)
    have := IsContinuation.branch_punctured hB hfin hγ hF hst 1
    rwa [h1] at this
  -- a real point `x₁ < t₁` close to `t₁`
  have hev : ∀ᶠ s in 𝓝[≠] (t₁ : ℂ), (B s (F 1) ∧ B s (F' 1)) ∧ s ∈ Ω ∧
      (Φ =ᶠ[𝓝 s] F 1 ∧ Φ' =ᶠ[𝓝 s] F' 1) :=
    ((hpath hγ h0 h1 hF hF0).and (hpath hγ' h0' h1' hF' hF0')).and
      ((Incl.eventually_mem_of_finite_compl hfin (t₁ : ℂ)).and
      (((eventually_eventually_nhds.2 hΦ1).and (eventually_eventually_nhds.2 hΦ1')).filter_mono
        nhdsWithin_le_nhds))
  have hpos : ∀ᶠ x : ℝ in 𝓝[<] t₁, 0 < x :=
    nhdsWithin_le_nhds ((lt_mem_nhds ht₁))
  obtain ⟨x₁, ⟨⟨hb1, hb2⟩, hxΩ, he1, he2⟩, hx0, hxt⟩ :=
    (((tendsto_ofReal_left t₁).eventually hev).and (hpos.and self_mem_nhdsWithin)).exists
  have hxt' : x₁ < t₁ := hxt
  have hA : A x₁ fun z => Φ z - Φ' z := by
    refine hAc (hdiff _ hxΩ _ _ hb1 hb2) ?_
    filter_upwards [he1, he2] with z e1 e2
    rw [e1, e2]
  have := hray (fun z => Φ z - Φ' z) x₁ hx0 hxΩ hA fun x hx hx' =>
    ((hΦ x hx (hx'.trans hxt'.le)).1.sub (hΦ x hx (hx'.trans hxt'.le)).2)
  refine InTwoPiIK.congr_eventually this ?_
  filter_upwards [hΔ] with t ht using ht.symm

theorem inTwoPiI_of_branchSys {n : ℕ} {M : ℕ → ℂ} {Δ : ℝ → ℂ} (hV : VarOf M Δ)
    (hfin : Ωᶜ.Finite) {A : ℂ → (ℂ → ℂ) → Prop} (hB : BranchSys Ω B)
    (hseed : ∀ᶠ s in 𝓝[≠] (0 : ℂ), B s fun t => ∑' m, M m * t ^ m)
    (hAc : ∀ {s : ℂ} {g g' : ℂ → ℂ}, A s g → g =ᶠ[𝓝 s] g' → A s g')
    (hdiff : ∀ s ∈ Ω, ∀ f g : ℂ → ℂ, B s f → B s g → A s fun z => f z - g z)
    (hray : ∀ (g : ℂ → ℂ) (x₁ : ℝ), 0 < x₁ → (x₁ : ℂ) ∈ Ω → A x₁ g →
      (∀ x : ℝ, 0 < x → x ≤ x₁ → AnalyticAt ℂ g x) → InTwoPiI n fun r => g r) :
    InTwoPiI n Δ :=
  inTwoPiIK_of_branchSys hV hfin hB hseed hAc hdiff hray

end SemialgMoments.ArithVar.VarN
