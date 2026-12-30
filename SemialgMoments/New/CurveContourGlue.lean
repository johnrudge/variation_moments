module

public import SemialgMoments.Monodromy.Continuation
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-!
# Gluing analytic continuations modulo a local system of germs

This is the abstract half of milestone B2 (continuation of a Cauchy integral along an analytic
arc).  It contains no integrals.

Let `A s g` be a predicate "the germ of `g` at `s` belongs to `𝒜_s`", where `𝒜` is a *local
system of additive groups of analytic germs* on `Ω` (`GermSystem Ω A`): each `𝒜_s` is a group,
and every point of `Ω` has a ball on which every element of every `𝒜_s` extends to an analytic
function all of whose germs are in `𝒜`.

Let `J : ℂ → ℂ` be a function and `C` a set with dense complement near `Ω` (the cut).  A germ
`f` at `s` is *admissible* (`Adm A C J s f`) if it is analytic at `s` and, at the points `s'`
near `s` off the cut, `J` has the germ `f + g` with `g ∈ 𝒜_{s'}`: "`f` is a branch of `J`
modulo `𝒜`".

* `exists_continuation`: if every point of `Ω` has an admissible germ, then every admissible
  germ continues along every path in `Ω`, through admissible germs.
* `exists_continuation_of_notMem`: in particular if the endpoints of the path are off the cut,
  `J` continues along the path to `J - g` with `g ∈ 𝒜` at the endpoint.
-/

@[expose] public section
noncomputable section

open Filter Topology Metric Set unitInterval

namespace SemialgMoments.OneVar

open Monodromy

/-- A local system of additive groups of analytic germs on `Ω`.  `A s g` says that the germ of
`g` at `s` belongs to the group at `s`. -/
structure GermSystem (Ω : Set ℂ) (A : ℂ → (ℂ → ℂ) → Prop) : Prop where
  congr : ∀ {s : ℂ} {g g' : ℂ → ℂ}, A s g → g =ᶠ[𝓝 s] g' → A s g'
  zero : ∀ s : ℂ, A s fun _ => 0
  add : ∀ {s : ℂ} {g g' : ℂ → ℂ}, A s g → A s g' → A s fun z => g z + g' z
  neg : ∀ {s : ℂ} {g : ℂ → ℂ}, A s g → A s fun z => -g z
  loc : ∀ s₀ ∈ Ω, ∃ r > 0, ∀ s ∈ ball s₀ r, ∀ g, A s g →
    ∃ g', AnalyticOnNhd ℂ g' (ball s₀ r) ∧ g' =ᶠ[𝓝 s] g ∧ ∀ s' ∈ ball s₀ r, A s' g'

/-- `f` is an admissible germ at `s`: analytic, and off the cut `C` near `s` the function `J` is
`f` plus an element of the local system. -/
def Adm (A : ℂ → (ℂ → ℂ) → Prop) (C : Set ℂ) (J : ℂ → ℂ) (s : ℂ) (f : ℂ → ℂ) : Prop :=
  AnalyticAt ℂ f s ∧ ∀ᶠ s' in 𝓝 s, s' ∉ C → ∃ g, A s' g ∧ J =ᶠ[𝓝 s'] fun z => f z + g z

variable {Ω C : Set ℂ} {A : ℂ → (ℂ → ℂ) → Prop} {J : ℂ → ℂ}

theorem Adm.eventually {s : ℂ} {f : ℂ → ℂ} (h : Adm A C J s f) :
    ∀ᶠ s' in 𝓝 s, Adm A C J s' f :=
  (h.1.eventually_analyticAt.and (eventually_eventually_nhds.2 h.2)).mono fun _ h => h

theorem Adm.congr {s : ℂ} {f f' : ℂ → ℂ} (h : Adm A C J s f) (e : f =ᶠ[𝓝 s] f') :
    Adm A C J s f' := by
  refine ⟨h.1.congr e, ?_⟩
  filter_upwards [h.2, eventually_eventually_nhds.2 e] with s' h1 h2 hC
  obtain ⟨g, hg, hJ⟩ := h1 hC
  refine ⟨g, hg, ?_⟩
  filter_upwards [hJ, h2] with z a b
  rw [a, b]

/-- Two admissible germs at the same point differ by an element of the local system. -/
theorem Adm.sub_mem (hA : GermSystem Ω A) {s : ℂ} (hs : s ∈ Ω)
    (hC : ∃ᶠ s' in 𝓝 s, s' ∉ C) {f f' : ℂ → ℂ} (h : Adm A C J s f) (h' : Adm A C J s f') :
    A s fun z => f z - f' z := by
  obtain ⟨r, hr, hloc⟩ := hA.loc s hs
  obtain ⟨r1, hr1, hf⟩ := h.1.exists_ball_analyticOnNhd
  obtain ⟨r2, hr2, hf'⟩ := h'.1.exists_ball_analyticOnNhd
  set ρ := min r (min r1 r2) with hρdef
  have hρ : 0 < ρ := lt_min hr (lt_min hr1 hr2)
  have hball : ∀ᶠ s' in 𝓝 s, s' ∈ ball s ρ := ball_mem_nhds _ hρ
  obtain ⟨s', ⟨⟨hs'b, h1⟩, h2⟩, hs'C⟩ := (((hball.and h.2).and h'.2).and_frequently hC).exists
  obtain ⟨g, hg, hJ⟩ := h1 hs'C
  obtain ⟨g', hg', hJ'⟩ := h2 hs'C
  have e : (fun z => g' z + -g z) =ᶠ[𝓝 s'] fun z => f z - f' z := by
    filter_upwards [hJ, hJ'] with z a b
    linear_combination a - b
  have hA' := hA.congr (hA.add hg' (hA.neg hg)) e
  obtain ⟨G, hG, hGe, hGA⟩ := hloc s' (ball_subset_ball (min_le_left _ _) hs'b) _ hA'
  have hEq : EqOn G (fun z => f z - f' z) (ball s ρ) :=
    AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
      (hG.mono (ball_subset_ball (min_le_left _ _)))
      ((hf.mono (ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)))).sub
        (hf'.mono (ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _)))))
      (convex_ball _ _).isPreconnected hs'b hGe
  exact hA.congr (hGA s (mem_ball_self hr)) (hEq.eventuallyEq_of_mem (ball_mem_nhds _ hρ))

/-- Adding a local section of the system to an admissible germ gives an admissible germ. -/
theorem Adm.add_section (hA : GermSystem Ω A) {s : ℂ} {f g : ℂ → ℂ} (h : Adm A C J s f)
    (hg : AnalyticAt ℂ g s) (hgA : ∀ᶠ s' in 𝓝 s, A s' g) :
    Adm A C J s fun z => f z + g z := by
  refine ⟨h.1.add hg, ?_⟩
  filter_upwards [h.2, hgA] with s' h1 h2 hC
  obtain ⟨g1, hg1, hJ⟩ := h1 hC
  refine ⟨fun z => g1 z + -g z, hA.add hg1 (hA.neg h2), hJ.mono fun z hz => ?_⟩
  rw [hz]; ring

/-- A continuation through admissible germs along the part `[0, τ]` of the path. -/
def PartCont (A : ℂ → (ℂ → ℂ) → Prop) (C : Set ℂ) (J : ℂ → ℂ) (γ : I → ℂ) (f₀ : ℂ → ℂ)
    (τ : I) : Prop :=
  ∃ F : I → ℂ → ℂ, F 0 = f₀ ∧ (∀ t ≤ τ, Adm A C J (γ t) (F t)) ∧
    ∀ t ≤ τ, ∀ᶠ s in 𝓝 t, s ≤ τ → F s =ᶠ[𝓝 (γ s)] F t

theorem PartCont.step (hA : GermSystem Ω A) (hC : ∀ s ∈ Ω, ∃ᶠ s' in 𝓝 s, s' ∉ C)
    {γ : I → ℂ} (hγ : Continuous γ) (hγΩ : ∀ t, γ t ∈ Ω) {f₀ : ℂ → ℂ}
    {s₀ : ℂ} {r : ℝ} {f : ℂ → ℂ} (hball : ∀ s ∈ ball s₀ r, Adm A C J s f)
    (hloc : ∀ s ∈ ball s₀ r, ∀ g, A s g →
      ∃ g', AnalyticOnNhd ℂ g' (ball s₀ r) ∧ g' =ᶠ[𝓝 s] g ∧ ∀ s' ∈ ball s₀ r, A s' g')
    {τ₁ τ₂ : I} (hmem : ∀ t, τ₁ ≤ t → t ≤ τ₂ → γ t ∈ ball s₀ r)
    (h : PartCont A C J γ f₀ τ₁) (h12 : τ₁ ≤ τ₂) : PartCont A C J γ f₀ τ₂ := by
  obtain ⟨F, h0, hAdm, hcont⟩ := h
  have hs₁ : γ τ₁ ∈ ball s₀ r := hmem τ₁ le_rfl h12
  have hsub := (hAdm τ₁ le_rfl).sub_mem hA (hγΩ τ₁) (hC _ (hγΩ τ₁)) (hball _ hs₁)
  obtain ⟨G, hG, hGe, hGA⟩ := hloc _ hs₁ _ hsub
  have hnew : ∀ s ∈ ball s₀ r, Adm A C J s fun z => f z + G z := fun s hs =>
    (hball s hs).add_section hA (hG s hs)
      (mem_of_superset (isOpen_ball.mem_nhds hs) hGA)
  have hjoin : (fun z => f z + G z) =ᶠ[𝓝 (γ τ₁)] F τ₁ := hGe.mono fun z hz => by
    have hz' : G z = F τ₁ z - f z := hz
    change f z + G z = F τ₁ z
    rw [hz']; ring
  refine ⟨fun t => if t ≤ τ₁ then F t else fun z => f z + G z, ?_, ?_, ?_⟩
  · simp only [h0, ite_eq_left_iff, not_le]
    intro h; exact absurd (bot_le : (0 : I) ≤ τ₁) (not_le.2 h)
  · intro t ht
    by_cases h1 : t ≤ τ₁
    · simp only [h1, ite_true]; exact hAdm t h1
    · simp only [h1, ite_false]
      exact hnew _ (hmem t (le_of_not_ge h1) ht)
  · intro t ht
    rcases lt_trichotomy t τ₁ with h1 | h1 | h1
    · filter_upwards [hcont t h1.le, eventually_lt_nhds h1] with s hs hs1 _
      simp only [hs1.le, h1.le, ite_true]
      exact hs hs1.le
    · subst h1
      have hev : ∀ᶠ s in 𝓝 t, (fun z => f z + G z) =ᶠ[𝓝 (γ s)] F t :=
        hγ.continuousAt (eventually_eventually_nhds.2 hjoin)
      filter_upwards [hcont t le_rfl, hev] with s hs hs' _
      by_cases h2 : s ≤ t
      · simp only [h2, le_refl, ite_true]; exact hs h2
      · simp only [h2, le_refl, ite_true, ite_false]; exact hs'
    · filter_upwards [eventually_gt_nhds h1] with s hs1 _
      simp only [not_le.2 hs1, not_le.2 h1, ite_false]
      exact EventuallyEq.rfl

/-- **Gluing.**  If every point of `Ω` carries an admissible germ, every admissible germ continues
along every path in `Ω`, through admissible germs. -/
theorem exists_continuation (hA : GermSystem Ω A) (hC : ∀ s ∈ Ω, ∃ᶠ s' in 𝓝 s, s' ∉ C)
    (hloc : ∀ s ∈ Ω, ∃ f, Adm A C J s f) {γ : I → ℂ} (hγ : Continuous γ)
    (hγΩ : ∀ t, γ t ∈ Ω) {f₀ : ℂ → ℂ} (hf₀ : Adm A C J (γ 0) f₀) :
    ∃ F : I → ℂ → ℂ, IsContinuation γ F ∧ F 0 = f₀ ∧ ∀ t, Adm A C J (γ t) (F t) := by
  have hgood : ∀ t : I, ∃ r > 0, ∃ f, (∀ s ∈ ball (γ t) r, Adm A C J s f) ∧
      ∀ s ∈ ball (γ t) r, ∀ g, A s g →
        ∃ g', AnalyticOnNhd ℂ g' (ball (γ t) r) ∧ g' =ᶠ[𝓝 s] g ∧ ∀ s' ∈ ball (γ t) r, A s' g' := by
    intro t
    obtain ⟨r₀, hr₀, hl⟩ := hA.loc _ (hγΩ t)
    obtain ⟨f, hf⟩ := hloc _ (hγΩ t)
    obtain ⟨r₁, hr₁, hb⟩ := Metric.eventually_nhds_iff_ball.1 hf.eventually
    refine ⟨min r₀ r₁, lt_min hr₀ hr₁, f,
      fun s hs => hb s (ball_subset_ball (min_le_right _ _) hs), fun s hs g hg => ?_⟩
    obtain ⟨g', h1, h2, h3⟩ := hl s (ball_subset_ball (min_le_left _ _) hs) g hg
    exact ⟨g', h1.mono (ball_subset_ball (min_le_left _ _)), h2,
      fun s' hs' => h3 s' (ball_subset_ball (min_le_left _ _) hs')⟩
  choose r hr f hf hl using hgood
  obtain ⟨δ, hδ, hleb⟩ := lebesgue_number_lemma_of_metric (s := (univ : Set I))
    (c := fun t : I => γ ⁻¹' ball (γ t) (r t)) isCompact_univ
    (fun t => isOpen_ball.preimage hγ)
    (fun t _ => mem_iUnion.2 ⟨t, mem_ball_self (hr t)⟩)
  have key : ∀ k : ℕ, ∀ τ : I, (τ : ℝ) ≤ k * (δ / 2) → PartCont A C J γ f₀ τ := by
    intro k
    induction k with
    | zero =>
      intro τ hτ
      have hτ0 : τ = 0 := le_antisymm (by exact_mod_cast (by simpa using hτ : (τ : ℝ) ≤ 0)) bot_le
      subst hτ0
      refine ⟨fun _ => f₀, rfl, fun t ht => ?_, fun t _ => Eventually.of_forall fun _ _ =>
        EventuallyEq.rfl⟩
      have : t = 0 := le_antisymm ht bot_le
      subst this; exact hf₀
    | succ k ih =>
      intro τ hτ
      have hτ1 : max ((τ : ℝ) - δ / 2) 0 ∈ I :=
        ⟨le_max_right _ _, max_le (by linarith [τ.2.2]) zero_le_one⟩
      set τ₁ : I := ⟨max ((τ : ℝ) - δ / 2) 0, hτ1⟩ with hτ₁
      have h1 : (τ₁ : ℝ) ≤ k * (δ / 2) := by
        refine max_le ?_ (by positivity)
        push_cast at hτ; linarith
      have h12 : τ₁ ≤ τ := by
        change (τ₁ : ℝ) ≤ τ
        exact max_le (by linarith) τ.2.1
      obtain ⟨i, hi⟩ := hleb τ (mem_univ _)
      refine PartCont.step hA hC hγ hγΩ (hf i) (hl i) (fun t ht1 ht2 => ?_) (ih τ₁ h1) h12
      refine hi ?_
      rw [mem_ball, Subtype.dist_eq, Real.dist_eq, abs_lt]
      have a1 : (τ₁ : ℝ) ≤ t := ht1
      have a2 : (t : ℝ) ≤ τ := ht2
      have a3 : (τ : ℝ) - δ / 2 ≤ τ₁ := le_max_left _ _
      constructor <;> linarith
  obtain ⟨k, hk⟩ := exists_nat_ge (2 / δ)
  have h1 : ((1 : I) : ℝ) ≤ k * (δ / 2) := by
    have : 2 / δ * (δ / 2) = 1 := by field_simp
    calc ((1 : I) : ℝ) = 2 / δ * (δ / 2) := by rw [this]; rfl
      _ ≤ k * (δ / 2) := by gcongr
  obtain ⟨F, h0, hAdm, hcont⟩ := key k 1 h1
  exact ⟨F, ⟨fun t => (hAdm t le_one').1, fun t => (hcont t le_one').mono fun s h => h le_one'⟩,
    h0, fun t => hAdm t le_one'⟩

/-- Off the cut, `J` itself is admissible. -/
theorem adm_self (hA : GermSystem Ω A) (hloc : ∀ s ∈ Ω, ∃ f, Adm A C J s f) {s : ℂ}
    (hs : s ∈ Ω) (hsC : s ∉ C) : ∃ f, Adm A C J s f ∧ ∃ g, A s g ∧ AnalyticAt ℂ g s ∧
      J =ᶠ[𝓝 s] fun z => f z + g z := by
  obtain ⟨f, hf⟩ := hloc s hs
  obtain ⟨g, hg, hJ⟩ := hf.2.self_of_nhds hsC
  obtain ⟨r, hr, hl⟩ := hA.loc s hs
  obtain ⟨g', h1, h2, h3⟩ := hl s (mem_ball_self hr) g hg
  exact ⟨f, hf, g, hg, (h1 s (mem_ball_self hr)).congr h2, hJ⟩

/-- **Continuation of `J` between two points off the cut.**  The terminal germ is `J` minus an
element of the local system. -/
theorem exists_continuation_of_notMem (hA : GermSystem Ω A)
    (hC : ∀ s ∈ Ω, ∃ᶠ s' in 𝓝 s, s' ∉ C) (hloc : ∀ s ∈ Ω, ∃ f, Adm A C J s f) {γ : I → ℂ}
    (hγ : Continuous γ) (hγΩ : ∀ t, γ t ∈ Ω) (h0 : γ 0 ∉ C) (h1 : γ 1 ∉ C) :
    ∃ F : I → ℂ → ℂ, IsContinuation γ F ∧ F 0 =ᶠ[𝓝 (γ 0)] J ∧
      ∃ g, A (γ 1) g ∧ F 1 =ᶠ[𝓝 (γ 1)] fun z => J z + g z := by
  obtain ⟨f, hf, g, hg, hga, hJ⟩ := adm_self hA hloc (hγΩ 0) h0
  obtain ⟨r, hr, hl⟩ := hA.loc _ (hγΩ 0)
  obtain ⟨g', a1, a2, a3⟩ := hl _ (mem_ball_self hr) g hg
  have hf₀ : Adm A C J (γ 0) fun z => f z + g' z :=
    hf.add_section hA (a1 _ (mem_ball_self hr)) (mem_of_superset (ball_mem_nhds _ hr) a3)
  obtain ⟨F, hF, hF0, hFA⟩ := exists_continuation hA hC hloc hγ hγΩ hf₀
  refine ⟨F, hF, ?_, ?_⟩
  · rw [hF0]
    filter_upwards [hJ, a2] with z b c
    rw [b, c]
  · obtain ⟨k, hk, hJ1⟩ := (hFA 1).2.self_of_nhds h1
    refine ⟨fun z => -k z, hA.neg hk, hJ1.mono fun z hz => ?_⟩
    have hz' : J z = F 1 z + k z := hz
    change F 1 z = J z + -k z
    rw [hz']; ring

end SemialgMoments.OneVar
