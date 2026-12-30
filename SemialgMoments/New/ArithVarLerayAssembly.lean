module

public import SemialgMoments.New.ArithVarLeraySys
public import SemialgMoments.New.ArithVarLerayArc
public import SemialgMoments.New.ArithVarInclOneVar

/-!
# Assembly: from an arc–period decomposition to a period germ on the ray

`perSys_ray_of_decomp`: let the moment generating function of `M` have an arc–period
decomposition for the datum `𝒟`, and let `Δ = Φ - Φ'` be a difference of two branches
(`VarOf M Δ`).  If `PerSys 𝒟` is a local system off the finite bad set (proved in
`ArithVarLerayGerm`), then on an initial interval `(0, ε)` of the ray `Φ - Φ'` is analytic and
its germ at every point lies in `PerSys 𝒟`.

As for `n = 1` (`inTwoPiI_one_of_oneVar`): the single-valued function
`J = R + Σ_k ∫ ρ_k/(1 - tφ_k)` is, off a null cut and near every point off a finite set, a
holomorphic germ plus an element of `PerSys 𝒟` (`ArcDataG.cau_adm`, transported by `t ↦ 1/t`);
admissibility propagates along arbitrary continuations (`IsContinuation.adm_punctured`); two
admissible germs differ by an element of the system; finally the element is spread along the ray
(again with `adm_punctured`, for `J = 0` and the empty cut).
-/

@[expose] public section
noncomputable section

open Complex Filter Topology Set Metric Polynomial MeasureTheory Problem26 unitInterval
open OAI.NumberTheory.Transcendence

namespace SemialgMoments.ArithVar.Leray

open SemialgMoments.OneVar SemialgMoments.Monodromy SemialgMoments.ArithVar.Incl

variable {𝒟 : PerDatum}

theorem ev_inv {s : ℂ} (hs : s ≠ 0) {p : ℂ → Prop} (h : ∀ᶠ z in 𝓝 s, p z) :
    ∀ᶠ t in 𝓝 s⁻¹, p t⁻¹ := by
  have := (continuousAt_inv₀ (inv_ne_zero hs)).tendsto
  rw [inv_inv] at this
  exact this.eventually h

theorem ev_inv' {s : ℂ} (hs : s ≠ 0) {p : ℂ → Prop} (h : ∀ᶠ t in 𝓝 s⁻¹, p t) :
    ∀ᶠ z in 𝓝 s, p z⁻¹ :=
  (continuousAt_inv₀ hs).tendsto.eventually h

/-! ## The jump system in the variable `s = 1/t` -/

/-- `g` at `s` is, in the variable `t = 1/s`, `t⁻¹ g(t⁻¹) ∈ PerSys 𝒟` (and `0` at `s = 0`). -/
def sSys (𝒟 : PerDatum) (s : ℂ) (g : ℂ → ℂ) : Prop :=
  (s = 0 → g =ᶠ[𝓝 s] fun _ => 0) ∧ (s ≠ 0 → PerSys 𝒟 s⁻¹ fun t => t⁻¹ * g t⁻¹)

theorem sSys_congr {s : ℂ} {g g' : ℂ → ℂ} (h : sSys 𝒟 s g) (e : g =ᶠ[𝓝 s] g') : sSys 𝒟 s g' := by
  refine ⟨fun hs => e.symm.trans (h.1 hs), fun hs => (h.2 hs).congr ?_⟩
  filter_upwards [ev_inv hs e] with t ht
  rw [ht]

theorem sSys_zero (s : ℂ) : sSys 𝒟 s fun _ => 0 :=
  ⟨fun _ => EventuallyEq.rfl, fun _ => (perSys_zero _).congr (Eventually.of_forall fun t => by simp)⟩

theorem sSys_add {s : ℂ} {g g' : ℂ → ℂ} (h : sSys 𝒟 s g) (h' : sSys 𝒟 s g') :
    sSys 𝒟 s fun z => g z + g' z := by
  refine ⟨fun hs => ?_, fun hs => ((h.2 hs).add (h'.2 hs)).congr
    (Eventually.of_forall fun t => by simp only; ring)⟩
  filter_upwards [h.1 hs, h'.1 hs] with z a b
  rw [a, b, add_zero]

theorem sSys_spread {s : ℂ} {g : ℂ → ℂ} (h : sSys 𝒟 s g) : ∀ᶠ s' in 𝓝 s, sSys 𝒟 s' g := by
  by_cases hs : s = 0
  · have e := h.1 hs
    subst hs
    filter_upwards [eventually_eventually_nhds.2 e] with s' he
    refine ⟨fun _ => he, fun hs' => (perSys_zero _).congr ?_⟩
    filter_upwards [ev_inv hs' he] with t ht
    rw [ht, mul_zero]
  · filter_upwards [ev_inv' hs (h.2 hs).spread, continuousAt_id.eventually_ne hs] with s' h1 h2
    exact ⟨fun h3 => absurd h3 h2, fun _ => h1⟩

theorem perSys_sum {t : ℂ} {K : ℕ} {g : Fin K → ℂ → ℂ} (h : ∀ k, PerSys 𝒟 t (g k)) :
    PerSys 𝒟 t fun z => ∑ k, g k z := by
  classical
  suffices H : ∀ u : Finset (Fin K), PerSys 𝒟 t fun z => ∑ k ∈ u, g k z from H _
  intro u
  induction u using Finset.induction_on with
  | empty => exact (perSys_zero t).congr (Eventually.of_forall fun z => by simp)
  | insert a u ha ih =>
    exact ((h a).add ih).congr (Eventually.of_forall fun z => by simp only; rw [Finset.sum_insert ha])


/-! ## Propagation of elements of the local system along paths -/

/-- Elements of `PerSys 𝒟` on punctured neighbourhoods propagate along any path along which the
function is analytic (`adm_punctured` with `J = 0` and the empty cut). -/
theorem perSys_along {Ω : Set ℂ} (hA : GermSystem Ω (PerSys 𝒟)) (hΩo : IsOpen Ω)
    (hfin : Ωᶜ.Finite) {γ : I → ℂ} (hγ : Continuous γ) {f : ℂ → ℂ}
    (hf : ∀ τ, AnalyticAt ℂ f (γ τ)) (h0 : ∀ᶠ s in 𝓝[≠] γ 0, PerSys 𝒟 s f) :
    ∀ᶠ s in 𝓝[≠] γ 1, PerSys 𝒟 s f := by
  have hC : ∀ s ∈ Ω, ∃ᶠ s' in 𝓝 s, s' ∉ (∅ : Set ℂ) := fun s _ =>
    (Eventually.of_forall fun _ => notMem_empty _).frequently
  have hloc : ∀ s ∈ Ω, ∃ f, Adm (PerSys 𝒟) ∅ (fun _ => 0) s f := fun s _ =>
    ⟨fun _ => 0, analyticAt_const, Eventually.of_forall fun s' _ =>
      ⟨fun _ => 0, hA.zero s', Eventually.of_forall fun z => by simp⟩⟩
  have hF : IsContinuation γ (fun _ => fun z => -f z) :=
    Monodromy.isContinuation_const fun τ => (hf τ).neg
  have hadm : ∀ {s : ℂ}, AnalyticAt ℂ f s → PerSys 𝒟 s f →
      Adm (PerSys 𝒟) ∅ (fun _ => 0) s fun z => -f z := by
    intro s ha hs
    refine ⟨ha.neg, ?_⟩
    filter_upwards [hs.spread] with s' hs' _
    exact ⟨f, hs', Eventually.of_forall fun z => by simp⟩
  have h0' : ∀ᶠ s in 𝓝[≠] γ 0, Adm (PerSys 𝒟) ∅ (fun _ => 0) s fun z => -f z := by
    filter_upwards [h0, ((hf 0).eventually_analyticAt).filter_mono nhdsWithin_le_nhds]
      with s hs ha
    exact hadm ha hs
  have := IsContinuation.adm_punctured hA hC hloc hΩo hfin hγ hF h0' 1
  filter_upwards [this] with s hs
  obtain ⟨g, hg, he⟩ := hs.2.self_of_nhds (notMem_empty s)
  refine hg.congr ?_
  filter_upwards [he] with z hz
  linear_combination -hz

/-- From punctured neighbourhoods to the point. -/
theorem perSys_of_punctured {Ω : Set ℂ} (hA : GermSystem Ω (PerSys 𝒟)) {s : ℂ} (hs : s ∈ Ω)
    {f : ℂ → ℂ} (hf : AnalyticAt ℂ f s) (h : ∀ᶠ s' in 𝓝[≠] s, PerSys 𝒟 s' f) :
    PerSys 𝒟 s f := by
  obtain ⟨r, hr, hloc⟩ := hA.loc s hs
  obtain ⟨r', hr', hfa⟩ := hf.exists_ball_analyticOnNhd
  set ρ := min r r' with hρ
  have hρ0 : 0 < ρ := lt_min hr hr'
  have hball : ∀ᶠ s' in 𝓝[≠] s, s' ∈ ball s ρ := nhdsWithin_le_nhds (ball_mem_nhds _ hρ0)
  obtain ⟨s', hs'b, hs'A⟩ := (hball.and h).exists
  obtain ⟨g', hg'a, hg'e, hg'A⟩ := hloc s' (ball_subset_ball (min_le_left _ _) hs'b) f hs'A
  have hEq : EqOn g' f (ball s ρ) :=
    AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (hg'a.mono (ball_subset_ball (min_le_left _ _)))
      (hfa.mono (ball_subset_ball (min_le_right _ _))) (convex_ball _ _).isPreconnected hs'b hg'e
  exact (hg'A s (mem_ball_self hr)).congr (hEq.eventuallyEq_of_mem (ball_mem_nhds _ hρ0))


/-! ## From the arc–period decomposition to admissible germs -/

/-- The exceptional set of the `s`-plane: `0` and the bad parameters. -/
def excS (𝒟 : PerDatum) : Set ℂ := {s | s = 0 ∨ ¬ 𝒟.Good s⁻¹}

theorem ArcPer.arcDataG {φ ρ : ℂ → ℂ} {a b : ℝ} (h : ArcPer 𝒟 φ ρ a b) :
    ArcDataG (sSys 𝒟) (excS 𝒟) φ ρ a b where
  le := h.le
  analytic_φ := h.analytic_φ
  analytic_ρ := h.analytic_ρ
  int_ρ := h.int_ρ
  jump x hx hd hE := by
    have h0 : φ (x : ℂ) ≠ 0 := fun h' => hE (Or.inl h')
    have hg : 𝒟.Good (φ (x : ℂ))⁻¹ := by
      by_contra h'; exact hE (Or.inr h')
    obtain ⟨g, hgS, he⟩ := h.jump x hx hd h0 hg
    exact ⟨g, ⟨fun h' => absurd h' h0, fun _ => hgS⟩, he⟩

variable {K : ℕ} {φ ρ : Fin K → ℂ → ℂ} {a b : Fin K → ℝ}

/-- The finite singular set in the `t`-plane. -/
def lsing (𝒟 : PerDatum) (φ : Fin K → ℂ → ℂ) (a b : Fin K → ℝ) (S₀ : Set ℂ) : Set ℂ :=
  {0} ∪ {z | ¬ 𝒟.Good z} ∪ S₀ ∪ ⋃ k, Inv.inv '' ({φ k (a k : ℂ), φ k (b k : ℂ)} ∪
    (fun x : ℝ => φ k (x : ℂ)) '' {x | x ∈ Icc (a k) (b k) ∧ deriv (φ k) (x : ℂ) = 0})

theorem lsing_finite {S₀ : Set ℂ} (hg : {z | ¬ 𝒟.Good z}.Finite) (hS₀ : S₀.Finite)
    (hc : ∀ k, {x : ℝ | x ∈ Icc (a k) (b k) ∧ deriv (φ k) (x : ℂ) = 0}.Finite) :
    (lsing 𝒟 φ a b S₀).Finite :=
  (((finite_singleton _).union hg).union hS₀).union (finite_iUnion fun k =>
    (((finite_singleton _).insert _).union ((hc k).image _)).image _)

theorem good_of_notMem_lsing {S₀ : Set ℂ} {t : ℂ} (ht : t ∉ lsing 𝒟 φ a b S₀) : 𝒟.Good t := by
  by_contra h; exact ht (Or.inl (Or.inl (Or.inr h)))

theorem ne_zero_of_notMem_lsing {S₀ : Set ℂ} {t : ℂ} (ht : t ∉ lsing 𝒟 φ a b S₀) : t ≠ 0 :=
  fun h => ht (Or.inl (Or.inl (Or.inl (mem_singleton_iff.2 h))))

theorem notMem_excSetG {S₀ : Set ℂ} {t : ℂ} (ht : t ∉ lsing 𝒟 φ a b S₀) (k : Fin K) :
    t⁻¹ ∉ excSetG (φ k) (a k) (b k) (excS 𝒟) := by
  rintro (h | h)
  · exact ht (Or.inr (mem_iUnion.2 ⟨k, t⁻¹, h, inv_inv t⟩))
  · rcases h with h | h
    · exact ne_zero_of_notMem_lsing ht (inv_eq_zero.1 h)
    · rw [inv_inv] at h; exact h (good_of_notMem_lsing ht)

theorem volume_cutSetG (H : ∀ k, ArcPer 𝒟 (φ k) (ρ k) (a k) (b k)) :
    volume (cutSet φ a b) = 0 := by
  have hsub : cutSet φ a b ⊆ {0} ∪ ⋃ k, Inv.inv '' (arc (φ k) (a k) (b k) \ {0}) := by
    rintro s (h | ⟨k, hk⟩)
    · exact Or.inl h
    · by_cases hs : s = 0
      · exact Or.inl hs
      · refine Or.inr (mem_iUnion.2 ⟨k, s⁻¹, ⟨hk, by simpa using hs⟩, inv_inv s⟩)
  refine measure_mono_null hsub (measure_union_null (measure_singleton _)
    (measure_iUnion_null fun k => ?_))
  refine addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume ?_
    (measure_mono_null sdiff_subset (H k).arcDataG.volume_arc)
  intro x hx
  have hx0 : x ≠ 0 := hx.2
  exact ((differentiableAt_inv (𝕜 := ℂ) hx0).restrictScalars ℝ).differentiableWithinAt

/-- Off the singular set, `jFun` has an admissible germ modulo `PerSys 𝒟`. -/
theorem adm_jFunG {S₀ : Set ℂ} (H : ∀ k, ArcPer 𝒟 (φ k) (ρ k) (a k) (b k)) {R : ℂ → ℂ}
    {t : ℂ} (hR : AnalyticAt ℂ R t) (ht : t ∉ lsing 𝒟 φ a b S₀) :
    ∃ f, Adm (PerSys 𝒟) (cutSet φ a b) (jFun φ ρ a b R) t f := by
  have hs : t ≠ 0 := ne_zero_of_notMem_lsing ht
  choose f hf using fun k => (H k).arcDataG.cau_adm (fun h e => sSys_congr h e) sSys_zero
    (fun h h' => sSys_add h h') (fun h => sSys_spread h) (notMem_excSetG ht k)
  refine ⟨fun t => R t + ∑ k, t⁻¹ * f k t⁻¹, ?_, ?_⟩
  · exact hR.add (Finset.analyticAt_fun_sum _ fun k _ => (analyticAt_inv hs).mul
      (AnalyticAt.comp (g := f k) (f := Inv.inv) (hf k).1 (analyticAt_inv hs)))
  · have h1 : ∀ k, ∀ᶠ s' in 𝓝 t, s'⁻¹ ∉ arc (φ k) (a k) (b k) → ∃ g, sSys 𝒟 s'⁻¹ g ∧
        cau (φ k) (ρ k) (a k) (b k) =ᶠ[𝓝 s'⁻¹] fun z => f k z + g z :=
      fun k => (continuousAt_inv₀ hs).eventually (hf k).2
    filter_upwards [eventually_all.2 h1] with s' hs' hC
    have hC0 : s' ≠ 0 := fun h => hC (Or.inl h)
    have hCk : ∀ k, s'⁻¹ ∉ arc (φ k) (a k) (b k) := fun k h => hC (Or.inr ⟨k, h⟩)
    choose g hg hcau using fun k => hs' k (hCk k)
    refine ⟨fun t => ∑ k, t⁻¹ * g k t⁻¹, perSys_sum fun k => ?_, ?_⟩
    · have := (hg k).2 (inv_ne_zero hC0)
      rwa [inv_inv] at this
    have h2 : ∀ k, ∀ᶠ t in 𝓝 s', cau (φ k) (ρ k) (a k) (b k) t⁻¹ = f k t⁻¹ + g k t⁻¹ :=
      fun k => (continuousAt_inv₀ hC0).eventually (hcau k)
    filter_upwards [eventually_all.2 h2, continuousAt_id.eventually_ne hC0] with t ht ht0
    change R t + ∑ k, momGen (φ k) (ρ k) (a k) (b k) t =
      (R t + ∑ k, t⁻¹ * f k t⁻¹) + ∑ k, t⁻¹ * g k t⁻¹
    rw [add_assoc, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [momGen_eq (φ k) (ρ k) (a k) (b k) (show t ≠ 0 from ht0), ht k]
    ring


/-! ## The assembly -/

theorem GermSystem.mono' {Ω Ω' : Set ℂ} {A : ℂ → (ℂ → ℂ) → Prop} (h : GermSystem Ω A)
    (hsub : Ω' ⊆ Ω) : GermSystem Ω' A where
  congr := h.congr
  zero := h.zero
  add := h.add
  neg := h.neg
  loc s hs := h.loc s (hsub hs)

/-- The straight segment from `p` to `q`. -/
def segC (p q : ℂ) (τ : I) : ℂ := p + ((τ : ℝ) : ℂ) * (q - p)

theorem continuous_segC (p q : ℂ) : Continuous (segC p q) :=
  continuous_const.add ((Complex.continuous_ofReal.comp continuous_subtype_val).mul
    continuous_const)

theorem segC_zero (p q : ℂ) : segC p q 0 = p := by simp [segC]

theorem segC_one (p q : ℂ) : segC p q 1 = q := by simp [segC]

theorem segC_mem_convex {S : Set ℂ} (hS : Convex ℝ S) {p q : ℂ} (hp : p ∈ S) (hq : q ∈ S)
    (τ : I) : segC p q τ ∈ S := by
  have := hS.add_smul_sub_mem hp hq ⟨τ.2.1, τ.2.2⟩
  simpa [segC, Complex.real_smul] using this

/-- **Assembly.**  A difference of two branches of the moment generating function of `M`, for
an arc–period decomposition of `M` with datum `𝒟` whose periods form a local system on the good
set, is on an initial interval of the ray analytic with germs in `PerSys 𝒟`. -/
theorem perSys_ray_of_decomp {M : ℕ → ℂ} {r : ℝ} {S₀ : Set ℂ} {R : ℂ → ℂ}
    (DQ : ArcPerDecomp M 𝒟 r φ ρ a b R S₀) (hA : GermSystem {z | 𝒟.Good z} (PerSys 𝒟))
    {Δ : ℝ → ℂ} (h : VarOf M Δ) :
    ∃ (D : ℂ → ℂ) (ε : ℝ), 0 < ε ∧ (∀ x : ℝ, 0 < x → x < ε → AnalyticAt ℂ D (x : ℂ)) ∧
      (∀ x : ℝ, 0 < x → x < ε → PerSys 𝒟 (x : ℂ) D) ∧
      ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), Δ t = D (t : ℂ) := by
  obtain ⟨G, ρ', t₀, t₁, γ, γ', F, F', Φ, Φ', hG, ht₀, ht₁, hγ, hγ', h0, h0', h1, h1', hF, hF',
    hF0, hF0', hΦ, hΦ1, hΦ1', hΔ⟩ := h
  have hcrit : ∀ k, {x : ℝ | x ∈ Icc (a k) (b k) ∧ deriv (φ k) (x : ℂ) = 0}.Finite := by
    intro k
    have := (DQ.arc k).crit
    exact this
  set Ω := (lsing 𝒟 φ a b S₀)ᶜ with hΩ
  have hsingfin := lsing_finite DQ.good DQ.fin hcrit
  have hfin : Ωᶜ.Finite := by rw [hΩ, compl_compl]; exact hsingfin
  have hΩo : IsOpen Ω := hsingfin.isClosed.isOpen_compl
  have hΩA := Leray.GermSystem.mono' hA (Ω' := Ω) fun z hz => good_of_notMem_lsing hz
  have hGo : IsOpen {z | 𝒟.Good z} := by
    have := DQ.good.isClosed.isOpen_compl
    simpa [compl_ofPred] using this
  have hGfin : {z | 𝒟.Good z}ᶜ.Finite := by
    have : {z | 𝒟.Good z}ᶜ = {z | ¬ 𝒟.Good z} := rfl
    rw [this]; exact DQ.good
  have hvol := volume_cutSetG (ρ := ρ) DQ.arc
  have hC : ∀ s ∈ Ω, ∃ᶠ s' in 𝓝 s, s' ∉ cutSet φ a b := fun s _ => by
    intro h
    have h' : cutSet φ a b ∈ 𝓝 s := by
      filter_upwards [h] with z hz using not_not.1 hz
    exact (Measure.measure_pos_of_mem_nhds volume h').ne' hvol
  have hloc : ∀ s ∈ Ω, ∃ f, Adm (PerSys 𝒟) (cutSet φ a b) (jFun φ ρ a b R) s f :=
    fun s hs => adm_jFunG DQ.arc (DQ.analytic_R s fun h => hs (Or.inl (Or.inr h))) hs
  have hρ' : 0 < ρ' := (norm_nonneg _).trans_lt ht₀
  have hGa := chk_analytic hρ' hG
  have hJG : ∀ t : ℂ, ‖t‖ < min r ρ' → jFun φ ρ a b R t = G t := by
    intro t ht
    have h1 : ‖t‖ < r := ht.trans_le (min_le_left _ _)
    have h2 : ‖t‖ < ρ' := ht.trans_le (min_le_right _ _)
    exact ((DQ.sum_eq t h1).unique (hG t h2))
  have hpre : {x : ℝ | (x : ℂ) ∈ Ωᶜ}.Finite :=
    hfin.preimage Complex.ofReal_injective.injOn
  obtain ⟨ε, hε, hεle, hεB⟩ := exists_Ioo_avoid hpre (lt_min DQ.pos hρ')
  set s₀ : ℝ := ε / 2 with hs₀
  have hs₀p : 0 < s₀ := by positivity
  have hs₀Ω : (s₀ : ℂ) ∈ Ω := by
    by_contra hc
    exact hεB s₀ ⟨hs₀p, by linarith⟩ hc
  have hs₀n : ‖(s₀ : ℂ)‖ < min r ρ' := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs₀p]; linarith
  have hadm₀ : Adm (PerSys 𝒟) (cutSet φ a b) (jFun φ ρ a b R) (s₀ : ℂ) G := by
    refine ⟨hGa _ (mem_ball_zero_iff.2 (hs₀n.trans_le (min_le_right _ _))), ?_⟩
    have hball : ∀ᶠ s' in 𝓝 (s₀ : ℂ), ‖s'‖ < min r ρ' :=
      continuous_norm.continuousAt.eventually_lt continuousAt_const hs₀n
    filter_upwards [eventually_eventually_nhds.2 hball] with s' hs' _
    refine ⟨fun _ => 0, perSys_zero s', ?_⟩
    filter_upwards [hs'] with z hz
    rw [hJG z hz, add_zero]
  set sg : I → ℂ := segC (s₀ : ℂ) t₀ with hsg
  have hsgb : ∀ τ, sg τ ∈ ball (0 : ℂ) ρ' := segC_mem_convex (convex_ball _ _)
    (mem_ball_zero_iff.2 (hs₀n.trans_le (min_le_right _ _))) (mem_ball_zero_iff.2 ht₀)
  have hsgF : IsContinuation sg (fun _ => G) :=
    Monodromy.isContinuation_const fun τ => hGa _ (hsgb τ)
  have hPs : ∀ᶠ s in 𝓝[≠] t₀, Adm (PerSys 𝒟) (cutSet φ a b) (jFun φ ρ a b R) s G := by
    have := IsContinuation.adm_punctured hΩA hC hloc hΩo hfin (continuous_segC _ _) hsgF
      (by rw [segC_zero]; exact Incl.Adm.punctured hadm₀) 1
    rwa [segC_one] at this
  have hpath : ∀ {γ : I → ℂ} {F : I → ℂ → ℂ}, Continuous γ → γ 0 = t₀ → γ 1 = (t₁ : ℂ) →
      IsContinuation γ F → F 0 =ᶠ[𝓝 t₀] G →
      ∀ᶠ s in 𝓝[≠] (t₁ : ℂ), Adm (PerSys 𝒟) (cutSet φ a b) (jFun φ ρ a b R) s (F 1) := by
    intro γ F hγ h0 h1 hF hF0
    have hstart : ∀ᶠ s in 𝓝[≠] (γ 0), Adm (PerSys 𝒟) (cutSet φ a b) (jFun φ ρ a b R) s (F 0) := by
      rw [h0]
      filter_upwards [hPs, (eventually_eventually_nhds.2 hF0).filter_mono nhdsWithin_le_nhds]
        with s hs he
      exact OneVar.Adm.congr hs (EventuallyEq.symm he)
    have := IsContinuation.adm_punctured hΩA hC hloc hΩo hfin hγ hF hstart 1
    rwa [h1] at this
  obtain ⟨r₁, hr₁, hΦa⟩ := (hΦ t₁ ht₁ le_rfl).1.exists_ball_analyticOnNhd
  obtain ⟨r₂, hr₂, hΦa'⟩ := (hΦ t₁ ht₁ le_rfl).2.exists_ball_analyticOnNhd
  set r₃ := min r₁ r₂ with hr₃
  have hr₃0 : 0 < r₃ := lt_min hr₁ hr₂
  have hDa : AnalyticOnNhd ℂ (fun z => Φ z - Φ' z) (ball (t₁ : ℂ) r₃) := fun z hz =>
    (hΦa z (ball_subset_ball (min_le_left _ _) hz)).sub
      (hΦa' z (ball_subset_ball (min_le_right _ _) hz))
  have hball₃ : ∀ᶠ s in 𝓝[≠] (t₁ : ℂ), s ∈ ball (t₁ : ℂ) r₃ :=
    nhdsWithin_le_nhds (ball_mem_nhds _ hr₃0)
  obtain ⟨s₁, ⟨⟨⟨⟨hs₁a, hs₁b⟩, hs₁Ω⟩, hs₁B⟩, hs₁Φ⟩, hs₁Φ'⟩ :=
    ((((((hpath hγ h0 h1 hF hF0).and (hpath hγ' h0' h1' hF' hF0')).and
      (eventually_mem_of_finite_compl hfin (t₁ : ℂ))).and hball₃).and
      ((eventually_eventually_nhds.2 hΦ1).filter_mono nhdsWithin_le_nhds)).and
      ((eventually_eventually_nhds.2 hΦ1').filter_mono nhdsWithin_le_nhds)).exists
  have hsub := Adm.sub_mem hΩA hs₁Ω (hC s₁ hs₁Ω) hs₁a hs₁b
  have hD : PerSys 𝒟 s₁ (fun z => Φ z - Φ' z) := by
    refine hsub.congr ?_
    filter_upwards [hs₁Φ, hs₁Φ'] with z e e'
    rw [e, e']
  -- transport the element along the segment `s₁ → t₁`, then down the ray
  have ht₁P : ∀ᶠ s in 𝓝[≠] (t₁ : ℂ), PerSys 𝒟 s (fun z => Φ z - Φ' z) := by
    have := perSys_along hA hGo hGfin (continuous_segC s₁ (t₁ : ℂ))
      (fun τ => hDa _ (segC_mem_convex (convex_ball _ _) hs₁B (mem_ball_self hr₃0) τ))
      (by rw [segC_zero]; exact hD.spread.filter_mono nhdsWithin_le_nhds)
    rwa [segC_one] at this
  have hpreG : {x : ℝ | (x : ℂ) ∈ {z | 𝒟.Good z}ᶜ}.Finite :=
    hGfin.preimage Complex.ofReal_injective.injOn
  obtain ⟨ε', hε', hε'le, hε'B⟩ := exists_Ioo_avoid hpreG ht₁
  have hgoodx : ∀ x : ℝ, 0 < x → x < ε' → 𝒟.Good (x : ℂ) := fun x h1 h2 => by
    by_contra hc; exact hε'B x ⟨h1, h2⟩ hc
  have hanx : ∀ x : ℝ, 0 < x → x ≤ t₁ → AnalyticAt ℂ (fun z => Φ z - Φ' z) (x : ℂ) :=
    fun x h1 h2 => (hΦ x h1 h2).1.sub (hΦ x h1 h2).2
  refine ⟨fun z => Φ z - Φ' z, ε', hε', fun x h1 h2 => hanx x h1 (h2.le.trans hε'le),
    fun x h1 h2 => ?_, hΔ⟩
  have hx : x ≤ t₁ := h2.le.trans hε'le
  have hseg : ∀ τ : I, ∃ y : ℝ, x ≤ y ∧ y ≤ t₁ ∧ segC (t₁ : ℂ) (x : ℂ) τ = (y : ℂ) := by
    intro τ
    refine ⟨t₁ + τ * (x - t₁), ?_, ?_, by simp [segC]⟩
    · nlinarith [τ.2.1, τ.2.2]
    · nlinarith [τ.2.1, τ.2.2]
  have := perSys_along hA hGo hGfin (continuous_segC (t₁ : ℂ) (x : ℂ))
    (fun τ => by
      obtain ⟨y, hy1, hy2, hy⟩ := hseg τ
      rw [hy]; exact hanx y (h1.trans_le hy1) hy2)
    (by rw [segC_zero]; exact ht₁P)
  rw [segC_one] at this
  exact perSys_of_punctured hA (hgoodx x h1 h2) (hanx x h1 hx) this

end SemialgMoments.ArithVar.Leray
