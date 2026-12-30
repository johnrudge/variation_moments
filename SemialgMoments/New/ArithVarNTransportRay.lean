module

public import SemialgMoments.New.ArithVarNTransportOne
public import SemialgMoments.New.ArithVarNMain
public import SemialgMoments.New.ArithVarInclOneVar

/-!
# `TransportHyp n` from a fibre local system and the transport lemma on clean rays

`TransportHyp n` (paper: transport lemma + Corollary rays) is about a **sum** of fibre-period
germs of several cube data, continued along the ray `(0, x₁]` (in `t = 1/s`), which may cross
singular values of the individual pieces; only the sum is assumed analytic along the ray.  Here
it is reduced to two narrower inputs about **one** cube datum:

* `FibLocSysHyp 𝔇` (paper Section 8.3, local triviality of `(F_s, F_s ∩ D)` off a finite set): the
  fibre-period germs `Afib` form a local system (`BranchSys`) off a finite set `E`;
* `RayFibHyp 𝔇` (paper: Lemma "transport of a relative period" for the fibre pair, i.e. Hardt
  triviality over the ray + triangulation + integration over semialgebraic chains): one
  fibre-period germ, continued along a ray `(0, x₁]` **avoiding** a finite bad set, is in
  `2πi ℐ_q` near `0+`.

Proved here (the content of Corollary rays (2) beyond the transport lemma):

* `tA_branchSys`, `tA1_branchSys`: the sum / single systems in the `t`-plane are local systems;
* `branch_of_segment`: membership of an analytic function in a local system propagates along
  a real segment, also through finitely many singular points (`IsContinuation.branch_punctured`);
* `exists_seg_continuation`: a germ of a local system continues along a whole half-open segment
  `(0, x₂]` (infimum argument, gluing along vertical lines);
* `transportHyp_of_fib`: `(∀ 𝔇, FibLocSysHyp 𝔇) → (∀ 𝔇, RayFibHyp 𝔇) → TransportHyp n`
  (for the data of dimension `≤ n`): cross the singular points with the sum, split the sum into
  its pieces below them, continue each piece, apply the transport lemma, add up.
-/

@[expose] public section
noncomputable section

open Filter Topology Polynomial Problem26 Set MeasureTheory Metric unitInterval

namespace SemialgMoments.ArithVar.VarN

open SemialgMoments.OneVar CubeDatum SemialgMoments.Monodromy

/-! ## The two hypotheses -/

/-- **Fibre local system** (paper Section 8.3): off a finite set, the germs `2πi ∫_{η_s} Res ω` of
smooth families of relative cycles of `(F_s, F_s ∩ D)` form a local system. -/
def FibLocSysHyp (𝔇 : CubeDatum) : Prop :=
  ∃ E : Set ℂ, E.Finite ∧ BranchSys Eᶜ 𝔇.Afib

/-- **Transport of one fibre period along a clean ray** (paper: Lemma transport, fibre pair).
There is a finite set `E` such that whenever `g` is analytic along `(0, x₁]`, the ray
`s = 1/x`, `0 < x ≤ x₁`, avoids `E`, and near `x₁` `g(t) = t⁻¹ a(1/t)` with `a` a fibre-period
germ at `1/x₁`, then `g ∈ 2πi ℐ_q` near `0+`. -/
def RayFibHypK (k : Set ℝ) (𝔇 : CubeDatum) : Prop :=
  ∃ E : Set ℂ, E.Finite ∧ ∀ (x₁ : ℝ) (g a : ℂ → ℂ), 0 < x₁ →
    (∀ x : ℝ, 0 < x → x ≤ x₁ → (x : ℂ)⁻¹ ∉ E) → 𝔇.Afib (x₁ : ℂ)⁻¹ a →
    g =ᶠ[𝓝 (x₁ : ℂ)] (fun z => z⁻¹ * a z⁻¹) →
    (∀ x : ℝ, 0 < x → x ≤ x₁ → AnalyticAt ℂ g x) → InTwoPiIK k (𝔇.q + 1) fun r => g r

/-- `RayFibHypK` without parameters. -/
def RayFibHyp (𝔇 : CubeDatum) : Prop := RayFibHypK ∅ 𝔇

/-! ## The systems in the `t`-plane -/

/-- One fibre-period germ in the `t`-plane: `t⁻¹ a(1/t)`. -/
def tA1 (𝔇 : CubeDatum) (t : ℂ) (g : ℂ → ℂ) : Prop :=
  ∃ a : ℂ → ℂ, 𝔇.Afib t⁻¹ a ∧ g =ᶠ[𝓝 t] fun z => z⁻¹ * a z⁻¹

theorem isOpen_inv_preimage_ball (c : ℂ) (r : ℝ) : IsOpen {z : ℂ | z ≠ 0 ∧ z⁻¹ ∈ ball c r} :=
  continuousOn_inv₀.isOpen_inter_preimage isOpen_ne isOpen_ball

/-- **The single `t`-plane system is a local system.** -/
theorem tA1_branchSys {𝔇 : CubeDatum} {E Ω : Set ℂ} (hB : BranchSys Eᶜ 𝔇.Afib) (hΩo : IsOpen Ω)
    (hΩ : ∀ t ∈ Ω, t ≠ 0 ∧ t⁻¹ ∉ E) : BranchSys Ω (tA1 𝔇) where
  congr := by
    rintro s f g ⟨a, ha, hf⟩ hfg
    exact ⟨a, ha, hfg.symm.trans hf⟩
  loc := by
    intro s₀ hs₀
    obtain ⟨hs₀0, hs₀E⟩ := hΩ s₀ hs₀
    obtain ⟨r, hr, hlocr⟩ := hB.loc s₀⁻¹ hs₀E
    set V : Set ℂ := Ω ∩ {z | z ≠ 0 ∧ z⁻¹ ∈ ball s₀⁻¹ r} with hV
    have hVo : IsOpen V := hΩo.inter (isOpen_inv_preimage_ball _ _)
    have hs₀V : s₀ ∈ V := ⟨hs₀, hs₀0, mem_ball_self hr⟩
    obtain ⟨ρ, hρ, hρV⟩ := Metric.isOpen_iff.1 hVo s₀ hs₀V
    refine ⟨ρ, hρ, ?_⟩
    rintro s hs f ⟨a, ha, hf⟩
    have hsV := hρV hs
    have hs0 : s ≠ 0 := hsV.2.1
    obtain ⟨a', ha'a, ha'e, ha'B⟩ := hlocr s⁻¹ hsV.2.2 a ha
    refine ⟨fun z => z⁻¹ * a' z⁻¹, ?_, ?_, ?_⟩
    · intro z hz
      have hzV := hρV hz
      exact (analyticAt_inv hzV.2.1).mul ((ha'a z⁻¹ hzV.2.2).comp (analyticAt_inv hzV.2.1))
    · refine EventuallyEq.symm (hf.trans ?_)
      filter_upwards [eventuallyEq_comp_inv hs0 ha'e] with z hz
      rw [hz]
    · intro s' hs'
      exact ⟨a', ha'B s'⁻¹ (hρV hs').2.2, EventuallyEq.rfl⟩

/-- **The sum `t`-plane system is a local system.** -/
theorem tA_branchSys {J : ℕ} {𝔇 : Fin J → CubeDatum} {E : Fin J → Set ℂ} {Ω : Set ℂ}
    (hB : ∀ j, BranchSys (E j)ᶜ (𝔇 j).Afib) (hΩo : IsOpen Ω)
    (hΩ : ∀ t ∈ Ω, t ≠ 0 ∧ ∀ j, t⁻¹ ∉ E j) : BranchSys Ω (tA 𝔇) where
  congr := by
    rintro s f g ⟨a, ha, hf⟩ hfg
    exact ⟨a, ha, hfg.symm.trans hf⟩
  loc := by
    intro s₀ hs₀
    obtain ⟨hs₀0, hs₀E⟩ := hΩ s₀ hs₀
    have hloc := fun j => (hB j).loc s₀⁻¹ (hs₀E j)
    choose r hr hlocr using hloc
    set V : Set ℂ := Ω ∩ ({z | z ≠ 0} ∩ ⋂ j, {z : ℂ | z ≠ 0 ∧ z⁻¹ ∈ ball s₀⁻¹ (r j)}) with hV
    have hVo : IsOpen V :=
      hΩo.inter (isOpen_ne.inter (isOpen_iInter_of_finite fun j => isOpen_inv_preimage_ball _ _))
    have hs₀V : s₀ ∈ V := ⟨hs₀, hs₀0, mem_iInter.2 fun j => ⟨hs₀0, mem_ball_self (hr j)⟩⟩
    obtain ⟨ρ, hρ, hρV⟩ := Metric.isOpen_iff.1 hVo s₀ hs₀V
    have hmem : ∀ z ∈ ball s₀ ρ, z ≠ 0 ∧ ∀ j, z⁻¹ ∈ ball s₀⁻¹ (r j) := fun z hz =>
      ⟨(hρV hz).2.1, fun j => (mem_iInter.1 (hρV hz).2.2 j).2⟩
    refine ⟨ρ, hρ, ?_⟩
    rintro s hs f ⟨a, ha, hf⟩
    have hs0 : s ≠ 0 := (hmem s hs).1
    have hext := fun j => hlocr j s⁻¹ ((hmem s hs).2 j) (a j) (ha j)
    choose a' ha'a ha'e ha'B using hext
    refine ⟨fun z => ∑ j, z⁻¹ * a' j z⁻¹, ?_, ?_, ?_⟩
    · intro z hz
      have hz' := hmem z hz
      refine Finset.analyticAt_fun_sum _ fun j _ => ?_
      exact (analyticAt_inv hz'.1).mul ((ha'a j z⁻¹ (hz'.2 j)).comp (analyticAt_inv hz'.1))
    · refine EventuallyEq.symm (hf.trans ?_)
      have := fun j => eventuallyEq_comp_inv hs0 (ha'e j)
      filter_upwards [eventually_all.2 this] with z hz
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hz j]
    · intro s' hs'
      exact ⟨a', fun j => ha'B j s'⁻¹ ((hmem s' hs').2 j), EventuallyEq.rfl⟩

/-! ## Propagation along a real segment -/

variable {Ω : Set ℂ} {B : ℂ → (ℂ → ℂ) → Prop}

/-- Near a point of `Ω` at which `g` is analytic and in `B`, `g` is in `B`. -/
theorem BranchSys.eventually_of_mem (hB : BranchSys Ω B) {g : ℂ → ℂ} {s : ℂ} (hsΩ : s ∈ Ω)
    (hg : AnalyticAt ℂ g s) (h : B s g) : ∀ᶠ s' in 𝓝 s, B s' g := by
  obtain ⟨r, hr, hga⟩ := hg.exists_ball_analyticOnNhd
  obtain ⟨ρ, hρ, -, hall⟩ := hB.ball_all isOpen_ball hga (mem_ball_self hr) hsΩ
  filter_upwards [ball_mem_nhds s hρ] with s' hs' using hall s (mem_ball_self hρ) h s' hs'

/-- At a point of `Ω` at which `g` is analytic, `B` on a punctured neighbourhood gives `B`. -/
theorem BranchSys.of_punctured (hB : BranchSys Ω B) {g : ℂ → ℂ} {s : ℂ} (hsΩ : s ∈ Ω)
    (hg : AnalyticAt ℂ g s) (h : ∀ᶠ s' in 𝓝[≠] s, B s' g) : B s g := by
  obtain ⟨r, hr, hga⟩ := hg.exists_ball_analyticOnNhd
  obtain ⟨ρ, hρ, -, hall⟩ := hB.ball_all isOpen_ball hga (mem_ball_self hr) hsΩ
  obtain ⟨s', h1, h2⟩ := (h.and (nhdsWithin_le_nhds (ball_mem_nhds s hρ))).exists
  exact hall s' h2 h1 s (mem_ball_self hρ)

/-- **Propagation along a real segment, through singular points.** -/
theorem branch_of_segment (hB : BranchSys Ω B) (hfin : Ωᶜ.Finite) {x₁ x₂ : ℝ} (h12 : x₂ ≤ x₁)
    (hx₁ : (x₁ : ℂ) ∈ Ω) (hx₂ : (x₂ : ℂ) ∈ Ω) {g : ℂ → ℂ}
    (han : ∀ x : ℝ, x₂ ≤ x → x ≤ x₁ → AnalyticAt ℂ g x) (h1 : B x₁ g) : B x₂ g := by
  set γ : I → ℂ := fun τ => ((x₁ + (τ : ℝ) * (x₂ - x₁) : ℝ) : ℂ) with hγ
  have hγc : Continuous γ := Complex.continuous_ofReal.comp
    (continuous_const.add (continuous_subtype_val.mul continuous_const))
  have hγm : ∀ τ : I, x₂ ≤ x₁ + (τ : ℝ) * (x₂ - x₁) ∧ x₁ + (τ : ℝ) * (x₂ - x₁) ≤ x₁ := by
    intro τ
    have h0 := τ.2.1
    have h1' := τ.2.2
    constructor <;> nlinarith
  have hF : IsContinuation γ (fun _ => g) :=
    ⟨fun τ => han _ (hγm τ).1 (hγm τ).2, fun _ => Eventually.of_forall fun _ => EventuallyEq.rfl⟩
  have hγ0 : γ 0 = x₁ := by simp [hγ]
  have hγ1 : γ 1 = x₂ := by simp [hγ]
  have h0 : ∀ᶠ s in 𝓝[≠] (γ 0), B s g := by
    rw [hγ0]
    exact nhdsWithin_le_nhds (hB.eventually_of_mem hx₁ (han x₁ h12 le_rfl) h1)
  have := VarN.IsContinuation.branch_punctured hB hfin hγc hF h0 1
  rw [hγ1] at this
  exact hB.of_punctured hx₂ (han x₂ le_rfl h12) this

/-! ## Continuation along a half-open segment -/

/-- Gluing along the vertical line `Re z = c`. -/
theorem glue_left {F f : ℂ → ℂ} {c : ℝ} (hc : F =ᶠ[𝓝 (c : ℂ)] f) {x : ℝ} (hx : c ≤ x) :
    (fun z : ℂ => if c ≤ z.re then F z else f z) =ᶠ[𝓝 (x : ℂ)] F := by
  rcases hx.lt_or_eq with hx | rfl
  · have : ∀ᶠ z in 𝓝 (x : ℂ), c < z.re :=
      (Complex.continuous_re.continuousAt.eventually (lt_mem_nhds (by simpa using hx)))
    filter_upwards [this] with z hz
    simp [hz.le]
  · filter_upwards [hc] with z hz
    split_ifs
    · rfl
    · exact hz.symm

theorem glue_right {F f : ℂ → ℂ} {c x : ℝ} (hx : x < c) :
    (fun z : ℂ => if c ≤ z.re then F z else f z) =ᶠ[𝓝 (x : ℂ)] f := by
  have : ∀ᶠ z in 𝓝 (x : ℂ), z.re < c :=
    (Complex.continuous_re.continuousAt.eventually (gt_mem_nhds (by simpa using hx)))
  filter_upwards [this] with z hz
  simp [not_le.2 hz]

/-- `F` continues `f` from `x₂` down to `δ`, inside `B`. -/
def GoodOn (B : ℂ → (ℂ → ℂ) → Prop) (x₂ : ℝ) (f : ℂ → ℂ) (δ : ℝ) : Prop :=
  ∃ F : ℂ → ℂ, F =ᶠ[𝓝 (x₂ : ℂ)] f ∧ ∀ x : ℝ, δ ≤ x → x ≤ x₂ → AnalyticAt ℂ F x ∧ B x F

theorem GoodOn.mono {x₂ : ℝ} {f : ℂ → ℂ} {δ δ' : ℝ} (h : GoodOn B x₂ f δ) (hδ : δ ≤ δ') :
    GoodOn B x₂ f δ' := by
  obtain ⟨F, hF, hF'⟩ := h
  exact ⟨F, hF, fun x hx hx' => hF' x (hδ.trans hx) hx'⟩

/-- One extension step. -/
theorem GoodOn.extend (hB : BranchSys Ω B) {x₂ : ℝ} {f : ℂ → ℂ} {T : ℝ} (hTΩ : (T : ℂ) ∈ Ω) :
    ∃ ρ > 0, ∀ δ' : ℝ, T ≤ δ' → δ' < T + ρ → δ' ≤ x₂ → GoodOn B x₂ f δ' →
      GoodOn B x₂ f (T - ρ / 2) := by
  obtain ⟨ρ, hρ, hloc⟩ := hB.loc T hTΩ
  refine ⟨ρ, hρ, fun δ' h1 h2 h3 ⟨F, hFe, hF⟩ => ?_⟩
  have hδ'b : (δ' : ℂ) ∈ ball (T : ℂ) ρ := by
    rw [mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      abs_lt]
    constructor <;> linarith
  obtain ⟨f', hf'a, hf'e, hf'B⟩ := hloc δ' hδ'b F (hF δ' le_rfl h3).2
  refine ⟨fun z => if δ' ≤ z.re then F z else f' z, ?_, fun x hx hx' => ?_⟩
  · exact (glue_left hf'e.symm h3).trans hFe
  · rcases le_or_gt δ' x with hxδ | hxδ
    · have he := glue_left hf'e.symm hxδ
      exact ⟨(hF x hxδ hx').1.congr he.symm, hB.congr (hF x hxδ hx').2 he.symm⟩
    · have he := glue_right (F := F) (f := f') hxδ
      have hxb : (x : ℂ) ∈ ball (T : ℂ) ρ := by
        rw [mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
          abs_lt]
        constructor <;> linarith
      exact ⟨(hf'a x hxb).congr he.symm, hB.congr (hf'B x hxb) he.symm⟩

/-- **Continuation of a germ of a local system along `(0, x₂]`.** -/
theorem exists_seg_continuation (hB : BranchSys Ω B) {x₂ : ℝ} (hx₂ : 0 < x₂)
    (hΩ : ∀ x : ℝ, 0 < x → x ≤ x₂ → (x : ℂ) ∈ Ω) {f : ℂ → ℂ} (hf : B x₂ f) :
    ∃ F : ℂ → ℂ, F =ᶠ[𝓝 (x₂ : ℂ)] f ∧ ∀ x : ℝ, 0 < x → x ≤ x₂ → AnalyticAt ℂ F x ∧ B x F := by
  -- every level `δ ∈ (0, x₂]` is reachable
  have hall : ∀ δ : ℝ, 0 < δ → δ ≤ x₂ → GoodOn B x₂ f δ := by
    have hstart : GoodOn B x₂ f x₂ := by
      obtain ⟨ρ, hρ, hloc⟩ := hB.loc x₂ (hΩ x₂ hx₂ le_rfl)
      obtain ⟨f', hf'a, hf'e, hf'B⟩ := hloc x₂ (mem_ball_self hρ) f hf
      refine ⟨f', hf'e, fun x hx hx' => ?_⟩
      have : x = x₂ := le_antisymm hx' hx
      subst this
      exact ⟨hf'a _ (mem_ball_self hρ), hf'B _ (mem_ball_self hρ)⟩
    by_contra hcon
    simp only [not_forall, exists_prop] at hcon
    obtain ⟨δ₀, hδ₀, hδ₀x, hδ₀n⟩ := hcon
    set S : Set ℝ := {δ | δ ≤ x₂ ∧ GoodOn B x₂ f δ} with hS
    have hSne : S.Nonempty := ⟨x₂, le_rfl, hstart⟩
    have hSb : ∀ δ ∈ S, δ₀ < δ := by
      intro δ hδ
      by_contra h
      exact hδ₀n (hδ.2.mono (not_lt.1 h))
    have hbdd : BddBelow S := ⟨δ₀, fun δ hδ => (hSb δ hδ).le⟩
    set T := sInf S with hT
    have hTδ : δ₀ ≤ T := le_csInf hSne fun δ hδ => (hSb δ hδ).le
    have hTx : T ≤ x₂ := csInf_le hbdd ⟨le_rfl, hstart⟩
    have hT0 : 0 < T := hδ₀.trans_le hTδ
    obtain ⟨ρ, hρ, hext⟩ := GoodOn.extend (x₂ := x₂) (f := f) hB (hΩ T hT0 hTx)
    obtain ⟨δ', hδ'S, hδ'lt⟩ := exists_lt_of_csInf_lt hSne (show sInf S < T + ρ by linarith)
    have hTδ' : T ≤ δ' := csInf_le hbdd hδ'S
    have hgood := hext δ' hTδ' hδ'lt hδ'S.1 hδ'S.2
    set δ₁ := max (T - ρ / 2) (T / 2) with hδ₁
    have hδ₁S : δ₁ ∈ S := ⟨by rw [hδ₁]; exact max_le (by linarith) (by linarith),
      hgood.mono (le_max_left _ _)⟩
    have := csInf_le hbdd hδ₁S
    rw [← hT] at this
    have : δ₁ < T := max_lt (by linarith) (by linarith)
    linarith
  -- glue the levels `x₂ / (m + 2)`
  have hlev : ∀ m : ℕ, GoodOn B x₂ f (x₂ / (m + 2)) := fun m =>
    hall _ (by positivity) (div_le_self hx₂.le (by linarith))
  choose F hFe hF using hlev
  -- uniqueness: all `F m` agree with `F 0`... we glue by levels
  have huniq : ∀ m m' : ℕ, ∀ x : ℝ, x₂ / (min m m' + 2) ≤ x → x ≤ x₂ →
      F m =ᶠ[𝓝 (x : ℂ)] F m' := by
    intro m m' x hx hx'
    set a : ℝ := x₂ / (min m m' + 2) with ha
    have ha0 : 0 < a := by positivity
    have ham : x₂ / (m + 2) ≤ a := div_le_div_of_nonneg_left hx₂.le (by positivity)
      (by exact_mod_cast (by omega : min m m' + 2 ≤ m + 2))
    have ham' : x₂ / (m' + 2) ≤ a := div_le_div_of_nonneg_left hx₂.le (by positivity)
      (by exact_mod_cast (by omega : min m m' + 2 ≤ m' + 2))
    set D : ℂ → ℂ := fun z => F m z - F m' z with hD
    have hDa : ∀ y : ℝ, y ∈ Icc a x₂ → AnalyticAt ℂ D y := fun y hy =>
      (hF m y (ham.trans hy.1) hy.2).1.sub (hF m' y (ham'.trans hy.1) hy.2).1
    have hD1 : ∀ᶠ z in 𝓝 (x₂ : ℂ), D z = 0 := by
      filter_upwards [hFe m, hFe m'] with z h1 h2
      simp [hD, h1, h2]
    have hanR : AnalyticOnNhd ℝ (fun y : ℝ => D (y : ℂ)) (Icc a x₂) := fun y hy =>
      ((hDa y hy).restrictScalars (𝕜 := ℝ)).comp (Complex.ofRealCLM.analyticAt y)
    have hev : (fun y : ℝ => D (y : ℂ)) =ᶠ[𝓝 x₂] 0 :=
      (Complex.continuous_ofReal.tendsto x₂).eventually hD1
    have hx2a : a ≤ x₂ := div_le_self hx₂.le (by linarith)
    have hzero := hanR.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_Icc
      (right_mem_Icc.2 hx2a) hev
    -- the germ at `x` vanishes
    have hDx : AnalyticAt ℂ D x := hDa x ⟨hx, hx'⟩
    have hfreq : ∃ᶠ z in 𝓝[≠] (x : ℂ), D z = 0 := by
      -- real points of `[a, x₂]` near `x`, different from `x`
      rcases hx'.lt_or_eq with hlt | heq
      · have ht : Tendsto (fun y : ℝ => (y : ℂ)) (𝓝[>] x) (𝓝[≠] (x : ℂ)) := by
          refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
          · exact (Complex.continuous_ofReal.tendsto x).mono_left nhdsWithin_le_nhds
          · filter_upwards [self_mem_nhdsWithin] with y hy
            exact fun h => (ne_of_gt hy) (Complex.ofReal_injective h)
        refine ht.frequently (Eventually.frequently ?_)
        filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT hlt] with y hy hy'
        exact hzero ⟨hx.trans (le_of_lt hy), hy'.2.le⟩
      · have ht := tendsto_ofReal_left x
        refine ht.frequently (Eventually.frequently ?_)
        have hlt : a < x := by
          rw [heq]; exact lt_of_lt_of_le (div_lt_self hx₂ (by norm_cast; omega)) le_rfl
        filter_upwards [Ioo_mem_nhdsLT hlt] with y hy
        exact hzero ⟨hy.1.le, hy.2.le.trans hx'⟩
    have := hDx.frequently_zero_iff_eventually_zero.1 hfreq
    filter_upwards [this] with z hz
    exact sub_eq_zero.1 hz
  -- the glued function
  set G : ℂ → ℂ := fun z => F ⌈2 * x₂ / z.re⌉₊ z with hG
  have key : ∀ x : ℝ, 0 < x → x ≤ x₂ → ∃ M : ℕ, x₂ / (M + 2) ≤ x ∧ G =ᶠ[𝓝 (x : ℂ)] F M := by
    intro x hx hx'
    set M : ℕ := ⌈4 * x₂ / x⌉₊ with hMdef
    have hM4 : 4 * x₂ / x ≤ M := Nat.le_ceil _
    have hM : x₂ / (M + 2) ≤ x := by
      rw [div_le_iff₀ (by positivity)]
      rw [div_le_iff₀ hx] at hM4
      nlinarith
    refine ⟨M, hM, ?_⟩
    have hnear : ∀ᶠ z in 𝓝 (x : ℂ), x / 2 < z.re ∧ z.re < 2 * x := by
      have hc := Complex.continuous_re.continuousAt (x := (x : ℂ))
      refine (hc.eventually (lt_mem_nhds (by simp; linarith))).and
        (hc.eventually (gt_mem_nhds (by simp; linarith)))
    have hall : ∀ᶠ z in 𝓝 (x : ℂ), ∀ m ∈ Finset.range (M + 1), x₂ / (m + 2) < x →
        F m z = F M z := by
      rw [Finset.eventually_all]
      intro m hm
      by_cases hc : x₂ / (m + 2) < x
      · have hmM : m ≤ M := Nat.lt_succ_iff.1 (Finset.mem_range.1 hm)
        have hmin : min m M = m := min_eq_left hmM
        have := huniq m M x (by rw [hmin]; exact hc.le) hx'
        filter_upwards [this] with z hz using fun _ => hz
      · exact Eventually.of_forall fun z h => absurd h hc
    filter_upwards [hnear, hall] with z hz hz'
    have hre : 0 < z.re := by linarith
    set m : ℕ := ⌈2 * x₂ / z.re⌉₊ with hm
    have hm1 : m ≤ M := by
      apply Nat.ceil_mono
      rw [div_le_div_iff₀ hre hx]
      nlinarith
    have hm2 : x₂ / (m + 2) < x := by
      have h1 : 2 * x₂ / z.re ≤ m := Nat.le_ceil _
      rw [div_le_iff₀ hre] at h1
      rw [div_lt_iff₀ (by positivity)]
      nlinarith
    exact hz' m (Finset.mem_range.2 (by omega)) hm2
  refine ⟨G, ?_, fun x hx hx' => ?_⟩
  · obtain ⟨M, -, hGM⟩ := key x₂ hx₂ le_rfl
    exact hGM.trans (hFe M)
  · obtain ⟨M, hM, hGM⟩ := key x hx hx'
    have := hF M x hM hx'
    exact ⟨this.1.congr hGM.symm, hB.congr this.2 hGM.symm⟩

end SemialgMoments.ArithVar.VarN
