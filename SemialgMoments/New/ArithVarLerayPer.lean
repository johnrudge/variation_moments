module

public import SemialgMoments.New.ArithVarLeraySys
public import SemialgMoments.New.ArithVarLerayLift
public import SemialgMoments.New.ArithVarLerayAnalytic
public import SemialgMoments.New.ArithVarTwoMain

/-!
# Periods of families of paths: local constancy and holomorphy in the parameter

For a datum `𝒟 : PerDatum` and a family `γ` of paths on the curves `P(z, x, w) = 0`
(`IsFam 𝒟 U γ`), with `𝒟` good on `U`:

* `perC_eventuallyEq_of_fam`: two families which agree at `t₀ ∈ U` have the same periods for
  `z ∈ U` near `t₀` (the end points agree, being continuous simple roots of `E(z, ·)` and
  `F(z, ·)`, and the straight-line homotopy between the projections avoids the roots of `B(z, ·)`
  by a tube lemma);
* `analyticAt_perC`: the period `z ↦ perC 𝒟 z (γ z)` is holomorphic at every interior point of
  `U` (the path at `z` is homotopic to a polygon with fixed interior vertices and holomorphically
  moving end points; its period is a finite sum of integrals of functions holomorphic in `z`).

Auxiliary results: `root_eventuallyEq_within`, `eventually_forall_ne_of_continuousOn` (tube
lemma), `hasDerivAt_polyPath`, `per_eq_sum_integral` (periods along piecewise affine paths).
-/

@[expose] public section
noncomputable section

open Filter Topology Set Polynomial unitInterval Problem26
open OAI.NumberTheory.Transcendence

namespace SemialgMoments.ArithVar.Leray

open SemialgMoments.OneVar SemialgMoments.Monodromy SemialgMoments.ArithVar.Two

theorem analyticAt_bev_prod (Q : KZ.Qbar[X][X]) (q : ℂ × ℂ) :
    AnalyticAt ℂ (fun q : ℂ × ℂ => bev Q q.1 q.2) q := by
  have := analyticAt_spec_eval (p := toC Q) q
  simpa only [toC_eval] using this

theorem continuous_bev_prod (Q : KZ.Qbar[X][X]) : Continuous (fun q : ℂ × ℂ => bev Q q.1 q.2) :=
  continuous_iff_continuousAt.2 fun q => (analyticAt_bev_prod Q q).continuousAt

/-- Two continuous (within `U`) roots of a regular family which agree at `t₀` agree near `t₀`
within `U`. -/
theorem root_eventuallyEq_within {p : ℂ[X][X]} {t₀ : ℂ} (ht : t₀ ∈ Regular p) {U : Set ℂ}
    (ht₀ : t₀ ∈ U) {g g' : ℂ → ℂ} (hg : ContinuousWithinAt g U t₀)
    (hg' : ContinuousWithinAt g' U t₀) (hr : ∀ z ∈ U, (Monodromy.spec p z).eval (g z) = 0)
    (hr' : ∀ z ∈ U, (Monodromy.spec p z).eval (g' z) = 0) (h0 : g t₀ = g' t₀) :
    g =ᶠ[𝓝[U] t₀] g' := by
  set B := localBranches ht
  obtain ⟨j, hj⟩ := B.exists_eq B.center_mem (hr t₀ ht₀)
  have key : ∀ f : ℂ → ℂ, ContinuousWithinAt f U t₀ →
      (∀ z ∈ U, (Monodromy.spec p z).eval (f z) = 0) → f t₀ = B.φ j t₀ →
      f =ᶠ[𝓝[U] t₀] B.φ j := by
    intro f hf hfr hf0
    have hne : ∀ᶠ z in 𝓝[U] t₀, ∀ i, i ≠ j → f z ≠ B.φ i z := by
      refine eventually_all.mpr fun i => ?_
      by_cases hij : i = j
      · exact Eventually.of_forall fun _ h => (h hij).elim
      · have hc : ContinuousWithinAt (fun z => f z - B.φ i z) U t₀ :=
          hf.sub ((B.continuousOn i).continuousAt
            (Metric.isOpen_ball.mem_nhds B.center_mem)).continuousWithinAt
        have hne0 : f t₀ - B.φ i t₀ ≠ 0 := by
          rw [hf0]; exact sub_ne_zero.mpr fun h => hij (B.inj _ B.center_mem h).symm
        filter_upwards [hc.eventually (eventually_ne_nhds hne0)] with z hz _ using
          sub_ne_zero.mp hz
    filter_upwards [hne, self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Metric.isOpen_ball.mem_nhds B.center_mem)] with z hz hU hb
    obtain ⟨i, hi⟩ := B.exists_eq hb (hfr z hU)
    by_cases hij : i = j
    · rw [hi, hij]
    · exact absurd hi (hz i hij)
  exact (key g hg hr hj).trans (key g' hg' hr' (h0.symm.trans hj)).symm

/-- **Tube lemma**: a function continuous on `U × [0,1]²`, nonvanishing on `{t₀} × [0,1]²`, is
nonvanishing on `{z} × [0,1]²` for `z ∈ U` near `t₀`. -/
theorem eventually_forall_ne_of_continuousOn {U : Set ℂ} {t₀ : ℂ} (ht₀ : t₀ ∈ U)
    {f : ℂ → I × I → ℂ} (hf : ContinuousOn (fun p : ℂ × (I × I) => f p.1 p.2) (U ×ˢ univ))
    (h0 : ∀ q, f t₀ q ≠ 0) : ∀ᶠ z in 𝓝[U] t₀, ∀ q, f z q ≠ 0 := by
  obtain ⟨W, hWo, hWe⟩ := continuousOn_iff'.1 hf {0}ᶜ isOpen_compl_singleton
  have hsub : ({t₀} : Set ℂ) ×ˢ (univ : Set (I × I)) ⊆ W := by
    rintro ⟨z, q⟩ ⟨hz, -⟩
    rw [mem_singleton_iff] at hz
    subst hz
    have : ((z, q) : ℂ × (I × I)) ∈ (fun p : ℂ × (I × I) => f p.1 p.2) ⁻¹' {0}ᶜ ∩ U ×ˢ univ :=
      ⟨h0 q, ht₀, mem_univ _⟩
    rw [hWe] at this
    exact this.1
  obtain ⟨u, v, hu, -, htu, hv, huv⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_univ hWo hsub
  filter_upwards [nhdsWithin_le_nhds (hu.mem_nhds (htu rfl)), self_mem_nhdsWithin] with z hz hzU
  intro q
  have : ((z, q) : ℂ × (I × I)) ∈ W ∩ U ×ˢ univ := ⟨huv ⟨hz, hv (mem_univ q)⟩, hzU, mem_univ _⟩
  rw [← hWe] at this
  exact this.1

variable {𝒟 : PerDatum}

theorem IsFam.continuous_path {U : Set ℂ} {γ : ℂ → I → ℂ × ℂ} (hγ : IsFam 𝒟 U γ) {z : ℂ}
    (hz : z ∈ U) : Continuous (γ z) :=
  hγ.cont.comp_continuous (f := fun τ : I => (z, τ)) (by fun_prop) fun _ => ⟨hz, mem_univ _⟩

theorem IsFam.continuousWithinAt_param {U : Set ℂ} {γ : ℂ → I → ℂ × ℂ} (hγ : IsFam 𝒟 U γ)
    {t₀ : ℂ} (ht₀ : t₀ ∈ U) (τ : I) : ContinuousWithinAt (fun z => γ z τ) U t₀ :=
  ContinuousWithinAt.comp (g := fun q : ℂ × I => γ q.1 q.2) (f := fun z => (z, τ))
    (hγ.cont (t₀, τ) ⟨ht₀, mem_univ _⟩)
    (continuous_id.prodMk continuous_const).continuousWithinAt fun _ hz => ⟨hz, mem_univ _⟩

theorem IsFam.continuousOn_comp {U : Set ℂ} {γ : ℂ → I → ℂ × ℂ} (hγ : IsFam 𝒟 U γ)
    {X : Type*} [TopologicalSpace X] {s : Set X} {a : X → ℂ} {b : X → I}
    (ha : ContinuousOn a s) (hb : Continuous b) (hs : ∀ x ∈ s, a x ∈ U) :
    ContinuousOn (fun x => γ (a x) (b x)) s :=
  hγ.cont.comp (f := fun x => (a x, b x)) (ha.prodMk hb.continuousOn)
    fun x hx => ⟨hs x hx, mem_univ _⟩

theorem onCurve_of_good {z x w : ℂ} (hg : 𝒟.Good z) (hB : bev 𝒟.B z x ≠ 0)
    (hP : Two.evC 𝒟.P ((z, x), w) = 0) : OnCurve (spec3C 𝒟.P z) (x, w) :=
  ⟨hg.curve x hB, hP⟩

theorem analyticAt_rfunC_comp {N D : KZ.Qbar[X][X][X]} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {f g h : E → ℂ} {e : E} (hf : AnalyticAt ℂ f e) (hg : AnalyticAt ℂ g e)
    (hh : AnalyticAt ℂ h e) (hD : Two.evC D ((f e, g e), h e) ≠ 0) :
    AnalyticAt ℂ (fun y => RfunC N D (f y) (g y) (h y)) e := by
  have k : ∀ Q, AnalyticAt ℂ (fun y => Two.evC Q ((f y, g y), h y)) e := fun Q =>
    (analyticAt_evC Q _).comp ((hf.prod hg).prod hh)
  exact (k N).div (k D) hD

theorem good_G {z : ℂ} (hg : 𝒟.Good z) :
    ∀ x ∈ {x | bev 𝒟.B z x ≠ 0}, x ∈ Regular (spec3C 𝒟.P z) ∧
      ∀ w, (Monodromy.spec (spec3C 𝒟.P z) x).eval w = 0 →
        AnalyticAt ℂ (fun q : ℂ × ℂ => RfunC 𝒟.N 𝒟.D z q.1 q.2) (x, w) := by
  intro x hx
  refine ⟨hg.curve x hx, fun w hw => ?_⟩
  exact analyticAt_rfunC_comp (f := fun _ : ℂ × ℂ => z) analyticAt_const analyticAt_fst
    analyticAt_snd (hg.pole x w hx hw)

/-- Two families of paths which agree at `t₀` have the same periods near `t₀` (relative to `U`). -/
theorem perC_eventuallyEq_of_fam {𝒟 : PerDatum} {t₀ : ℂ} {U : Set ℂ} (ht₀ : t₀ ∈ U)
    (hgood : ∀ z ∈ U, 𝒟.Good z) {γ γ' : ℂ → I → ℂ × ℂ} (hγ : IsFam 𝒟 U γ)
    (hγ' : IsFam 𝒟 U γ') (h0 : γ t₀ = γ' t₀) :
    ∀ᶠ z in 𝓝[U] t₀, perC 𝒟 z (γ z) = perC 𝒟 z (γ' z) := by
  have hE : t₀ ∈ Regular (toC 𝒟.E) := (hgood t₀ ht₀).regE
  have hx : ∀ τ : I, (∀ z ∈ U, bev 𝒟.E z (γ z τ).1 = 0) → (∀ z ∈ U, bev 𝒟.E z (γ' z τ).1 = 0) →
      (fun z => (γ z τ).1) =ᶠ[𝓝[U] t₀] fun z => (γ' z τ).1 := by
    intro τ h1 h2
    refine root_eventuallyEq_within hE ht₀ (hγ.continuousWithinAt_param ht₀ τ).fst
      (hγ'.continuousWithinAt_param ht₀ τ).fst (fun z hz => ?_) (fun z hz => ?_) (by rw [h0])
    · rw [toC_eval]; exact h1 z hz
    · rw [toC_eval]; exact h2 z hz
  have hx0 := hx 0 hγ.end0 hγ'.end0
  have hx1 := hx 1 hγ.end1 hγ'.end1
  have hw0 : (fun z => (γ z 0).2) =ᶠ[𝓝[U] t₀] fun z => (γ' z 0).2 := by
    refine root_eventuallyEq_within (hgood t₀ ht₀).regF ht₀
      (hγ.continuousWithinAt_param ht₀ 0).snd (hγ'.continuousWithinAt_param ht₀ 0).snd
      (fun z hz => ?_) (fun z hz => ?_) (by rw [h0])
    · rw [toC_eval]; exact (hgood z hz).endF _ _ (hγ.end0 z hz) (hγ.curve z hz 0)
    · rw [toC_eval]; exact (hgood z hz).endF _ _ (hγ'.end0 z hz) (hγ'.curve z hz 0)
  set K : ℂ → I × I → ℂ := fun z q =>
    (γ z q.2).1 + ((q.1 : ℝ) : ℂ) * ((γ' z q.2).1 - (γ z q.2).1) with hK
  have hKc : ContinuousOn (fun p : ℂ × (I × I) => bev 𝒟.B p.1 (K p.1 p.2)) (U ×ˢ univ) := by
    have c1 := hγ.continuousOn_comp (s := U ×ˢ (univ : Set (I × I))) (a := fun p => p.1)
      (b := fun p => p.2.2) continuousOn_fst (by fun_prop) fun p hp => hp.1
    have c2 := hγ'.continuousOn_comp (s := U ×ˢ (univ : Set (I × I))) (a := fun p => p.1)
      (b := fun p => p.2.2) continuousOn_fst (by fun_prop) fun p hp => hp.1
    refine (continuous_bev_prod 𝒟.B).comp_continuousOn (continuousOn_fst.prodMk ?_)
    exact c1.fst.add ((Continuous.continuousOn (by fun_prop)).mul (c2.fst.sub c1.fst))
  have htube := eventually_forall_ne_of_continuousOn (f := fun z q => bev 𝒟.B z (K z q)) ht₀ hKc (fun q => by
    simp only [hK, h0, sub_self, mul_zero, add_zero]
    exact hγ'.avoid t₀ ht₀ q.2)
  filter_upwards [hx0, hx1, hw0, htube, self_mem_nhdsWithin] with z e0 e1 ew ht hz
  have hg := hgood z hz
  refine per_eq_of_homotopy (hγ.continuous_path hz) (hγ'.continuous_path hz)
    (fun τ => onCurve_of_good hg (hγ.avoid z hz τ) (hγ.curve z hz τ))
    (fun τ => onCurve_of_good hg (hγ'.avoid z hz τ) (hγ'.curve z hz τ)) (Prod.ext e0 ew)
    {x | bev 𝒟.B z x ≠ 0} (good_G hg) (K z) ?_ ?_ ?_ ?_ ?_ ht
  · have c1 : Continuous fun q : I × I => (γ z q.2).1 :=
      (hγ.continuous_path hz).fst.comp continuous_snd
    have c2 : Continuous fun q : I × I => (γ' z q.2).1 :=
      (hγ'.continuous_path hz).fst.comp continuous_snd
    exact c1.add ((Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_fst)).mul
      (c2.sub c1))
  · intro τ; simp [hK]
  · intro τ; simp [hK]
  · intro s; simp [hK, e0]
  · intro s; simp [hK, e1]


/-! ## Periods along polygons as sums of integrals -/

theorem hasDerivAt_polyPath {N : ℕ} (v : ℕ → ℂ) {i : ℕ} (hi : i < N) {τ : ℝ}
    (hτ : τ ∈ Ioo ((i : ℝ) / N) ((i + 1) / N)) :
    HasDerivAt (polyPath N v) ((N : ℂ) * (v (i + 1) - v i)) τ := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast (lt_of_le_of_lt (Nat.zero_le _) hi)
  have hloc : polyPath N v =ᶠ[𝓝 τ] fun t => v i + ((N * t - i : ℝ) : ℂ) * (v (i + 1) - v i) := by
    filter_upwards [Ioo_mem_nhds hτ.1 hτ.2] with t ht
    apply polyPath_eq_on_segment N v hi
    · have := ht.1; rw [div_lt_iff₀ hNr] at this; linarith
    · have := ht.2; rw [lt_div_iff₀ hNr] at this; linarith
  have h0 : HasDerivAt (fun t : ℝ => ((N * t - i : ℝ) : ℂ)) ((N : ℝ) : ℂ) τ := by
    have := (((hasDerivAt_id τ).const_mul (N : ℝ)).sub_const (i : ℝ)).ofReal_comp
    simpa using this
  have h1 := (h0.mul_const (v (i + 1) - v i)).const_add (v i)
  have h2 := h1.congr_of_eventuallyEq hloc
  rwa [Complex.ofReal_natCast] at h2

/-- **Periods along piecewise affine paths.**  If the projection `xe` of a path on the curve has
derivative `c i` on the `i`-th piece `(i/N, (i+1)/N)`, then the period is
`Σ_i ∫_{i/N}^{(i+1)/N} R(xe, we) c_i dτ`. -/
theorem per_eq_sum_integral {p : ℂ[X][X]} {R : ℂ → ℂ → ℂ} (xe we : ℝ → ℂ) (γ : I → ℂ × ℂ)
    (hγe : ∀ t : I, γ t = (xe t, we t)) (hγ : Continuous γ) (hon : ∀ t, OnCurve p (γ t))
    (hR : ∀ t, AnalyticAt ℂ (fun q : ℂ × ℂ => R q.1 q.2) (γ t)) {N : ℕ} (hN : 0 < N)
    (c : ℕ → ℂ) (hd : ∀ i < N, ∀ τ ∈ Ioo ((i : ℝ) / N) ((i + 1) / N), HasDerivAt xe (c i) τ)
    (hc : ContinuousOn (fun τ => R (xe τ) (we τ)) (Icc 0 1)) :
    per p R γ = ∑ i ∈ Finset.range N,
      ∫ τ in ((i : ℝ) / N)..((i + 1) / N), R (xe τ) (we τ) * c i := by
  obtain ⟨Φ, hΦ⟩ := exists_isPrimAlong hγ hon hR
  rw [per_eq' hγ hΦ]
  set pr : ℝ → I := Set.projIcc 0 1 zero_le_one with hpr
  set g : ℝ → ℂ := fun τ => Φ (pr τ) (xe τ) with hgdef
  have hx : ∀ t : I, xe t = (γ t).1 := fun t => by rw [hγe]
  have hg : ∀ t : I, g t = Φ t (γ t).1 := fun t => by
    simp only [hgdef, hpr, Set.projIcc_val, hx]
  have hdiag := continuous_diag_of_isContinuation (continuous_fst.comp hγ) hΦ.1
  have hcg : ContinuousOn g (Icc 0 1) := by
    refine (hdiag.comp (continuous_projIcc (a := (0 : ℝ)) (b := 1)
      (h := zero_le_one))).continuousOn.congr fun τ hτ => ?_
    simp only [hgdef, Function.comp_apply, hpr, Set.projIcc_of_mem _ hτ]
    rw [hx ⟨τ, hτ⟩]
  have hder : ∀ τ ∈ Ioo (0 : ℝ) 1, ∀ d, HasDerivAt xe d τ →
      HasDerivAt g (R (xe τ) (we τ) * d) τ := by
    intro τ hτ d hd
    set s₀ : I := ⟨τ, Ioo_subset_Icc_self hτ⟩ with hs₀
    have hprs₀ : pr τ = s₀ := Set.projIcc_of_mem _ _
    have hloc : g =ᶠ[𝓝 τ] fun τ' => Φ s₀ (xe τ') := by
      have h1 : ∀ᶠ τ' in 𝓝 τ, τ' ∈ Icc (0 : ℝ) 1 := Icc_mem_nhds hτ.1 hτ.2
      have h2 : ∀ᶠ τ' in 𝓝 τ, Φ (pr τ') =ᶠ[𝓝 (γ (pr τ')).1] Φ (pr τ) :=
        (continuous_projIcc.tendsto τ).eventually (hΦ.1.locally_eq (pr τ))
      filter_upwards [h1, h2] with τ' hτ' h
      have hxe : xe τ' = (γ (pr τ')).1 := by
        rw [hpr, Set.projIcc_of_mem _ hτ', ← hx]
      simp only [hgdef]
      rw [hxe, ← hprs₀]
      exact h.self_of_nhds
    have hγs₀ : γ s₀ = (xe τ, we τ) := hγe s₀
    have hD := (hΦ.2 s₀).self_of_nhds
    rw [brAt_self (hon s₀), hγs₀] at hD
    exact (hD.comp τ hd).congr_of_eventuallyEq hloc
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hpiece : ∀ i ∈ Finset.range N,
      ∫ τ in ((i : ℝ) / N)..((i + 1) / N), R (xe τ) (we τ) * c i =
        g (((i + 1 : ℕ) : ℝ) / N) - g ((i : ℕ) / N) := by
    intro i hi
    have hi' : i < N := Finset.mem_range.1 hi
    have hiN : (i : ℝ) + 1 ≤ N := by exact_mod_cast hi'
    have hle : (i : ℝ) / N ≤ (i + 1) / N := by gcongr; linarith
    have hsub : Icc ((i : ℝ) / N) ((i + 1) / N) ⊆ Icc 0 1 := by
      refine Icc_subset_Icc (by positivity) ?_
      rw [div_le_one hNr]; exact hiN
    have hsub' : Ioo ((i : ℝ) / N) ((i + 1) / N) ⊆ Ioo 0 1 :=
      fun τ hτ => ⟨lt_of_le_of_lt (hsub ⟨le_rfl, hle⟩).1 hτ.1,
        lt_of_lt_of_le hτ.2 (hsub ⟨hle, le_rfl⟩).2⟩
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hle (hcg.mono hsub)
      (fun τ hτ => hder τ (hsub' hτ) _ (hd i hi' τ hτ))
      (((hc.mono hsub).mul continuousOn_const).intervalIntegrable_of_Icc hle)]
    push_cast; rfl
  rw [Finset.sum_congr rfl hpiece, Finset.sum_range_sub (fun i : ℕ => g ((i : ℝ) / N))]
  simp only [Nat.cast_zero, zero_div, div_self hNr.ne']
  have g1 : g 1 = Φ 1 (γ 1).1 := hg 1
  have g0 : g 0 = Φ 0 (γ 0).1 := hg 0
  rw [g1, g0]


/-! ## Analyticity of periods of families -/

theorem IsFam.continuousAt_param {U : Set ℂ} {γ : ℂ → I → ℂ × ℂ} (hγ : IsFam 𝒟 U γ)
    (hUo : IsOpen U) {z : ℂ} (hz : z ∈ U) (τ : I) : ContinuousAt (fun z => γ z τ) z :=
  (hγ.continuousWithinAt_param hz τ).continuousAt (hUo.mem_nhds hz)

/-- An end point of a family is a holomorphic function of the parameter. -/
theorem IsFam.analyticAt_end {U : Set ℂ} {γ : ℂ → I → ℂ × ℂ} (hγ : IsFam 𝒟 U γ)
    (hUo : IsOpen U) (hgood : ∀ z ∈ U, 𝒟.Good z) {τ : I}
    (hτ : ∀ z ∈ U, bev 𝒟.E z (γ z τ).1 = 0) {z₁ : ℂ} (hz₁ : z₁ ∈ U) :
    AnalyticAt ℂ (fun z => (γ z τ).1) z₁ := by
  refine analyticAt_of_continuous_root (F := fun q : ℂ × ℂ => bev 𝒟.E q.1 q.2)
    (analyticAt_bev_prod _ _) (hγ.continuousAt_param hUo hz₁ τ).fst ?_ ?_
  · filter_upwards [hUo.mem_nhds hz₁] with z hz using hτ z hz
  · show deriv (fun w => bev 𝒟.E z₁ w) ((γ z₁ τ).1) ≠ 0
    have e : (fun w => bev 𝒟.E z₁ w) = fun w => (Monodromy.spec (toC 𝒟.E) z₁).eval w :=
      funext fun w => (toC_eval _ _ _).symm
    rw [e, Polynomial.deriv]
    exact (hgood z₁ hz₁).regE.2.eval₂_derivative_ne_zero (RingHom.id ℂ)
      (show (Monodromy.spec (toC 𝒟.E) z₁).eval _ = 0 by rw [toC_eval]; exact hτ z₁ hz₁)

theorem analyticAt_perC_of_isOpen {t₀ : ℂ} {U : Set ℂ} (hUo : IsOpen U) (ht₀ : t₀ ∈ U)
    (hgood : ∀ z ∈ U, 𝒟.Good z) {γ : ℂ → I → ℂ × ℂ} (hγ : IsFam 𝒟 U γ) :
    AnalyticAt ℂ (fun z => perC 𝒟 z (γ z)) t₀ := by
  classical
  -- the end points are holomorphic
  set x₀ : ℂ → ℂ := fun z => (γ z 0).1 with hx₀
  set x₁ : ℂ → ℂ := fun z => (γ z 1).1 with hx₁
  have hx₀a : ∀ z ∈ U, AnalyticAt ℂ x₀ z := fun z hz =>
    hγ.analyticAt_end hUo hgood hγ.end0 hz
  have hx₁a : ∀ z ∈ U, AnalyticAt ℂ x₁ z := fun z hz =>
    hγ.analyticAt_end hUo hgood hγ.end1 hz
  -- a polygon at `t₀`
  set c₀ : I → ℂ := fun τ => (γ t₀ τ).1 with hc₀
  have hc₀c : Continuous c₀ := (hγ.continuous_path ht₀).fst
  have hOo : IsOpen {x | bev 𝒟.B t₀ x ≠ 0} :=
    isOpen_ne_fun ((continuous_bev_prod 𝒟.B).comp (continuous_const.prodMk continuous_id))
      continuous_const
  obtain ⟨N, v, hN, hv0, hvN, -, H₀, hH₀c, hH₀0, hH₀1, hH₀s0, hH₀s1, hH₀O⟩ :=
    exists_poly_homotopy hOo hc₀c (fun τ => hγ.avoid t₀ ht₀ τ)
  -- the polygon with moving end points
  set vz : ℂ → ℕ → ℂ := fun z i => if i = 0 then x₀ z else if i = N then x₁ z else v i with hvz
  have hvzt : vz t₀ = v := by
    funext i
    simp only [hvz]
    split_ifs with h1 h2
    · subst h1; exact hv0.symm
    · subst h2; exact hvN.symm
    · rfl
  have hvz0 : ∀ z, vz z 0 = x₀ z := fun z => by simp [hvz]
  have hvzN : ∀ z, vz z N = x₁ z := fun z => by simp [hvz, hN.ne']
  have hvza : ∀ i, ∀ z ∈ U, AnalyticAt ℂ (fun z => vz z i) z := by
    intro i z hz
    simp only [hvz]
    split_ifs
    · exact hx₀a z hz
    · exact hx₁a z hz
    · exact analyticAt_const
  have hvzc : ∀ i, ContinuousOn (fun z => vz z i) U := fun i z hz =>
    (hvza i z hz).continuousAt.continuousWithinAt
  set ζ : ℂ → ℝ → ℂ := fun z τ => polyPath N (vz z) τ with hζ
  have hζt : ∀ τ, ζ t₀ τ = polyPath N v τ := fun τ => by simp only [hζ, hvzt]
  have hζ0 : ∀ z, ζ z 0 = x₀ z := fun z => by simp only [hζ, polyPath_zero, hvz0]
  have hζ1 : ∀ z, ζ z 1 = x₁ z := fun z => by simp only [hζ, polyPath_one N _ hN, hvzN]
  have hζa : ∀ τ, ∀ z ∈ U, AnalyticAt ℂ (fun z => ζ z τ) z := by
    intro τ z hz
    simp only [hζ, polyPath]
    exact (hvza 0 z hz).add (Finset.analyticAt_fun_sum _ fun i _ =>
      ((hvza (i + 1) z hz).sub (hvza i z hz)).mul analyticAt_const)
  have hζc : ContinuousOn (fun p : ℂ × ℝ => ζ p.1 p.2) (U ×ˢ univ) := by
    have h' : ∀ i, ContinuousOn (fun p : ℂ × ℝ => vz p.1 i) (U ×ˢ univ) := fun i =>
      (hvzc i).comp continuousOn_fst fun p hp => hp.1
    simp only [hζ, polyPath]
    refine (h' 0).add (continuousOn_finsetSum _ fun i _ => ((h' (i + 1)).sub (h' i)).mul ?_)
    exact (Complex.continuous_ofReal.comp (continuous_clampI.comp
      ((continuous_const.mul continuous_snd).sub continuous_const))).continuousOn
  -- the homotopies, from the path at `z` to the polygon at `z`
  set K : ℂ → I × I → ℂ := fun z q => H₀ q + (1 - ((q.1 : ℝ) : ℂ)) * ((γ z q.2).1 - c₀ q.2) +
      ((q.1 : ℝ) : ℂ) * (ζ z q.2 - ζ t₀ q.2) with hK
  have hKc : ContinuousOn (fun p : ℂ × (I × I) => bev 𝒟.B p.1 (K p.1 p.2)) (U ×ˢ univ) := by
    have c1 := hγ.continuousOn_comp (s := U ×ˢ (univ : Set (I × I))) (a := fun p => p.1)
      (b := fun p => p.2.2) continuousOn_fst (by fun_prop) fun p hp => hp.1
    have c2 : ContinuousOn (fun p : ℂ × (I × I) => ζ p.1 p.2.2) (U ×ˢ univ) :=
      hζc.comp (f := fun p : ℂ × (I × I) => (p.1, ((p.2.2 : I) : ℝ)))
        (continuousOn_fst.prodMk
          (by fun_prop : Continuous fun p : ℂ × (I × I) => ((p.2.2 : I) : ℝ)).continuousOn)
        fun p hp => ⟨hp.1, mem_univ _⟩
    have c3 : Continuous fun p : ℂ × (I × I) => ((p.2.1 : ℝ) : ℂ) := by fun_prop
    have c4 : Continuous fun p : ℂ × (I × I) => H₀ p.2 := hH₀c.comp continuous_snd
    have c5 : Continuous fun p : ℂ × (I × I) => c₀ p.2.2 := hc₀c.comp (by fun_prop)
    have c6 : Continuous fun p : ℂ × (I × I) => ζ t₀ p.2.2 :=
      (continuous_polyPath N (vz t₀)).comp (by fun_prop)
    refine (continuous_bev_prod 𝒟.B).comp_continuousOn (continuousOn_fst.prodMk ?_)
    exact (c4.continuousOn.add ((continuous_const.sub c3).continuousOn.mul
      (c1.fst.sub c5.continuousOn))).add (c3.continuousOn.mul (c2.sub c6.continuousOn))
  have hKt : ∀ q, K t₀ q = H₀ q := fun q => by simp [hK, hc₀]
  have htube := eventually_forall_ne_of_continuousOn (f := fun z q => bev 𝒟.B z (K z q)) ht₀
    hKc (fun q => by simp only [hKt]; exact hH₀O q)
  rw [nhdsWithin_eq_nhds.2 (hUo.mem_nhds ht₀)] at htube
  obtain ⟨ρ, hρ, hρU⟩ := Metric.eventually_nhds_iff_ball.1 (htube.and (hUo.mem_nhds ht₀))
  set r := ρ / 2 with hr
  have hr0 : 0 < r := by positivity
  set T := Metric.closedBall t₀ r with hT
  have hrρ : T ⊆ Metric.ball t₀ ρ := Metric.closedBall_subset_ball (by linarith)
  have hBU : ∀ z ∈ T, z ∈ U := fun z hz => (hρU z (hrρ hz)).2
  have hBt : ∀ z ∈ T, ∀ q, bev 𝒟.B z (K z q) ≠ 0 := fun z hz => (hρU z (hrρ hz)).1
  have hK1 : ∀ z (τ : I), K z (1, τ) = ζ z τ := fun z τ => by
    simp only [hK, Icc.coe_one, Complex.ofReal_one, sub_self, zero_mul, add_zero, one_mul,
      hH₀1, hζt]
    ring
  have hζB : ∀ z ∈ T, ∀ τ : I, bev 𝒟.B z (ζ z τ) ≠ 0 := fun z hz τ => by
    rw [← hK1]; exact hBt z hz _
  have hζreg : ∀ z ∈ T, ∀ τ : I, ζ z τ ∈ Regular (spec3C 𝒟.P z) := fun z hz τ =>
    (hgood z (hBU z hz)).curve _ (hζB z hz τ)
  -- lifting the polygons
  have hxT : Continuous (fun q : T × I => ζ q.1 q.2) :=
    hζc.comp_continuous (f := fun q : T × I => ((q.1 : ℂ), ((q.2 : I) : ℝ))) (by fun_prop)
      fun q => ⟨hBU _ q.1.2, mem_univ _⟩
  have hwT : Continuous (fun p : T => (γ p 0).2) := by
    have h := hγ.continuousOn_comp (s := (univ : Set T)) (a := fun p => (p : ℂ))
      (b := fun _ => (0 : I)) continuous_subtype_val.continuousOn continuous_const
      fun p _ => hBU _ p.2
    exact continuousOn_univ.1 (continuous_snd.comp_continuousOn h)
  have hwrT : ∀ p : T, Two.evC 𝒟.P (((p : ℂ), ζ p ((0 : I) : ℝ)), (γ p 0).2) = 0 := fun p => by
    rw [Icc.coe_zero, hζ0]
    exact hγ.curve p (hBU p p.2) 0
  obtain ⟨θ, hθc, hθr, hθ0⟩ := exists_continuous_lift_param 𝒟.P (T := T) (fun p => (p : ℂ))
    continuous_subtype_val (fun p τ => ζ p τ) hxT (fun p τ => hζreg p p.2 τ)
    (fun p => (γ p 0).2) hwT hwrT
  set W : ℂ → I → ℂ := fun z τ => if h : z ∈ T then θ ⟨z, h⟩ τ else 0 with hW
  have hWe : ∀ z (h : z ∈ T) τ, W z τ = θ ⟨z, h⟩ τ := fun z h τ => by simp [hW, h]
  have hWc : ContinuousOn (fun q : ℂ × ℝ => W q.1 (projIcc 0 1 zero_le_one q.2)) (T ×ˢ univ) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have : Continuous (fun x : ↥(T ×ˢ (univ : Set ℝ)) =>
        θ ⟨x.1.1, x.2.1⟩ (projIcc 0 1 zero_le_one x.1.2)) :=
      hθc.comp (((continuous_fst.comp continuous_subtype_val).subtype_mk _).prodMk
        ((continuous_projIcc (h := zero_le_one)).comp (continuous_snd.comp continuous_subtype_val)))
    refine this.congr fun x => ?_
    exact (hWe _ x.2.1 _).symm
  -- the integrand
  set Fz : ℂ → ℝ → ℂ := fun z τ =>
    RfunC 𝒟.N 𝒟.D z (ζ z τ) (W z (projIcc 0 1 zero_le_one τ)) with hFz
  have hDne : ∀ z ∈ T, ∀ τ : I, Two.evC 𝒟.D ((z, ζ z τ), W z τ) ≠ 0 := fun z hz τ =>
    (hgood z (hBU z hz)).pole _ _ (hζB z hz τ) (by rw [hWe z hz]; exact hθr ⟨z, hz⟩ τ)
  have hFc : ContinuousOn (fun q : ℂ × ℝ => Fz q.1 q.2) (T ×ˢ Icc 0 1) := by
    have hin : ContinuousOn (fun q : ℂ × ℝ =>
        ((q.1, ζ q.1 q.2), W q.1 (projIcc 0 1 zero_le_one q.2))) (T ×ˢ Icc 0 1) :=
      (continuousOn_fst.prodMk (hζc.mono (prod_mono (fun z hz => hBU z hz) (subset_univ _)))).prodMk
        (hWc.mono (prod_mono subset_rfl (subset_univ _)))
    have hev : ∀ Q, ContinuousOn (fun q : ℂ × ℝ =>
        Two.evC Q ((q.1, ζ q.1 q.2), W q.1 (projIcc 0 1 zero_le_one q.2))) (T ×ˢ Icc 0 1) :=
      fun Q => (continuous_iff_continuousAt.2 fun v => (analyticAt_evC Q v).continuousAt).comp_continuousOn hin
    refine (hev 𝒟.N).div (hev 𝒟.D) fun q hq => ?_
    have hς : ((projIcc 0 1 zero_le_one q.2 : I) : ℝ) = q.2 := by rw [projIcc_of_mem _ hq.2]
    have := hDne q.1 hq.1 (projIcc 0 1 zero_le_one q.2)
    rwa [hς] at this
  have hFa : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ z₁ ∈ Metric.ball t₀ r,
      AnalyticAt ℂ (fun z => Fz z τ) z₁ := by
    intro τ hτ z₁ hz₁
    set ς : I := projIcc 0 1 zero_le_one τ with hςdef
    have hς : (ς : ℝ) = τ := by rw [hςdef, projIcc_of_mem _ hτ]
    have hz₁T : z₁ ∈ T := Metric.ball_subset_closedBall hz₁
    have hz₁U := hBU z₁ hz₁T
    have hTn : T ∈ 𝓝 z₁ :=
      mem_of_superset (Metric.isOpen_ball.mem_nhds hz₁) Metric.ball_subset_closedBall
    have hζa' : AnalyticAt ℂ (fun z => ζ z τ) z₁ := hζa τ z₁ hz₁U
    have hWa : AnalyticAt ℂ (fun z => W z ς) z₁ := by
      refine analyticAt_of_continuous_root
        (F := fun q : ℂ × ℂ => Two.evC 𝒟.P ((q.1, ζ q.1 τ), q.2)) ?_ ?_ ?_ ?_
      · have h2 : AnalyticAt ℂ (fun q : ℂ × ℂ => ζ q.1 τ) (z₁, W z₁ ς) :=
          AnalyticAt.comp (g := fun z => ζ z τ) (f := Prod.fst) hζa' analyticAt_fst
        exact (analyticAt_evC 𝒟.P _).comp ((analyticAt_fst.prod h2).prod analyticAt_snd)
      · have : ContinuousOn (fun z => W z ς) T := by
          have := hWc.comp (f := fun z => (z, τ)) (continuousOn_id.prodMk continuousOn_const)
            (fun z hz => ⟨hz, mem_univ _⟩)
          simpa [Function.comp_def, ← hςdef] using this
        exact this.continuousAt hTn
      · filter_upwards [hTn] with z hz
        show Two.evC 𝒟.P ((z, ζ z τ), W z ς) = 0
        rw [hWe z hz]
        have := hθr ⟨z, hz⟩ ς
        rwa [hς] at this
      · show deriv (fun w => (Monodromy.spec (spec3C 𝒟.P z₁) (ζ z₁ τ)).eval w) (W z₁ ς) ≠ 0
        rw [Polynomial.deriv]
        have hreg := hζreg z₁ hz₁T ς
        rw [hς] at hreg
        refine hreg.2.eval₂_derivative_ne_zero (RingHom.id ℂ) ?_
        have := hθr ⟨z₁, hz₁T⟩ ς
        rw [hς, ← hWe z₁ hz₁T] at this
        exact this
    have hD := hDne z₁ hz₁T ς
    rw [hς] at hD
    have : (fun z => Fz z τ) = fun z => RfunC 𝒟.N 𝒟.D z (ζ z τ) (W z ς) := rfl
    rw [this]
    exact analyticAt_rfunC_comp analyticAt_id hζa' hWa hD
  -- the period as a sum of integrals
  set cf : ℕ → ℂ → ℂ := fun i z => (N : ℂ) * (vz z (i + 1) - vz z i) with hcf
  have hA : ∀ z ∈ Metric.ball t₀ r, perC 𝒟 z (γ z) = ∑ i ∈ Finset.range N,
      (∫ τ in ((i : ℝ) / N)..((i + 1) / N), Fz z τ) * cf i z := by
    intro z hz
    have hzT : z ∈ T := Metric.ball_subset_closedBall hz
    have hzU := hBU z hzT
    have hg := hgood z hzU
    set γ₁ : I → ℂ × ℂ := fun τ => (ζ z τ, θ ⟨z, hzT⟩ τ) with hγ₁
    have hγ₁c : Continuous γ₁ := ((continuous_polyPath N (vz z)).comp
      continuous_subtype_val).prodMk (hθc.comp (continuous_const.prodMk continuous_id))
    have hon₁ : ∀ τ, OnCurve (spec3C 𝒟.P z) (γ₁ τ) := fun τ =>
      ⟨hζreg z hzT τ, hθr ⟨z, hzT⟩ τ⟩
    have hR₁ : ∀ τ, AnalyticAt ℂ (fun q : ℂ × ℂ => RfunC 𝒟.N 𝒟.D z q.1 q.2) (γ₁ τ) := fun τ =>
      (good_G hg _ (hζB z hzT τ)).2 _ (hθr ⟨z, hzT⟩ τ)
    have hKzc : Continuous (K z) := by
      have c1 : Continuous fun q : I × I => (γ z q.2).1 :=
        (hγ.continuous_path hzU).fst.comp continuous_snd
      have c3 : Continuous fun q : I × I => ((q.1 : ℝ) : ℂ) := by fun_prop
      have c5 : Continuous fun q : I × I => c₀ q.2 := hc₀c.comp continuous_snd
      have c2 : Continuous fun q : I × I => ζ z q.2 :=
        (continuous_polyPath N (vz z)).comp (by fun_prop)
      have c6 : Continuous fun q : I × I => ζ t₀ q.2 :=
        (continuous_polyPath N (vz t₀)).comp (by fun_prop)
      exact (hH₀c.add ((continuous_const.sub c3).mul (c1.sub c5))).add (c3.mul (c2.sub c6))
    have e1 : perC 𝒟 z (γ z) = per (spec3C 𝒟.P z) (RfunC 𝒟.N 𝒟.D z) γ₁ := by
      refine per_eq_of_homotopy (hγ.continuous_path hzU) hγ₁c
        (fun τ => onCurve_of_good hg (hγ.avoid z hzU τ) (hγ.curve z hzU τ)) hon₁ ?_
        {x | bev 𝒟.B z x ≠ 0} (good_G hg) (K z) hKzc ?_ ?_ ?_ ?_ (hBt z hzT)
      · refine Prod.ext ?_ ?_
        · simp only [hγ₁, Icc.coe_zero, hζ0, hx₀]
        · simp only [hγ₁, hθ0]
      · intro τ; simp [hK, hH₀0, hc₀]
      · intro τ; exact hK1 z τ
      · intro s
        simp only [hK, hH₀s0, Icc.coe_zero, hζ0, hc₀, hx₀]
        ring
      · intro s
        simp only [hK, hH₀s1, Icc.coe_one, hζ1, hc₀, hx₁]
        ring
    rw [e1, per_eq_sum_integral (ζ z) (fun τ => θ ⟨z, hzT⟩ (projIcc 0 1 zero_le_one τ)) γ₁ ?_
      hγ₁c hon₁ hR₁ hN (fun i => cf i z) ?_ ?_]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [← intervalIntegral.integral_mul_const]
      simp only [hFz, hWe z hzT]
    · intro t; simp only [hγ₁, projIcc_val]
    · intro i hi τ hτ; exact hasDerivAt_polyPath (vz z) hi hτ
    · have := hFc.comp (f := fun τ => (z, τ)) (continuousOn_const.prodMk continuousOn_id)
        (fun τ hτ => ⟨hzT, hτ⟩)
      refine this.congr fun τ _ => ?_
      simp only [Function.comp, hFz, hWe z hzT]
  -- analyticity
  have hcfa : ∀ i, AnalyticAt ℂ (cf i) t₀ := fun i =>
    analyticAt_const.mul ((hvza (i + 1) t₀ ht₀).sub (hvza i t₀ ht₀))
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hAn : AnalyticAt ℂ (fun z => ∑ i ∈ Finset.range N,
      (∫ τ in ((i : ℝ) / N)..((i + 1) / N), Fz z τ) * cf i z) t₀ := by
    refine Finset.analyticAt_fun_sum _ fun i hi => ?_
    have hiN : (i : ℝ) + 1 ≤ N := by exact_mod_cast Finset.mem_range.1 hi
    have hle : (i : ℝ) / N ≤ (i + 1) / N := by gcongr; linarith
    have hsub : Icc ((i : ℝ) / N) ((i + 1) / N) ⊆ Icc 0 1 :=
      Icc_subset_Icc (by positivity) (by rw [div_le_one hNr]; exact hiN)
    refine AnalyticAt.mul ?_ (hcfa i)
    exact analyticAt_intervalIntegral_param hr0 hle (hFc.mono (prod_mono subset_rfl hsub))
      fun τ hτ z hz => (hFa τ (hsub hτ) z hz).differentiableAt.differentiableWithinAt
  exact hAn.congr (Filter.eventually_of_mem (Metric.ball_mem_nhds t₀ hr0) fun z hz => (hA z hz).symm)

/-- The period of a family of paths is holomorphic in the parameter. -/
theorem analyticAt_perC {𝒟 : PerDatum} {t₀ : ℂ} {U : Set ℂ} (hU : U ∈ 𝓝 t₀)
    (hgood : ∀ z ∈ U, 𝒟.Good z) {γ : ℂ → I → ℂ × ℂ} (hγ : IsFam 𝒟 U γ) :
    AnalyticAt ℂ (fun z => perC 𝒟 z (γ z)) t₀ := by
  obtain ⟨V, hVU, hVo, ht₀V⟩ := mem_nhds_iff.1 hU
  exact analyticAt_perC_of_isOpen hVo ht₀V (fun z hz => hgood z (hVU hz)) (hγ.mono hVU)

end SemialgMoments.ArithVar.Leray
