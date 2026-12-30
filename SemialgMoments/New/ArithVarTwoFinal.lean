module

public import SemialgMoments.New.ArithVarTwoTransport

/-!
# The transport lemma for curves, and `VarInclusion 2` from `Leray2`

**`inI_per`** (no hypotheses beyond the data): for an algebraic family of plane curves over `ℚ̄`
(`FamOK`) and a continuous family of paths on the curves with end points on algebraic functions
(`ChainOK`), the period `r ↦ ∫_{c r} R_r dx` lies in `ℐ_1`.

Proof: `exists_trivialisation` (a semialgebraic shear isotopy `h_r` fixing the configuration of
branch points and end points), a polygonal representative `π` with algebraic vertices at the base
point `rs` (`exists_poly_homotopy`), the transport `per_eq_transport`, a semialgebraic lift `θ`
of `h_r ∘ π` to the curves (`exists_sa_lift`), and `per_eq_integral`; the integrand
`R(h_r π(τ), θ(r, τ)) · ∂_τ (h_r π)(τ)` is semialgebraic in `(r, τ)`.

**`varInclusion_two_of_leray2 : Leray2 → VarInclusion 2`.**
-/

@[expose] public section
noncomputable section

open Filter Topology Set Polynomial MeasureTheory unitInterval Problem26
open OAI.NumberTheory.Transcendence

namespace SemialgMoments.ArithVar.Two

open SemialgMoments.OneVar SemialgMoments.Monodromy SemialgMoments.ArithVar.Incl

theorem continuous_bev (B : KZ.Qbar[X][X]) (r : ℝ) : Continuous (fun x : ℂ => bev B (r : ℂ) x) := by
  have : (fun x : ℂ => bev B (r : ℂ) x) = fun x => (specR B r).eval x :=
    funext fun x => (eval_specR (Q := B) r x).symm
  rw [this]; exact (specR B r).continuous

/-- **Transport lemma for curves.** -/
theorem inI_per {P N D : KZ.Qbar[X][X][X]} {B E₀ E₁ : KZ.Qbar[X][X]} {r₂ : ℝ} (hr₂ : 0 < r₂)
    (hfam : FamOK P D B r₂) {c : ℝ → I → ℂ × ℂ} (hc : ChainOK P B E₀ E₁ r₂ c) :
    InI 1 (fun r => per (spec3 P r) (Rfun N D r) (c r)) := by
  obtain ⟨ε, rs, h, hinv, lam, Nd, k₀, k₁, hε, hεr₂, hrs, hrsε, hrsSA, hhSA, hhc, hinvc, hhinv,
    hid, hlip, haff, hk₀, hk₁, hend, hB⟩ := exists_trivialisation hr₂ hfam hc
  have hc' := hc
  obtain ⟨hcc, hon, -, -, -⟩ := hc'
  have hrsI : rs ∈ Ioo 0 ε := ⟨hrs, hrsε⟩
  have hIoc : ∀ r' ∈ Ioo 0 ε, r' ∈ Ioc 0 r₂ := fun r' h' => ⟨h'.1, (h'.2.trans_le hεr₂).le⟩
  -- the polygon at the base point
  set U : Set ℂ := {x | bev B (rs : ℂ) x ≠ 0} with hUdef
  have hU : IsOpen U := isOpen_ne_fun (continuous_bev B rs) continuous_const
  have hγ₀ : Continuous (fun t : I => (c rs t).1) :=
    (hcc.comp_continuous (f := fun t : I => (rs, t)) (by fun_prop)
      fun _ => ⟨hIoc rs hrsI, mem_univ _⟩).fst
  obtain ⟨Np, v, hNp, hv0, hvN, hvg, H₀, hH₀, hH0, hH1, hHs0, hHs1, hHU⟩ :=
    exists_poly_homotopy hU hγ₀ (fun t => (hon rs (hIoc rs hrsI) t).2)
  obtain ⟨e0, e1, -, -⟩ := hend rs hrsI
  have hpU : ∀ τ ∈ Icc (0 : ℝ) 1, bev B (rs : ℂ) (polyPath Np v τ) ≠ 0 := fun τ hτ => by
    have := hHU (1, ⟨τ, hτ⟩); rwa [hH1] at this
  -- the standard representative
  set xt : ℝ → ℝ → ℂ := fun r τ => h r (polyPath Np v τ) with hxtdef
  have hvSA : ∀ i ≤ Np, Geo.SA ∅ (fun _ : ℝ × ℝ => v i) := by
    intro i hi
    have hrs2 : Geo.SA ∅ (fun _ : ℝ × ℝ => rs) := hrsSA.comp Geo.SA.self.fst
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · rw [hv0, e0]; exact hk₀.comp hrs2
    rcases eq_or_lt_of_le hi with rfl | hiN
    · rw [hvN, e1]; exact hk₁.comp hrs2
    obtain ⟨a, b, e⟩ := hvg i hi0 hiN
    rw [e]; exact sa_qbar (gauss_mem_qbar a b)
  have hxtSA : Geo.SA ∅ (fun q : ℝ × ℝ => xt q.1 q.2) := by
    have h1 : Geo.SA ∅ (fun q : ℝ × ℝ => polyPath Np v q.2) :=
      sa_polyPath Np v hvSA Geo.SA.self.snd
    have h2 : Geo.SA ∅ (fun q : ℝ × ℝ => (q.1, polyPath Np v q.2)) := by sadef
    exact hhSA.comp h2
  have hpoly : Continuous (polyPath Np v) := continuous_polyPath Np v
  have hxtc : ContinuousOn (fun q : ℝ × ℝ => xt q.1 q.2) (Ioo 0 ε ×ˢ Icc 0 1) :=
    hhc.comp (f := fun q : ℝ × ℝ => (q.1, polyPath Np v q.2))
      (continuous_fst.prodMk (hpoly.comp continuous_snd)).continuousOn
      fun q hq => ⟨hq.1, mem_univ _⟩
  have hxtB : ∀ r ∈ Ioo 0 ε, ∀ τ ∈ Icc (0 : ℝ) 1, bev B (r : ℂ) (xt r τ) ≠ 0 :=
    fun r hr τ hτ => by rw [hxtdef, Ne, hB r hr]; exact hpU τ hτ
  have hreg : ∀ r ∈ Ioo 0 ε, ∀ τ ∈ Icc (0 : ℝ) 1, xt r τ ∈ Regular (spec3 P r) :=
    fun r hr τ hτ => ((hfam r (hIoc r hr)).2 _ (hxtB r hr τ hτ)).1
  have hxt0 : ∀ r ∈ Ioo 0 ε, xt r 0 = (c r 0).1 := fun r hr => by
    obtain ⟨f0, -, f2, -⟩ := hend r hr
    simp only [hxtdef, polyPath_zero, hv0, e0, f2, f0]
  have hw₀ : ContinuousOn (fun r => (c r 0).2) (Ioo 0 ε) :=
    (hcc.comp (f := fun r : ℝ => (r, (0 : I))) (continuous_id.prodMk continuous_const).continuousOn
      fun r hr => ⟨hIoc r hr, mem_univ _⟩).snd
  have hw₀r : ∀ r ∈ Ioo 0 ε, ev3 P r (xt r 0) ((c r 0).2) = 0 := fun r hr => by
    rw [hxt0 r hr]; exact (hon r (hIoc r hr) 0).1
  obtain ⟨ε', hε', hε'ε, θ, hθSA, hθc, hθr, hθ0⟩ :=
    exists_sa_lift P hε xt hxtSA hxtc hreg _ hw₀ hw₀r
  -- the integrand
  have hkSA : Geo.SA ∅ (fun q : ℝ × ℝ =>
      Rfun N D q.1 (xt q.1 q.2) (θ q.1 q.2) * deriv (xt q.1) q.2) :=
    Geo.SA.mul (sa_rfun N D Geo.SA.self.fst hxtSA hθSA) (sa_deriv₂ hxtSA)
  refine inI_one_of_interval
    (k := fun r τ => Rfun N D r (xt r τ) (θ r τ) * deriv (xt r) τ) hkSA ?_
  filter_upwards [Ioo_mem_nhdsGT hε'] with r hr'
  have hr : r ∈ Ioo 0 ε := ⟨hr'.1, hr'.2.trans_le hε'ε⟩
  have hrr := hIoc r hr
  have hhr : Continuous (h r) :=
    hhc.comp_continuous (f := fun w : ℂ => (r, w)) (by fun_prop) fun _ => ⟨hr, mem_univ _⟩
  have hθrc : ContinuousOn (θ r) (Icc 0 1) :=
    hθc.comp (f := fun τ : ℝ => (r, τ)) (continuous_const.prodMk continuous_id).continuousOn fun τ hτ => ⟨hr', hτ⟩
  have hθI : Continuous (fun t : I => θ r t) :=
    hθrc.comp_continuous continuous_subtype_val fun t => t.2
  -- step 1: transport
  have h1 := per_eq_transport (N := N) hfam hc hεr₂ hrsI hr hhc hinvc hhinv hid hend hB H₀ hH₀
    hH0 hH1 hHs0 hHs1 (fun q => hHU q) hθI (fun t => hθr r hr' t t.2) (by
      have := hθ0 r hr'; simpa using this)
  -- step 2: the integral
  have hxtr : Continuous (xt r) := hhr.comp hpoly
  have hRc : ContinuousOn (fun τ => Rfun N D r (xt r τ) (θ r τ)) (Icc 0 1) := by
    have hev : ∀ Q : KZ.Qbar[X][X][X], ContinuousOn (fun τ => ev3 Q r (xt r τ) (θ r τ))
        (Icc 0 1) := fun Q =>
      (continuous_ev3 Q).comp_continuousOn (f := fun τ => ((r, xt r τ), θ r τ))
        ((continuousOn_const.prodMk hxtr.continuousOn).prodMk hθrc)
    refine (hev N).div (hev D) fun τ hτ => ?_
    exact ((hfam r hrr).2 _ (hxtB r hr τ hτ)).2 _ (hθr r hr' τ hτ)
  obtain ⟨L₁, hL₁⟩ := hlip r hr
  obtain ⟨L₂, hL₂⟩ := lipschitz_polyPath Np v
  have hdi : IntervalIntegrable (deriv (xt r)) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    refine Measure.integrableOn_of_bounded (M := L₁ * L₂) measure_Ioc_lt_top.ne
      (measurable_deriv _).aestronglyMeasurable (ae_of_all _ fun τ => ?_)
    have := norm_deriv_le_of_lipschitz (x₀ := τ) (hL₁.comp hL₂)
    have e : (h r ∘ polyPath Np v) = xt r := rfl
    rw [e] at this
    simpa using this
  have hi : IntervalIntegrable (fun τ => Rfun N D r (xt r τ) (θ r τ) * deriv (xt r) τ)
      volume 0 1 :=
    hdi.continuousOn_mul (by rwa [uIcc_of_le zero_le_one])
  refine ⟨hi, ?_⟩
  rw [h1]
  refine per_eq_integral (xt r) (θ r) _ (fun t => rfl) ((hxtr.comp continuous_subtype_val).prodMk hθI)
    (fun t => onCurve_of_fam hfam hrr (hxtB r hr t t.2) (hθr r hr' t t.2))
    (fun t => analyticAt_rfun N D r (q := (xt r t, θ r t))
      (((hfam r hrr).2 _ (hxtB r hr t t.2)).2 _ (hθr r hr' t t.2)))
    (plExc Np v lam Nd) (fun τ hτ hF => ?_) hi
  exact (differentiableAt_comp_polyPath (haff r hr) hNp v hτ hF).hasDerivAt

/-- **Unconditional:** a function that is, on `(0, r₂]`, `2πi` times an integral combination of
periods of the shape produced by `Leray2`, lies in `2πi · ℐ_1`. -/
theorem inTwoPiI_two_of_periods {Δ : ℝ → ℂ} {P N D : KZ.Qbar[X][X][X]} {B : KZ.Qbar[X][X]}
    {m : ℕ} (n : Fin m → ℤ) {c : Fin m → ℝ → I → ℂ × ℂ} {E₀ E₁ : Fin m → KZ.Qbar[X][X]}
    {r₂ : ℝ} (hr₂ : 0 < r₂) (hfam : FamOK P D B r₂) (hc : ∀ j, ChainOK P B (E₀ j) (E₁ j) r₂ (c j))
    (hΔ : ∀ r ∈ Ioc (0 : ℝ) r₂, Δ r = 2 * Real.pi * Complex.I * perSum P N D n c r) :
    InTwoPiI 2 Δ := by
  refine ⟨fun r => perSum P N D n c r, ?_, ?_⟩
  · exact InI.sum Finset.univ fun j _ => (inI_per hr₂ hfam (hc j)).zsmul (n j)
  · filter_upwards [Ioc_mem_nhdsGT hr₂] with r hr using hΔ r hr

/-- **`VarInclusion 2`, conditional on the hypothesis `Leray2`** (paper Section 8 for `p ≤ 2`). -/
theorem varInclusion_two_of_leray2 (hL : Leray2) : VarInclusion 2 := by
  intro Δ hΔ
  obtain ⟨P, N, D, B, m, n, c, E₀, E₁, r₂, hr₂, hfam, hc, hΔe⟩ := hL Δ hΔ
  exact inTwoPiI_two_of_periods n hr₂ hfam hc hΔe

end SemialgMoments.ArithVar.Two
