module

public import SemialgMoments.New.RaysOne
public import SemialgMoments.New.Gap

/-!
# Corollary `rays`(2) on every algebraic ray, and Proposition `gap`, in dimension one

* `rel_of_varOf_one`: for a presentation with all terms of dimension `≤ 1`, a difference of two
  branches of the moment series is `2πi` times a germ satisfying a nonzero polynomial relation over
  `ℚ̄` (extracted from the proof of `varInclusion_one`).
* `inI_zero_of_ray`: a function analytic on a connected open set, satisfying such a relation near
  one point, is in `ℐ_0` along every ray `t = a + b r` (`a, b ∈ ℚ̄`, `b ≠ 0`) in that set.
  Together: **Corollary `rays`(2) in dimension one, on every algebraic ray along which the difference
  continues** (`rays_one`).
* `gap_one`: **Proposition `gap` for `n ≤ 1`**: `2πi A (log(1+t))^q ∉ 𝒱_1` for `q ≥ 1`, `A ≠ 0`,
  unconditionally.  The difference continues to the half-plane `Re t > -1`, so on the ray
  `t = -1 + r` the germ `A (log r)^q` would be in `ℐ_0`, which Proposition `moving` forbids.
-/

@[expose] public section
noncomputable section

open Complex Filter Topology Set Metric Polynomial MeasureTheory Problem26 unitInterval
open OAI.NumberTheory.Transcendence

namespace SemialgMoments.ArithVar

open SemialgMoments.OneVar SemialgMoments.ArithVar.Incl Monodromy

/-- **In dimension one, a difference of two branches satisfies a polynomial relation over `ℚ̄`.** -/
theorem rel_of_varOf_one (P : SemialgPair) (hP : ∀ i, P.N i ≤ 1) {Δ : ℝ → ℂ}
    (h : VarOf P.moment Δ) :
    ∃ (Q : KZ.Qbar[X][X]) (t₁ : ℝ) (Hd : ℂ → ℂ), Q ≠ 0 ∧ 0 < t₁ ∧
      (∀ x : ℝ, 0 < x → x ≤ t₁ → AnalyticAt ℂ Hd (x : ℂ)) ∧
      (∀ᶠ z in 𝓝 (t₁ : ℂ), bev Q z (Hd z) = 0) ∧
      ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), Δ t = twoPiI * Hd t := by
  obtain ⟨r, K, φ, ρ, a, b, p, R, S₀, DQ⟩ := OneVar.exists_arcDecompQ P hP
  have D := DQ.decomp
  obtain ⟨G, ρ', t₀, t₁, γ, γ', F, F', Φ, Φ', hG, ht₀, ht₁, hγ, hγ', h0, h0', h1, h1', hF, hF',
    hF0, hF0', hΦ, hΦ1, hΦ1', hΔ⟩ := h
  set Ω := (ArcDecomp.singSet φ a b p S₀)ᶜ with hΩ
  have hfin : Ωᶜ.Finite := by rw [hΩ, compl_compl]; exact D.singSet_finite
  have hΩo : IsOpen Ω := D.singSet_finite.isClosed.isOpen_compl
  have hA := Incl.ArcDecomp.germSystem D
  have hC : ∀ s ∈ Ω, ∃ᶠ s' in 𝓝 s, s' ∉ cutSet φ a b := fun s _ =>
    frequently_notMem_cutSet D.arcData s
  have hloc : ∀ s ∈ Ω, ∃ f, Adm (accSys p) (cutSet φ a b) (jFun φ ρ a b R) s f :=
    fun s hs => Incl.ArcDecomp.adm_loc D hs
  have hρ' : 0 < ρ' := (norm_nonneg _).trans_lt ht₀
  have hGa := chk_analytic hρ' hG
  -- inside the small disc, `jFun` is the series
  have hJG : ∀ t : ℂ, ‖t‖ < min r ρ' → jFun φ ρ a b R t = G t := by
    intro t ht
    have h1 : ‖t‖ < r := ht.trans_le (min_le_left _ _)
    have h2 : ‖t‖ < ρ' := ht.trans_le (min_le_right _ _)
    change R t + ∑ k, momGen (φ k) (ρ k) (a k) (b k) t = G t
    rw [← D.sum_eq t h1, BranchClaim.seriesSum, (hG t h2).tsum_eq]
  -- a base point on the positive axis, off the singular set
  have hpre : {x : ℝ | (x : ℂ) ∈ Ωᶜ}.Finite :=
    hfin.preimage Complex.ofReal_injective.injOn
  obtain ⟨ε, hε, hεle, hεB⟩ := exists_Ioo_avoid hpre (lt_min D.pos hρ')
  set s₀ : ℝ := ε / 2 with hs₀
  have hs₀p : 0 < s₀ := by positivity
  have hs₀Ω : (s₀ : ℂ) ∈ Ω := by
    by_contra hc
    exact hεB s₀ ⟨hs₀p, by linarith⟩ hc
  have hs₀n : ‖(s₀ : ℂ)‖ < min r ρ' := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs₀p]; linarith
  have hadm₀ : Adm (accSys p) (cutSet φ a b) (jFun φ ρ a b R) (s₀ : ℂ) G := by
    refine ⟨hGa _ (mem_ball_zero_iff.2 (hs₀n.trans_le (min_le_right _ _))), ?_⟩
    have hball : ∀ᶠ s' in 𝓝 (s₀ : ℂ), ‖s'‖ < min r ρ' :=
      continuous_norm.continuousAt.eventually_lt continuousAt_const hs₀n
    filter_upwards [eventually_eventually_nhds.2 hball] with s' hs' _
    refine ⟨fun _ => 0, hA.zero s', ?_⟩
    filter_upwards [hs'] with z hz
    rw [hJG z hz, add_zero]
  -- the segment from `s₀` to `t₀`
  set sg : I → ℂ := fun τ => (s₀ : ℂ) + ((τ : ℝ) : ℂ) * (t₀ - s₀) with hsg
  have hsgc : Continuous sg := by
    refine continuous_const.add (Continuous.mul ?_ continuous_const)
    exact Complex.continuous_ofReal.comp continuous_subtype_val
  have hsgb : ∀ τ, sg τ ∈ ball (0 : ℂ) ρ' := by
    intro τ
    have h1 : (s₀ : ℂ) ∈ ball (0 : ℂ) ρ' :=
      mem_ball_zero_iff.2 (hs₀n.trans_le (min_le_right _ _))
    have h2 : t₀ ∈ ball (0 : ℂ) ρ' := mem_ball_zero_iff.2 ht₀
    have := (convex_ball (0 : ℂ) ρ').add_smul_sub_mem h1 h2 ⟨τ.2.1, τ.2.2⟩
    simpa [hsg, Complex.real_smul] using this
  have hsgF : IsContinuation sg (fun _ => G) :=
    Monodromy.isContinuation_const fun τ => hGa _ (hsgb τ)
  have hsg0 : sg 0 = (s₀ : ℂ) := by simp [hsg]
  have hsg1 : sg 1 = t₀ := by simp [hsg]
  have hPs : ∀ᶠ s in 𝓝[≠] t₀, Adm (accSys p) (cutSet φ a b) (jFun φ ρ a b R) s G := by
    have := IsContinuation.adm_punctured hA hC hloc hΩo hfin hsgc hsgF
      (by rw [hsg0]; exact Incl.Adm.punctured hadm₀) 1
    rwa [hsg1] at this
  -- along the two paths
  have hpath : ∀ {γ : I → ℂ} {F : I → ℂ → ℂ}, Continuous γ → γ 0 = t₀ → γ 1 = (t₁ : ℂ) →
      IsContinuation γ F → F 0 =ᶠ[𝓝 t₀] G →
      ∀ᶠ s in 𝓝[≠] (t₁ : ℂ), Adm (accSys p) (cutSet φ a b) (jFun φ ρ a b R) s (F 1) := by
    intro γ F hγ h0 h1 hF hF0
    have hstart : ∀ᶠ s in 𝓝[≠] (γ 0), Adm (accSys p) (cutSet φ a b) (jFun φ ρ a b R) s (F 0) := by
      rw [h0]
      filter_upwards [hPs, (eventually_eventually_nhds.2 hF0).filter_mono nhdsWithin_le_nhds]
        with s hs he
      exact OneVar.Adm.congr hs (EventuallyEq.symm he)
    have := IsContinuation.adm_punctured hA hC hloc hΩo hfin hγ hF hstart 1
    rwa [h1] at this
  -- at `t₁`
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
  have hsub := Adm.sub_mem hA hs₁Ω (hC s₁ hs₁Ω) hs₁a hs₁b
  have hD : accSys p s₁ (fun z => Φ z - Φ' z) := by
    refine hA.congr hsub ?_
    filter_upwards [hs₁Φ, hs₁Φ'] with z e e'
    rw [e, e']
  -- the difference is `2πi` times an algebraic germ
  obtain ⟨g', hg', heq⟩ := hD
  have hs₁' : s₁ ∉ ArcDecomp.singSet φ a b p S₀ := hs₁Ω
  have hs₁0 : s₁ ≠ 0 := ne_zero_of_notMem_singSet hs₁'
  have hreg : ∀ k, s₁⁻¹ ∈ Regular (p k) := regular_of_notMem_singSet hs₁'
  have hn : ∀ k, ∃ n : Fin (p k).natDegree → ℤ, g' k =ᶠ[𝓝 s₁⁻¹]
      fun z => twoPiI * ∑ j, (n j : ℂ) * (localBranches (hreg k)).φ j z := fun k =>
    (hg' k).exists_eq_sum _ (localBranches (hreg k)).center_mem
  choose n hn using hn
  set Hd : ℂ → ℂ := fun z => (Φ z - Φ' z) / twoPiI with hHd
  have hHdeq : Hd =ᶠ[𝓝 s₁] fun z =>
      ∑ k, ∑ j, ((n k j : ℤ) : ℂ) * acqFun p hreg ⟨k, j⟩ z := by
    have hinv : ∀ k, ∀ᶠ z in 𝓝 s₁, g' k z⁻¹ =
        twoPiI * ∑ j, (n k j : ℂ) * (localBranches (hreg k)).φ j z⁻¹ := fun k =>
      (continuousAt_inv₀ hs₁0).eventually (hn k)
    filter_upwards [heq, eventually_all.2 hinv] with z e1 e2
    simp only [hHd, e1, acqFun]
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [e2 k, Finset.mul_sum, Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    have : twoPiI ≠ 0 := twoPiI_ne_zero
    field_simp
  have halg : AlgAt s₁ Hd := by
    refine AlgAt.congr ?_ (hHdeq.symm.filter_mono nhdsWithin_le_nhds)
    refine AlgAt.fun_sum _ fun k _ => AlgAt.fun_sum _ fun j _ => ?_
    exact (algAt_const _ (intCast_mem_qbar _)).fun_mul (algAt_acqFun DQ.qbar hs₁0 hreg ⟨k, j⟩)
  obtain ⟨Qr, hQr0, hQr⟩ := algAt_iff.1 halg
  -- the relation continues to `t₁` and down the ray
  have hHa : ∀ z ∈ ball (t₁ : ℂ) r₃, AnalyticAt ℂ Hd z := fun z hz => (hDa z hz).div_const
  have hrelA : AnalyticOnNhd ℂ (fun z => bev Qr z (Hd z)) (ball (t₁ : ℂ) r₃) := fun z hz =>
    analyticAt_bev Qr (hHa z hz)
  have hrel0 : EqOn (fun z => bev Qr z (Hd z)) 0 (ball (t₁ : ℂ) r₃) :=
    hrelA.eqOn_zero_of_preconnected_of_frequently_eq_zero (convex_ball _ _).isPreconnected
      hs₁B hQr.frequently
  have hrel1 : ∀ᶠ z in 𝓝 (t₁ : ℂ), bev Qr z (Hd z) = 0 := by
    filter_upwards [ball_mem_nhds (t₁ : ℂ) hr₃0] with z hz using hrel0 hz
  refine ⟨Qr, t₁, Hd, hQr0, ht₁,
    fun x hx hx' => ((hΦ x hx hx').1.sub (hΦ x hx hx').2).div_const, hrel1, ?_⟩
  filter_upwards [hΔ] with t ht
  have hne : twoPiI ≠ 0 := twoPiI_ne_zero
  rw [ht]; simp only [hHd]; field_simp

/-! ### Affine substitution in a relation -/

/-- `Q(a + b r, w)` as a polynomial relation in `(r, w)`. -/
def affSub (a b : KZ.Qbar) (Q : KZ.Qbar[X][X]) : KZ.Qbar[X][X] :=
  Q.map (Polynomial.compRingHom (C a + C b * X))

theorem bev_affSub (a b : KZ.Qbar) (Q : KZ.Qbar[X][X]) (r w : ℂ) :
    bev (affSub a b Q) r w = bev Q ((a : ℂ) + (b : ℂ) * r) w := by
  unfold bev affSub
  rw [eval₂_map]
  congr 1
  refine RingHom.ext fun c => ?_
  simp only [RingHom.comp_apply, Polynomial.coe_compRingHom_apply, coe_eval₂RingHom, eval₂_comp,
    eval₂_add, eval₂_mul, eval₂_C, eval₂_X]
  rfl

theorem affSub_ne_zero {a b : KZ.Qbar} (hb : b ≠ 0) {Q : KZ.Qbar[X][X]} (hQ : Q ≠ 0) :
    affSub a b Q ≠ 0 := by
  set q : KZ.Qbar[X] := C a + C b * X with hq
  set q' : KZ.Qbar[X] := C (-a / b) + C b⁻¹ * X with hq'
  have hqq : q.comp q' = X := by
    rw [hq, hq', add_comp, mul_comp, C_comp, C_comp, X_comp, mul_add, ← mul_assoc, ← C_mul,
      ← C_mul, show b * (-a / b) = -a by field_simp, mul_inv_cancel₀ hb, C_1, one_mul,
      ← add_assoc, ← C_add, add_neg_cancel, C_0, zero_add]
  have hinj : Function.Injective (Polynomial.compRingHom q) := fun c d h => by
    have := congrArg (fun p => p.comp q') h
    simpa only [Polynomial.coe_compRingHom_apply, comp_assoc, hqq, comp_X] using this
  exact (Polynomial.map_ne_zero_iff hinj).2 hQ

/-! ### Corollary `rays`(2) along algebraic rays -/

/-- **An algebraic function along an algebraic ray is in `ℐ_0`.** -/
theorem inI_zero_of_ray {Q : KZ.Qbar[X][X]} (hQ : Q ≠ 0) {D : ℂ → ℂ} {W : Set ℂ}
    (hWc : IsPreconnected W) (hD : AnalyticOnNhd ℂ D W) {t₁ : ℂ} (ht₁ : t₁ ∈ W)
    (hrel : ∀ᶠ z in 𝓝 t₁, bev Q z (D z) = 0) (a b : KZ.Qbar) (hb : b ≠ 0) {x₀ : ℝ} (hx₀ : 0 < x₀)
    (hray : ∀ r ∈ Ioo 0 x₀, (a : ℂ) + (b : ℂ) * r ∈ W) :
    InI 0 (fun r : ℝ => D ((a : ℂ) + (b : ℂ) * r)) := by
  have hE : AnalyticOnNhd ℂ (fun z => bev Q z (D z)) W := fun z hz =>
    VarN.analyticAt_bev Q (hD z hz)
  have hE0 := hE.eqOn_zero_of_preconnected_of_eventuallyEq_zero hWc ht₁ hrel
  obtain ⟨k, hk, hke⟩ := Incl.exists_sa_of_root (affSub_ne_zero hb hQ) hx₀
    (h := fun r : ℝ => D ((a : ℂ) + (b : ℂ) * r))
    (fun r hr => (hD _ (hray r hr)).continuousAt.comp (f := fun r : ℝ => (a : ℂ) + (b : ℂ) * r)
      (continuous_const.add (continuous_const.mul Complex.continuous_ofReal)).continuousAt)
    (fun r hr => by rw [bev_affSub]; exact hE0 (hray r hr))
  exact (inI_zero_iff _).2 ⟨k, hk, hke⟩

/-- **Corollary `rays`(2) in dimension one**, on every algebraic ray: if two branches with difference
`Δ` on the positive ray continue (as the difference `2πi D`, `D` analytic on a connected open set
`W` containing the positive segment) to the ray `t = a + b r`, `a, b ∈ ℚ̄`, then `D` along that ray
is in `ℐ_0`. -/
theorem rays_one (P : SemialgPair) (hP : ∀ i, P.N i ≤ 1) {Δ : ℝ → ℂ} (h : VarOf P.moment Δ)
    {D : ℂ → ℂ} {W : Set ℂ} (hWo : IsOpen W) (hWc : IsPreconnected W) (hD : AnalyticOnNhd ℂ D W)
    (hpos : ∀ x : ℝ, 0 < x → (x : ℂ) ∈ W)
    (hΔ : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), Δ t = twoPiI * D t)
    (a b : KZ.Qbar) (hb : b ≠ 0) {x₀ : ℝ} (hx₀ : 0 < x₀)
    (hray : ∀ r ∈ Ioo 0 x₀, (a : ℂ) + (b : ℂ) * r ∈ W) :
    InI 0 (fun r : ℝ => D ((a : ℂ) + (b : ℂ) * r)) := by
  obtain ⟨Q, t₁, Hd, hQ, ht₁, hHa, hrel, hΔ'⟩ := rel_of_varOf_one P hP h
  have hne : twoPiI ≠ 0 := twoPiI_ne_zero
  -- `Hd = D` near `0+`
  have hev : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), Hd t - D t = 0 := by
    filter_upwards [hΔ, hΔ'] with t e1 e2
    rw [e1] at e2
    rw [mul_left_cancel₀ hne e2, sub_self]
  obtain ⟨δ, hδ, hδs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hev
  -- along `(0, t₁]`
  set g : ℝ → ℂ := fun x => Hd x - D x with hg
  have han : AnalyticOnNhd ℝ g (Ioc 0 t₁) := fun x hx =>
    (((hHa x hx.1 hx.2).sub (hD _ (hpos x hx.1))).restrictScalars (𝕜 := ℝ)).comp
      (Complex.ofRealCLM.analyticAt x)
  set x₀' := min δ t₁ / 2 with hx₀'
  have hx₀p : 0 < x₀' := by rw [hx₀']; have := lt_min hδ ht₁; linarith
  have hx₀I : x₀' ∈ Ioc 0 t₁ := ⟨hx₀p, by
    have := min_le_right δ t₁; rw [hx₀']; linarith⟩
  have hgz : g =ᶠ[𝓝 x₀'] 0 := by
    filter_upwards [Ioo_mem_nhds hx₀p (show x₀' < δ by
      have := min_le_left δ t₁; rw [hx₀']; linarith [lt_min hδ ht₁])] with x hx
    exact hδs hx
  have hseg := han.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_Ioc hx₀I hgz
  -- near `t₁` in `ℂ`
  have hfreq : ∃ᶠ z in 𝓝[≠] (t₁ : ℂ), Hd z - D z = 0 := by
    have ht : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[<] t₁) (𝓝[≠] (t₁ : ℂ)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨(Complex.continuous_ofReal.tendsto t₁).mono_left
        nhdsWithin_le_nhds, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with x hx
      exact fun h' => (ne_of_lt hx) (Complex.ofReal_injective h')
    refine ht.frequently (Eventually.frequently ?_)
    filter_upwards [Ioo_mem_nhdsLT ht₁] with x hx
    exact hseg ⟨hx.1, hx.2.le⟩
  have hnear : ∀ᶠ z in 𝓝 (t₁ : ℂ), Hd z - D z = 0 :=
    ((hHa t₁ ht₁ le_rfl).sub (hD _ (hpos t₁ ht₁))).frequently_zero_iff_eventually_zero.1 hfreq
  refine inI_zero_of_ray hQ hWc hD (hpos t₁ ht₁) ?_ a b hb hx₀ hray
  filter_upwards [hrel, hnear] with z e1 e2
  rwa [← sub_eq_zero.1 e2]

/-! ### Proposition `gap` in dimension one -/

/-- **Proposition `gap` for `n ≤ 1`**: for `q ≥ 1` and `A ≠ 0`, the germ `2πi A (log(1+t))^q` is not
a difference of two branches for any presentation of dimension `≤ 1`. -/
theorem gap_one {q : ℕ} (hq : 1 ≤ q) {A : ℂ} (hA : A ≠ 0) :
    ¬ InV 1 (fun t : ℝ => 2 * (Real.pi : ℂ) * Complex.I * A * ((Real.log (1 + t) : ℝ) : ℂ) ^ q) := by
  rintro ⟨M, ⟨P, hP, hM⟩, hV⟩
  have hM' : M = P.moment := funext fun m => (hM m).symm
  subst hM'
  set W : Set ℂ := {z : ℂ | -1 < z.re} with hW
  set L : ℂ → ℂ := fun z => A * Complex.log (1 + z) ^ q with hL
  have hWo : IsOpen W := isOpen_lt continuous_const Complex.continuous_re
  have hLa : AnalyticOnNhd ℂ L W := fun z hz => by
    have h1 : 1 + z ∈ slitPlane := Or.inl (by simp only [Complex.add_re, Complex.one_re]; linarith [hz.out])
    exact analyticAt_const.mul (((analyticAt_clog h1).comp
      (analyticAt_const.add analyticAt_id)).pow q)
  have hpos : ∀ x : ℝ, 0 < x → (x : ℂ) ∈ W := fun x hx => by
    show -1 < (x : ℂ).re; simp; linarith
  have hΔ : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
      2 * (Real.pi : ℂ) * Complex.I * A * ((Real.log (1 + t) : ℝ) : ℂ) ^ q = twoPiI * L t := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : (0 : ℝ) ≤ 1 + t := by linarith [ht.out]
    simp only [hL, twoPiI]
    rw [Complex.ofReal_log ht']; push_cast; ring
  have hI := rays_one P hP hV hWo (convex_halfSpace_re_gt (-1)).isPreconnected hLa hpos hΔ
    (-1) 1 one_ne_zero one_pos (fun r hr => by
      show -1 < ((((-1 : KZ.Qbar) : ℂ) + ((1 : KZ.Qbar) : ℂ) * r)).re
      simp; exact hr.1)
  obtain ⟨K, hK⟩ := hI
  classical
  have hmom := prop_moving_nilR hK (massHyp_zero K _ hK) {((0 : ℚ), q)} (fun _ => A) (by
    filter_upwards [self_mem_nhdsWithin] with r hr
    have hr0 : (0 : ℝ) ≤ r := le_of_lt hr.out
    simp only [hL, nilR, Finset.sum_singleton, Rat.cast_zero, Real.rpow_zero, Complex.ofReal_one,
      mul_one]
    congr 2
    rw [Complex.ofReal_log hr0]; congr 1; push_cast; ring) ((0 : ℚ), q) (Finset.mem_singleton_self _)
  exact hA (hmom.2 (by simp only; omega))

end SemialgMoments.ArithVar
