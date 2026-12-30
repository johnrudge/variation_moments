module

public import SemialgMoments.New.ArithVarInclSys
public import SemialgMoments.New.ArithVarInclSA
public import SemialgMoments.New.ArithVarCor
public import SemialgMoments.New.OneVarAlgQbar
public import SemialgMoments.New.OneVarAlgWronsk
public import SemialgMoments.New.OneVarStructure
public import SemialgMoments.New.PolytopeGreen

/-!
# The geometric inclusion of Theorem A in dimension one: `VarInclusion 1`

**`varInclusion_one : VarInclusion 1`**, i.e. `𝒱_1 ⊆ 2πi ℐ_0`: for every semialgebraic pair with
all terms of dimension `≤ 1`, every difference of two branches of the moment generating function
on the positive ray (along any two paths, from any base point of the disc of convergence) is `2πi`
times a semialgebraic germ.

Route:
1. the arc decomposition `Σ M_m t^m = R + Σ_k momGen_k` with curves over `ℚ̄`
   (`OneVar.exists_arcDecompQ`);
2. every germ obtained by continuation of the series is, near every point off the finite singular
   set, a branch of `R + Σ_k momGen_k` modulo the local system `accSys` of acquired terms
   `Σ_k t⁻¹ g_k(t⁻¹)`, `g_k ∈ 2πi ℤ⟨branches of p_k⟩` (`IsContinuation.adm_punctured`, which
   allows the paths to pass through singular points);
3. two such branches differ by an element of `accSys`, which divided by `2πi` is algebraic over
   `ℚ̄(t)` (`algAt_acqFun`); the algebraic relation continues down the ray `(0, t₁]`;
4. a continuous root of an algebraic equation over `ℚ̄` is semialgebraic near `0+`
   (`exists_sa_of_root`).

Consequences: `inTwoPiI_one_of_polytopeClass` (the same for pairs whose terms are of dimension
`≤ 1`, planar terms or polytope terms, of any dimension, by the Green reductions), the
monotonicity `InTwoPiI.mono`, and `varInclusion_polytopeClass n`, the restriction of
`VarInclusion n` to that class.
-/

@[expose] public section
noncomputable section

open Complex Filter Topology Set Metric Polynomial MeasureTheory Problem26 unitInterval
open OAI.NumberTheory.Transcendence

namespace SemialgMoments.ArithVar

open SemialgMoments.OneVar SemialgMoments.ArithVar.Incl Monodromy

/-- **Theorem A, `⊆`, for one-variable pairs.**  Every difference of two branches of the moment
generating function of a semialgebraic pair in dimensions `≤ 1` is `2πi` times a semialgebraic
germ. -/
theorem inTwoPiI_one_of_oneVar (P : SemialgPair) (hP : ∀ i, P.N i ≤ 1) {Δ : ℝ → ℂ}
    (h : VarOf P.moment Δ) : InTwoPiI 1 Δ := by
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
  have hseg := chk_segment (D := fun z => bev Qr z (Hd z))
    (fun x hx hx' => analyticAt_bev Qr (((hΦ x hx hx').1.sub (hΦ x hx hx').2).div_const))
    hrel1 ht₁
  -- semialgebraicity
  obtain ⟨k, hk, hke⟩ := exists_sa_of_root hQr0 ht₁ (h := fun x : ℝ => Hd x)
    (fun x hx => (((hΦ x hx.1 hx.2.le).1.sub (hΦ x hx.1 hx.2.le).2).div_const).continuousAt.comp
      Complex.continuous_ofReal.continuousAt)
    (fun x hx => hseg x hx.1 hx.2.le)
  refine ⟨fun x => Hd x, (inI_zero_iff _).2 ⟨k, hk, hke⟩, ?_⟩
  filter_upwards [hΔ] with t ht
  rw [ht]
  have h2 : twoPiI = 2 * (Real.pi : ℂ) * Complex.I := rfl
  have hne : twoPiI ≠ 0 := twoPiI_ne_zero
  simp only [hHd]
  rw [← h2]
  field_simp

/-- **`VarInclusion 1`** (Theorem A, `𝒱_1 ⊆ 2πi ℐ_0`). -/
theorem varInclusion_one : VarInclusion 1 := by
  rintro Δ ⟨M, ⟨P, hP, hM⟩, hV⟩
  have hM' : M = P.moment := funext fun m => (hM m).symm
  subst hM'
  exact inTwoPiI_one_of_oneVar P hP hV

/-- The same for pairs whose terms are of dimension `≤ 1`, planar terms, or polytope terms (of any
dimension): their branch differences are already in `2πi ℐ_0`. -/
theorem inTwoPiI_one_of_polytopeClass (P : SemialgPair)
    (h : ∀ i, P.N i ≤ 1 ∨ Planar.PlanarTerm (P.f i) (P.g i) ∨
      Polytope.PolytopeTerm (P.f i) (P.g i)) {Δ : ℝ → ℂ} (hV : VarOf P.moment Δ) :
    InTwoPiI 1 Δ := by
  obtain ⟨P₁, hN, hmom⟩ := Polytope.exists_oneVar_of_polytope P h
  rw [← hmom] at hV
  exact inTwoPiI_one_of_oneVar P₁ hN hV

/-! ## Monotonicity of `ℐ_q` and of `2πi ℐ_{n-1}` -/

/-- `ℐ_q ⊆ ℐ_{q+1}` (without mass bounds), over any set of parameters. -/
theorem InIK.succ {k : Set ℝ} {q : ℕ} {P : ℝ → ℂ} (h : InIK k q P) : InIK k (q + 1) P := by
  obtain ⟨K, hK⟩ := h
  have s1 := hK.sa
  have hsa : Geo.SA k (parExt K fun _ v => FiltVar.unitInd v) := by
    unfold parExt FiltVar.unitInd
    sadef
  refine ⟨parExt K fun _ v => FiltVar.unitInd v, hsa, ?_⟩
  filter_upwards [hK.ev] with r hr
  have hmp := volume_preserving_piFinSuccAbove (fun _ : Fin (q + 1) => ℝ) (Fin.last q)
  rw [parExt_fib]
  constructor
  · exact (hmp.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).2
      (par_integrable_unitInd.mul_prod hr.1)
  · simp only [Function.comp_def]
    rw [hmp.integral_comp' (f := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (q + 1) => ℝ)
        (Fin.last q)) (fun z : ℝ × (Fin q → ℝ) => FiltVar.unitInd z.1 * fib K r z.2),
      show (volume : Measure (ℝ × (Fin q → ℝ))) = (volume : Measure ℝ).prod volume from rfl,
      integral_prod_mul (fun v => FiltVar.unitInd v) (fib K r), par_integral_unitInd, hr.2,
      one_mul]

theorem InIK.mono {k : Set ℝ} {q q' : ℕ} {P : ℝ → ℂ} (h : InIK k q P) (hq : q ≤ q') :
    InIK k q' P := by
  induction hq with
  | refl => exact h
  | step _ ih => exact ih.succ

/-- The zero germ lies in `ℐ_q`. -/
theorem InIK.zero (k : Set ℝ) (q : ℕ) : InIK k q fun _ => 0 := by
  refine ⟨fun _ => 0, Geo.SA.zero, Eventually.of_forall fun r => ⟨?_, ?_⟩⟩
  · exact integrable_zero _ _ _
  · show (0 : ℂ) = ∫ _ : Fin q → ℝ, (0 : ℂ)
    simp

theorem InTwoPiIK.mono {k : Set ℝ} {n n' : ℕ} {Δ : ℝ → ℂ} (h : InTwoPiIK k n Δ) (hn : n ≤ n') :
    InTwoPiIK k n' Δ := by
  rcases n with _ | n
  · rcases n' with _ | n'
    · exact h
    · exact ⟨fun _ => 0, InIK.zero k n',
        (show ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), Δ t = 0 from h).mono fun t ht => by rw [ht]; ring⟩
  · obtain ⟨n', rfl⟩ : ∃ m, n' = m + 1 := ⟨n' - 1, by omega⟩
    obtain ⟨P, hP, he⟩ := h
    exact ⟨P, hP.mono (by omega), he⟩

theorem InI.succ {q : ℕ} {P : ℝ → ℂ} (h : InI q P) : InI (q + 1) P := InIK.succ h

theorem InI.mono {q q' : ℕ} {P : ℝ → ℂ} (h : InI q P) (hq : q ≤ q') : InI q' P := InIK.mono h hq

theorem InTwoPiI.mono {n n' : ℕ} {Δ : ℝ → ℂ} (h : InTwoPiI n Δ) (hn : n ≤ n') :
    InTwoPiI n' Δ := InTwoPiIK.mono h hn

/-- **`VarInclusion n` restricted to the polytope class.**  For every `n`, every difference of two
branches for a pair of dimension `≤ n` whose terms are of dimension `≤ 1`, planar terms, or
polytope terms lies in `2πi ℐ_{n-1}`. -/
theorem varInclusion_polytopeClass (n : ℕ) (Δ : ℝ → ℂ)
    (h : ∃ P : SemialgPair, (∀ i, P.N i ≤ n) ∧
      (∀ i, P.N i ≤ 1 ∨ Planar.PlanarTerm (P.f i) (P.g i) ∨
        Polytope.PolytopeTerm (P.f i) (P.g i)) ∧ VarOf P.moment Δ) :
    InTwoPiI n Δ := by
  obtain ⟨P, hn, hcl, hV⟩ := h
  rcases n with _ | n
  · exact varInclusion_zero Δ ⟨P.moment, ⟨P, hn, fun _ => rfl⟩, hV⟩
  · exact (inTwoPiI_one_of_polytopeClass P hcl hV).mono (by omega)

end SemialgMoments.ArithVar
