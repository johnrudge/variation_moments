module

public import SemialgMoments.Families.RaysAff
public import SemialgMoments.Families.GapUpper
public import SemialgMoments.Families.BranchSysCont
public import SemialgMoments.New.BranchBasePoint

/-!
# Proposition `gap`, lower bound, unconditionally

If `2πi A (log(1+t))^q` is a difference of two branches of the moment series of a presentation of
dimension `n` (on the positive ray), then `q + 1 ≤ n` and `A ∈ 𝒮_{n-1-q}`.

The two branches are continued from the positive ray to the ray `s = -1 - r` of `s = 1/t`
(inside the branch system of the presentation, along a path avoiding its finitely many
singularities and `t = -1`); there `log(1+t)` continues to `log r - log(1+r) + 2πi N`, and
Corollary `rays`(2) on the ray `s = -1 - r` (`varInclusion_affD`) together with
`gap_lower_uncond` gives the claim.

* `pCont_trans`: concatenation of continuations along `Path.trans`.
* `exists_branchSys`: the branch system of a presentation, unconditionally.
* `gap_lower_full`: **Proposition `gap`, lower bound**, from `InV n (gapDelta A q)`.
-/

open Filter Topology Set Metric unitInterval Complex

@[expose] public section
noncomputable section

namespace SemialgMoments.ArithVar.VarN

open Monodromy BranchClaim OneVar CubeDatum

/-! ### Concatenation of continuations -/

/-- `[0,1/2] → [0,1]`, clamped. -/
def dblL (t : I) : I := Set.projIcc 0 1 zero_le_one (2 * (t : ℝ))
/-- `[1/2,1] → [0,1]`, clamped. -/
def dblR (t : I) : I := Set.projIcc 0 1 zero_le_one (2 * (t : ℝ) - 1)

theorem continuous_dblL : Continuous dblL := by unfold dblL; fun_prop
theorem continuous_dblR : Continuous dblR := by unfold dblR; fun_prop

theorem transL_eq {x y z : ℂ} (γ₁ : Path x y) (γ₂ : Path y z) {t : I} (ht : (t : ℝ) ≤ 1 / 2) :
    (γ₁.trans γ₂) t = γ₁ (dblL t) := by
  rw [Path.trans_apply, dite_eq_left ht]
  congr 1
  unfold dblL
  rw [Set.projIcc_of_mem]

theorem transR_eq {x y z : ℂ} (γ₁ : Path x y) (γ₂ : Path y z) {t : I} (ht : 1 / 2 ≤ (t : ℝ)) :
    (γ₁.trans γ₂) t = γ₂ (dblR t) := by
  rw [Path.trans_apply]
  split_ifs with h
  · have : (t : ℝ) = 1 / 2 := le_antisymm h ht
    have e1 : dblR t = 0 := by
      unfold dblR; rw [this]; norm_num
    rw [e1, γ₂.source]
    convert γ₁.target using 2
    ext; simp [this]
  · congr 1
    unfold dblR
    rw [Set.projIcc_of_mem]

/-- The concatenated family. -/
def transFamV (F₁ F₂ : I → ℂ → ℂ) (t : I) : ℂ → ℂ :=
  if (t : ℝ) ≤ 1 / 2 then F₁ (dblL t) else F₂ (dblR t)

theorem dblL_half {t : I} (ht : (t : ℝ) = 1 / 2) : dblL t = 1 := by
  unfold dblL; rw [ht]; norm_num

theorem dblR_half {t : I} (ht : (t : ℝ) = 1 / 2) : dblR t = 0 := by
  unfold dblR; rw [ht]; norm_num

theorem transFamV_zero (F₁ F₂ : I → ℂ → ℂ) : transFamV F₁ F₂ 0 = F₁ 0 := by
  simp only [transFamV]; rw [ite_eq_left (by simp)]; congr 1; unfold dblL; ext; simp

theorem transFamV_one (F₁ F₂ : I → ℂ → ℂ) : transFamV F₁ F₂ 1 = F₂ 1 := by
  simp only [transFamV]; rw [ite_eq_right (by norm_num)]; congr 1; unfold dblR; ext; norm_num

/-- **Concatenation of continuations.** -/
theorem isContinuation_transV {x y z : ℂ} {γ₁ : Path x y} {γ₂ : Path y z} {F₁ F₂ : I → ℂ → ℂ}
    (h₁ : IsContinuation γ₁ F₁) (h₂ : IsContinuation γ₂ F₂) (h : F₁ 1 =ᶠ[𝓝 y] F₂ 0) :
    IsContinuation (γ₁.trans γ₂) (transFamV F₁ F₂) := by
  have G₁ := h₁.comp continuous_dblL
  have G₂ := h₂.comp continuous_dblR
  have hj : ∀ᶠ s in 𝓝 (⟨1 / 2, by norm_num, by norm_num⟩ : I),
      F₂ 0 =ᶠ[𝓝 ((γ₁.trans γ₂) s)] F₁ 1 := by
    have hy : (γ₁.trans γ₂) ⟨1 / 2, by norm_num, by norm_num⟩ = y := by
      rw [transL_eq _ _ (le_refl _), dblL_half rfl, γ₁.target]
    have := (γ₁.trans γ₂).continuous.continuousAt (x := ⟨1 / 2, by norm_num, by norm_num⟩)
    rw [ContinuousAt, hy] at this
    exact this.eventually h.symm.eventuallyEq_nhds
  constructor
  · intro t
    unfold transFamV
    split_ifs with ht
    · rw [transL_eq _ _ ht]; exact G₁.analyticAt t
    · rw [transR_eq _ _ (le_of_lt (not_le.1 ht))]; exact G₂.analyticAt t
  · intro t
    rcases lt_trichotomy (t : ℝ) (1 / 2) with ht | ht | ht
    · have hev : ∀ᶠ s : I in 𝓝 t, (s : ℝ) < 1 / 2 :=
        (continuous_subtype_val.continuousAt).eventually (gt_mem_nhds ht)
      filter_upwards [hev, G₁.locally_eq t] with s hs hG
      simp only [transFamV, ite_eq_left hs.le, ite_eq_left ht.le]
      rw [transL_eq _ _ hs.le]; exact hG
    · have hT : t = ⟨1 / 2, by norm_num, by norm_num⟩ := Subtype.ext ht
      have hFt : transFamV F₁ F₂ t = F₁ 1 := by
        simp only [transFamV, ite_eq_left ht.le, dblL_half ht]
      rw [hFt]
      have hG1 := G₁.locally_eq t
      have hG2 := G₂.locally_eq t
      rw [← hT] at hj
      simp only [Function.comp_apply, dblL_half ht, dblR_half ht] at hG1 hG2
      filter_upwards [hG1, hG2, hj] with s s1 s2 s3
      by_cases hs : (s : ℝ) ≤ 1 / 2
      · simp only [transFamV, ite_eq_left hs]; rw [transL_eq _ _ hs]; exact s1
      · simp only [transFamV, ite_eq_right hs]
        have hs' : 1 / 2 ≤ (s : ℝ) := le_of_lt (not_le.1 hs)
        have := s3; rw [transR_eq _ _ hs'] at this
        rw [transR_eq _ _ hs']; exact s2.trans this
    · have hev : ∀ᶠ s : I in 𝓝 t, 1 / 2 < (s : ℝ) :=
        (continuous_subtype_val.continuousAt).eventually (lt_mem_nhds ht)
      filter_upwards [hev, G₂.locally_eq t] with s hs hG
      simp only [transFamV, ite_eq_right (not_le.2 hs), ite_eq_right (not_le.2 ht)]
      rw [transR_eq _ _ hs.le]; exact hG

theorem pCont_trans {a b c : ℂ} {γ₁ : Path a b} {γ₂ : Path b c} {g : GermAt a} {h : GermAt b}
    {k : GermAt c} (H₁ : PCont γ₁ g h) (H₂ : PCont γ₂ h k) : PCont (γ₁.trans γ₂) g k := by
  obtain ⟨F₁, hF₁, rfl, rfl⟩ := H₁
  obtain ⟨F₂, hF₂, h0, rfl⟩ := H₂
  exact ⟨transFamV F₁ F₂, isContinuation_transV hF₁ hF₂ (Germ.coe_eq.1 h0.symm),
    by rw [transFamV_zero], by rw [transFamV_one]⟩

theorem isContinuation_powV {γ : I → ℂ} {F : I → ℂ → ℂ} (hF : IsContinuation γ F) (q : ℕ) :
    IsContinuation γ (fun t z => F t z ^ q) where
  analyticAt t := (hF.analyticAt t).pow q
  locally_eq t := by
    filter_upwards [hF.locally_eq t] with s h
    filter_upwards [h] with z hz
    rw [hz]

/-! ### The branch system of a presentation -/

/-- **The branch system of a presentation**, unconditionally: a branch system on a cofinite set
`Ω` containing the germs of the moment series near `0`. -/
theorem exists_branchSys {n : ℕ} {M : ℕ → ℂ} (hM : HasPres n M) :
    ∃ (Ω : Set ℂ) (B : ℂ → (ℂ → ℂ) → Prop), Ωᶜ.Finite ∧ BranchSys Ω B ∧
      ∀ᶠ s in 𝓝[≠] (0 : ℂ), B s fun t => ∑' m, M m * t ^ m := by
  obtain ⟨J, 𝔇, Pn, Pd, hPd, hdim, halg, hser⟩ := LiftProof.liftHyp n M hM
  have hLoc' := fun j => TrivHyp.locSysHyp_of_locTriv (WKOS.locTrivHyp (𝔇 j))
  choose E₁ hE₁ hB using hLoc'
  set R : ℂ → ℂ := fun z => Pn.eval z / Pd.eval z with hRdef
  set Ω : Set ℂ := {t | t ≠ 0 ∧ Pd.eval t ≠ 0 ∧ ∀ j, t⁻¹ ∉ E₁ j} with hΩ
  have hroots : {t : ℂ | Pd.eval t = 0}.Finite := Polynomial.finite_setOfPred_isRoot hPd
  have hinvfin : ∀ S : Set ℂ, S.Finite → {t : ℂ | t⁻¹ ∈ S}.Finite := fun S hS => by
    refine (hS.image fun w => w⁻¹).subset fun t ht => ⟨t⁻¹, ht, inv_inv t⟩
  have hfin : Ωᶜ.Finite := by
    refine (((finite_singleton (0 : ℂ)).union hroots).union
      (finite_iUnion fun j => hinvfin _ (hE₁ j))).subset ?_
    intro t ht
    simp only [hΩ, mem_compl_iff, mem_ofPred_eq, not_and_or, not_not, not_forall] at ht
    rcases ht with h | h | ⟨j, h⟩
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr (mem_iUnion.2 ⟨j, h⟩)
  have hΩo : IsOpen Ω := by
    have : Ω = (Ωᶜ)ᶜ := (compl_compl Ω).symm
    rw [this]; exact hfin.isClosed.isOpen_compl
  have hR : ∀ z, z ∈ Ω → AnalyticAt ℂ R z := fun z hz =>
    (Polynomial.differentiable Pn).analyticAt z |>.div
      ((Polynomial.differentiable Pd).analyticAt z) hz.2.1
  have hBt : BranchSys Ω (tB 𝔇 R) :=
    tB_branchSys (E := E₁) hB hR hΩo fun t ht => ⟨ht.1, ht.2.2⟩
  refine ⟨Ω, tB 𝔇 R, hfin, hBt, ?_⟩
  have hfar := fun j => bper_σc_far (𝔇 j)
  choose K hK using hfar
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

/-! ### Paths and the logarithm -/

/-- The straight path from `a` to `b`. -/
def linePath (a b : ℂ) : Path a b where
  toFun s := a + ((s : ℝ) : ℂ) * (b - a)
  continuous_toFun := by fun_prop
  source' := by simp
  target' := by simp

theorem linePath_apply (a b : ℂ) (s : I) : linePath a b s = a + ((s : ℝ) : ℂ) * (b - a) := rfl

theorem linePath_mem_ball {a b : ℂ} {ρ : ℝ} (ha : a ∈ ball (0 : ℂ) ρ) (hb : b ∈ ball (0 : ℂ) ρ)
    (s : I) : linePath a b s ∈ ball (0 : ℂ) ρ := by
  have h := (convex_ball (0 : ℂ) ρ) ha hb (sub_nonneg.2 s.2.2) s.2.1 (by ring)
  convert h using 1
  rw [linePath_apply, Complex.real_smul, Complex.real_smul]
  push_cast; ring

theorem linePath_real (x y : ℝ) (s : I) :
    linePath (x : ℂ) (y : ℂ) s = ((x + (s : ℝ) * (y - x) : ℝ) : ℂ) := by
  rw [linePath_apply]; push_cast; ring

/-- Points of a finite set are avoided near `0⁺` on the real line. -/
theorem eventually_real_notMem {T : Set ℂ} (hT : T.Finite) :
    ∀ᶠ x : ℝ in 𝓝[>] 0, (x : ℂ) ∉ T := by
  have h1 : ∀ᶠ s in 𝓝[≠] (0 : ℂ), s ∈ Tᶜ :=
    Incl.eventually_mem_of_finite_compl (by rwa [compl_compl]) 0
  have h2 : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[>] 0) (𝓝[≠] (0 : ℂ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · simpa using (Complex.continuous_ofReal.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with x hx
      exact Complex.ofReal_ne_zero.2 (ne_of_gt hx)
  exact h2.eventually h1

/-- **Continuation of `K (log (1+t))^q`** along a path avoiding `-1` and ending at a point `b`
with `1 + b > 0`: it ends with `K (log(1+t) + 2πi N)^q`. -/
theorem pCont_logpow {a b : ℂ} (δ : Path a b) (hδ : ∀ t, δ t ≠ -1) (ha : 1 + a ∈ slitPlane)
    {r : ℝ} (hr : 0 < r) (hb : 1 + b = (r : ℂ)) (q : ℕ) (K : ℂ) :
    ∃ N : ℤ, PCont δ ((fun z => K * log (1 + z) ^ q : ℂ → ℂ) : GermAt a)
      ((fun z => K * (log (1 + z) + 2 * Real.pi * Complex.I * N) ^ q : ℂ → ℂ) : GermAt b) := by
  set u : ℂ → ℂ := fun z => 1 + z with hu_def
  have hu : ∀ s, AnalyticAt ℂ u (δ s) := fun s => analyticAt_const.add analyticAt_id
  have hne : ∀ s, u (δ s) ≠ 0 := fun s h => hδ s (by simp only [hu_def] at h; linear_combination h)
  have hw : exp (log (1 + a)) = u (δ 0) := by
    rw [δ.source, exp_log (slitPlane_ne_zero ha)]
  obtain ⟨c, hc, hc0, hcexp⟩ := exists_exp_lift δ.continuous hu hne hw
  have hLa : AnalyticAt ℂ (fun z => log (1 + z)) (δ 0) := by
    rw [δ.source]; exact (analyticAt_const.add analyticAt_id).clog ha
  have hexpL : ∀ᶠ z in 𝓝 (δ 0), exp (log (1 + z)) = u z := by
    rw [δ.source]
    have hcz : ContinuousAt (fun z : ℂ => 1 + z) a := by fun_prop
    filter_upwards [hcz.eventually_ne (slitPlane_ne_zero ha)] with z hz
    exact exp_log hz
  obtain ⟨hcont, hstart, -⟩ := cont_log_of_lift δ.continuous hu hne hLa hexpL hc hcexp
    (by rw [hc0, δ.source])
  have h1 : exp (c 1) = exp (log (r : ℂ)) := by
    rw [hcexp 1, exp_log (Complex.ofReal_ne_zero.2 hr.ne')]
    simp only [hu_def, δ.target, hb]
  obtain ⟨N, hN⟩ := Complex.exp_eq_exp_iff_exists_int.1 h1
  refine ⟨N, fun t z => K * logLift u δ c t z ^ q, ⟨fun t => analyticAt_const.mul
    ((hcont.analyticAt t).pow q), fun t => ?_⟩, ?_, ?_⟩
  · filter_upwards [hcont.locally_eq t] with s h
    filter_upwards [h] with z hz
    rw [hz]
  · refine Germ.coe_eq.2 ?_
    have := hstart
    rw [δ.source] at this
    filter_upwards [this] with z hz
    rw [hz]
  · refine Germ.coe_eq.2 ?_
    have hcz : ContinuousAt (fun z : ℂ => 1 + z) b := by fun_prop
    filter_upwards [hcz.eventually_ne
      (by rw [hb]; exact Complex.ofReal_ne_zero.2 hr.ne')] with z hz
    simp only [logLift, hu_def, δ.target]
    rw [hb, hN]
    have e : (1 + z) / (r : ℂ) = (1 + z) * ((r⁻¹ : ℝ) : ℂ) := by push_cast; ring
    rw [e, Complex.log_mul_ofReal _ (inv_pos.2 hr) _ hz, Real.log_inv,
      ← Complex.ofReal_log hr.le]
    push_cast; ring

/-! ### Moving the two branches to the ray `s = -1 - r` -/

theorem one_add_aff_inv {x : ℝ} (hx : 0 < x) :
    1 + (-1 + -1 * (x : ℂ))⁻¹ = ((x / (1 + x) : ℝ) : ℂ) := by
  have h1 : (1 + (x : ℂ)) ≠ 0 := by exact_mod_cast (by linarith : (1 + x : ℝ) ≠ 0)
  have h2 : (-1 + -1 * (x : ℂ)) = -(1 + x) := by ring
  rw [h2]
  push_cast
  field_simp
  ring

/-- **The branches on the ray `s = -1 - r`.**  If `2πi A (log(1+t))^q` is a difference of two
branches of the moment series on the positive ray, then for some integer `N` the germ
`(-1-r)⁻¹ · 2πi A (log(1 + (-1-r)⁻¹) + 2πi N)^q` is a difference of two branches on the ray
`s = -1 - r`. -/
theorem gap_varAff {n q : ℕ} {M : ℕ → ℂ} (hM : HasPres n M) {A : ℂ}
    (hV : VarOf M (gapDelta A q)) : ∃ N : ℤ, VarOfAffD M (-1) (-1) fun r =>
      (-1 + -1 * (r : ℂ))⁻¹ * ((2 * Real.pi * Complex.I * A) *
        (log (1 + (-1 + -1 * (r : ℂ))⁻¹) + 2 * Real.pi * Complex.I * N) ^ q) := by
  obtain ⟨G, ρ, t₀, t₁, γ, γ', F, F', Φ, Φ', hG, ht₀, ht₁, hγ, hγ', h0, h0', h1, h1', hF, hF',
    hF0, hF0', hΦ, hΦ1, hΦ1', hΔ⟩ := hV
  obtain ⟨Ω, B, hfin, hB, hseed⟩ := exists_branchSys hM
  set T : Set ℂ := Ωᶜ ∪ {-1} with hTdef
  have hT : T.Finite := hfin.union (finite_singleton _)
  have hTΩ : ∀ z, z ∉ T → z ∈ Ω := fun z hz => by
    by_contra h; exact hz (Or.inl h)
  have hT1 : ∀ z, z ∉ T → z ≠ -1 := fun z hz h => hz (Or.inr h)
  set K : ℂ := 2 * Real.pi * Complex.I * A with hK
  set Dg : ℂ → ℂ := fun z => K * log (1 + z) ^ q with hDgdef
  have hρ : 0 < ρ := (norm_nonneg _).trans_lt ht₀
  have hGa := chk_analytic hρ hG
  -- a point `t₁'` of the positive ray where the two branches differ by `Dg`
  obtain ⟨u, hu, hsub⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).1 hΔ
  have hu0 : 0 < u := hu
  obtain ⟨t₁', ⟨ht₁'0, ht₁'m⟩, ht₁'T⟩ :=
    (Filter.Eventually.and (Ioo_mem_nhdsGT (lt_min hu0 ht₁) : ∀ᶠ x in 𝓝[>] (0 : ℝ),
      x ∈ Ioo 0 (min u t₁)) (eventually_real_notMem hT)).exists
  have ht₁'u : t₁' < u := ht₁'m.trans_le (min_le_left _ _)
  have ht₁'t : t₁' < t₁ := ht₁'m.trans_le (min_le_right _ _)
  have hslit : ∀ x : ℝ, 0 < x → 1 + (x : ℂ) ∈ slitPlane := fun x hx => by
    have : 1 + (x : ℂ) = ((1 + x : ℝ) : ℂ) := by push_cast; ring
    rw [this]; exact Complex.ofReal_mem_slitPlane.2 (by linarith)
  have hDga : AnalyticAt ℂ Dg (t₁' : ℂ) :=
    analyticAt_const.mul (((analyticAt_const.add analyticAt_id).clog (hslit t₁' ht₁'0)).pow q)
  have hΦt := hΦ t₁' ht₁'0 ht₁'t.le
  have hDg : (fun z => Φ z - Φ' z) =ᶠ[𝓝 (t₁' : ℂ)] Dg := by
    have han : AnalyticAt ℂ (fun z => Φ z - Φ' z - Dg z) (t₁' : ℂ) :=
      (hΦt.1.sub hΦt.2).sub hDga
    have htend : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[≠] t₁') (𝓝[≠] (t₁' : ℂ)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        ((Complex.continuous_ofReal.tendsto t₁').mono_left nhdsWithin_le_nhds) ?_
      filter_upwards [self_mem_nhdsWithin] with x hx
      exact fun h => hx (Complex.ofReal_injective h)
    have hfreq : ∃ᶠ z in 𝓝[≠] (t₁' : ℂ), Φ z - Φ' z - Dg z = 0 := by
      refine htend.frequently (Eventually.frequently ?_)
      have : Ioo 0 u ∈ 𝓝[≠] t₁' := nhdsWithin_le_nhds (Ioo_mem_nhds ht₁'0 ht₁'u)
      filter_upwards [this] with x hx
      have e := hsub hx
      simp only [Set.mem_ofPred_eq] at e
      rw [← e]
      simp only [gapDelta, hDgdef, hK]
      rw [Complex.ofReal_log (by linarith [hx.1])]
      push_cast; ring
    have := han.frequently_zero_iff_eventually_zero.1 hfreq
    filter_upwards [this] with z hz
    linear_combination hz
  -- the base point
  have hsT : ∀ᶠ s in 𝓝[≠] (0 : ℂ), s ∈ Tᶜ :=
    Incl.eventually_mem_of_finite_compl (by rwa [compl_compl]) 0
  have hsmall : ∀ᶠ s in 𝓝[≠] (0 : ℂ), ‖s‖ < min ρ 1 := nhdsWithin_le_nhds
    (continuous_norm.continuousAt.eventually_lt continuousAt_const (by simp [hρ]))
  obtain ⟨s₀, hs₀B, hs₀T, hs₀n⟩ := (hseed.and (hsT.and hsmall)).exists
  have hs₀ρ : ‖s₀‖ < ρ := hs₀n.trans_le (min_le_left _ _)
  have hs₀1 : ‖s₀‖ < 1 := hs₀n.trans_le (min_le_right _ _)
  have hGs : (fun t => ∑' m, M m * t ^ m) =ᶠ[𝓝 s₀] G := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hs₀ρ)] with t ht
    exact (hG t (mem_ball_zero_iff.1 ht)).tsum_eq
  have hBG : B s₀ G := hB.congr hs₀B hGs
  -- the paths to `t₁'`
  have hσ : PCont (linePath s₀ t₀) (G : GermAt s₀) (G : GermAt t₀) :=
    PCont.of_analytic _ fun s => hGa _ (linePath_mem_ball (mem_ball_zero_iff.2 hs₀ρ)
      (mem_ball_zero_iff.2 ht₀) s)
  have hτ : ∀ {f : ℂ → ℂ}, (∀ x : ℝ, 0 < x → x ≤ t₁ → AnalyticAt ℂ f (x : ℂ)) →
      PCont (linePath (t₁ : ℂ) (t₁' : ℂ)) (f : GermAt (t₁ : ℂ)) (f : GermAt (t₁' : ℂ)) := by
    intro f hf
    refine PCont.of_analytic _ fun s => ?_
    rw [linePath_real]
    have hs0 := s.2.1
    have hs1 := s.2.2
    refine hf _ ?_ ?_ <;> nlinarith
  set γp : Path t₀ (t₁ : ℂ) := ⟨⟨γ, hγ⟩, h0, h1⟩
  set γp' : Path t₀ (t₁ : ℂ) := ⟨⟨γ', hγ'⟩, h0', h1'⟩
  have hγp : PCont γp (G : GermAt t₀) (Φ : GermAt (t₁ : ℂ)) :=
    ⟨F, hF, Germ.coe_eq.2 hF0, Germ.coe_eq.2 hΦ1.symm⟩
  have hγp' : PCont γp' (G : GermAt t₀) (Φ' : GermAt (t₁ : ℂ)) :=
    ⟨F', hF', Germ.coe_eq.2 hF0', Germ.coe_eq.2 hΦ1'.symm⟩
  have HP0 := pCont_trans hσ (pCont_trans hγp (hτ fun x hx hx' => (hΦ x hx hx').1))
  have HP0' := pCont_trans hσ (pCont_trans hγp' (hτ fun x hx hx' => (hΦ x hx hx').2))
  obtain ⟨P, hPT, -, HP⟩ := HP0.exists_avoiding hT hs₀T ht₁'T one_pos
  obtain ⟨P', hPT', -, HP'⟩ := HP0'.exists_avoiding hT hs₀T ht₁'T one_pos
  -- the end germs lie in the branch system
  have hBend : ∀ {P : Path s₀ (t₁' : ℂ)} {f : ℂ → ℂ}, (∀ t, P t ∉ T) →
      PCont P (G : GermAt s₀) (f : GermAt (t₁' : ℂ)) → B (t₁' : ℂ) f := by
    intro P f hPT H
    obtain ⟨Fb, hFb, hFb0, hFbB⟩ := hB.exists_continuation P.continuous
      (fun t => hTΩ _ (hPT t)) (by rw [P.source]; exact hGa _ (mem_ball_zero_iff.2 hs₀ρ))
      (by rw [P.source]; exact hBG)
    have H2 : PCont P (G : GermAt s₀) (Fb 1 : GermAt (t₁' : ℂ)) := ⟨Fb, hFb, by rw [hFb0], rfl⟩
    have hu := H.unique H2
    have hb := hFbB 1
    rw [P.target] at hb
    exact hB.congr hb (Germ.coe_eq.1 hu.symm)
  -- the target point `p = (-1 - t₂)⁻¹` and the path `δ` from `t₁'` to `p`
  have hTr : {r : ℝ | (-1 + -1 * (r : ℂ))⁻¹ ∈ T}.Finite := by
    refine hT.preimage fun r _ r' _ e => ?_
    have e1 := inv_injective e
    have : (r : ℂ) = r' := by linear_combination -e1
    exact_mod_cast this
  obtain ⟨t₂, ⟨ht₂0, -⟩, ht₂T⟩ := ((Ioo_infinite (zero_lt_one' ℝ)).sdiff hTr).nonempty
  set p : ℂ := (-1 + -1 * (t₂ : ℂ))⁻¹ with hp
  have hpT : p ∉ T := ht₂T
  obtain ⟨δ, -, hδT⟩ := exists_path_near_avoiding (linePath (t₁' : ℂ) p) hT ht₁'T hpT one_pos
  have hcontB : ∀ {f : ℂ → ℂ}, B (t₁' : ℂ) f → AnalyticAt ℂ f (t₁' : ℂ) →
      ∃ f₂ : ℂ → ℂ, PCont δ (f : GermAt (t₁' : ℂ)) (f₂ : GermAt p) := by
    intro f hf hfa
    obtain ⟨Fd, hFd, hFd0, -⟩ := hB.exists_continuation δ.continuous
      (fun t => hTΩ _ (hδT t)) (by rw [δ.source]; exact hfa) (by rw [δ.source]; exact hf)
    exact ⟨Fd 1, Fd, hFd, by rw [hFd0], rfl⟩
  obtain ⟨Φ₂, HΦ₂⟩ := hcontB (hBend hPT HP) hΦt.1
  obtain ⟨Φ₂', HΦ₂'⟩ := hcontB (hBend hPT' HP') hΦt.2
  -- the continuation of `Dg` along `δ`
  obtain ⟨N, HD⟩ := pCont_logpow δ (fun t => hT1 _ (hδT t)) (hslit t₁' ht₁'0)
    (div_pos ht₂0 (by linarith : (0 : ℝ) < 1 + t₂)) (one_add_aff_inv ht₂0) q K
  have Hdiff : PCont δ (Dg : GermAt (t₁' : ℂ)) ((fun z => Φ₂ z - Φ₂' z : ℂ → ℂ) : GermAt p) := by
    have H := HΦ₂.add (HΦ₂'.smul (-1))
    have e1 : (Dg : GermAt (t₁' : ℂ)) = (Φ : GermAt (t₁' : ℂ)) + (-1 : ℂ) • (Φ' : GermAt (t₁' : ℂ)) := by
      rw [← Germ.coe_eq.2 hDg]
      exact Germ.coe_eq.2 (Eventually.of_forall fun z => by simp [sub_eq_add_neg])
    have e2 : ((fun z => Φ₂ z - Φ₂' z : ℂ → ℂ) : GermAt p) =
        (Φ₂ : GermAt p) + (-1 : ℂ) • (Φ₂' : GermAt p) :=
      Germ.coe_eq.2 (Eventually.of_forall fun z => by simp [sub_eq_add_neg])
    rw [e1, e2]; exact H
  have hDeq := Hdiff.unique HD
  -- the full paths
  obtain ⟨Fh, hFh, hFh0, hFh1⟩ := pCont_trans HP HΦ₂
  obtain ⟨Fh', hFh', hFh0', hFh1'⟩ := pCont_trans HP' HΦ₂'
  have havoid : ∀ {Q : Path s₀ (t₁' : ℂ)}, (∀ t, Q t ∉ T) → ∀ τ, (Q.trans δ) τ ∉ T := by
    intro Q hQ τ h
    have hm : (Q.trans δ) τ ∈ range (Q.trans δ) := mem_range_self τ
    rw [Path.trans_range] at hm
    rcases hm with ⟨t, ht⟩ | ⟨t, ht⟩
    · exact hQ t (ht ▸ h)
    · exact hδT t (ht ▸ h)
  refine ⟨N, G, ρ, s₀, t₂, P.trans δ, P'.trans δ, Fh, Fh',
    fun z => K * (log (1 + z) + 2 * Real.pi * Complex.I * N) ^ q, hG, hs₀ρ, ?_, ht₂0,
    (P.trans δ).continuous, (P'.trans δ).continuous, (P.trans δ).source, (P'.trans δ).source,
    (P.trans δ).target, (P'.trans δ).target, fun τ h => ?_, fun τ h => ?_, hFh, hFh',
    Germ.coe_eq.1 hFh0, Germ.coe_eq.1 hFh0', fun x hx _ => ?_, ?_, Eventually.of_forall
    fun r => rfl⟩
  · simpa using hs₀1
  · exact hT1 _ (havoid hPT τ) (by linear_combination -h)
  · exact hT1 _ (havoid hPT' τ) (by linear_combination -h)
  · have hx1 : (1 + (x : ℂ)) ≠ 0 := by exact_mod_cast (by linarith : (1 + x : ℝ) ≠ 0)
    refine ⟨by intro h; exact hx1 (by linear_combination -h), ?_⟩
    refine analyticAt_const.mul ((((analyticAt_const.add analyticAt_id).clog ?_).add
      analyticAt_const).pow q)
    show 1 + (-1 + -1 * (x : ℂ))⁻¹ ∈ slitPlane
    rw [one_add_aff_inv hx]
    exact Complex.ofReal_mem_slitPlane.2 (div_pos hx (by linarith))
  · have := (Germ.coe_eq.1 hDeq).symm
    filter_upwards [this, Germ.coe_eq.1 hFh1, Germ.coe_eq.1 hFh1'] with z a b c
    rw [b, c, a]

end SemialgMoments.ArithVar.VarN

namespace SemialgMoments.ArithVar

open VarN

theorem gap_base_ne {r : ℝ} (hr : 0 < r) (N : ℤ) :
    ((Real.log r : ℝ) : ℂ) - ((Real.log (1 + r) : ℝ) : ℂ) + 2 * Real.pi * Complex.I * N ≠ 0 := by
  intro h
  have h' := congrArg Complex.re h
  simp at h'
  have := Real.log_lt_log hr (by linarith : r < 1 + r)
  linarith

/-- **Proposition `gap`, lower bound.**  If `Δ_q = 2πi A (log(1+t))^q` with `A ≠ 0` belongs to
`𝒱_n`, then `q + 1 ≤ n` and `A ∈ 𝒮_{n-1-q}`. -/
theorem gap_lower_full {n q : ℕ} {A : ℂ} (hA : A ≠ 0) (h : InV n (gapDelta A q)) :
    q + 1 ≤ n ∧ A ∈ saSpan (n - 1 - q) := by
  obtain ⟨M, hM, hV⟩ := h
  obtain ⟨N, hV'⟩ := gap_varAff hM hV
  have hq : (-1 : ℂ) ∈ Problem26.KZ.Qbar := neg_mem (one_mem _)
  have h2 := varInclusion_affD hM hq hq (by norm_num) hV'
  have heq : ∀ᶠ r : ℝ in 𝓝[>] 0, (-1 + -1 * (r : ℂ))⁻¹ * ((2 * Real.pi * Complex.I * A) *
      (log (1 + (-1 + -1 * (r : ℂ))⁻¹) + 2 * Real.pi * Complex.I * N) ^ q) =
      2 * Real.pi * Complex.I * gapGerm A (2 * Real.pi * Complex.I * N) q r := by
    filter_upwards [self_mem_nhdsWithin] with r hr
    have hr0 : (0 : ℝ) < r := hr
    have e1 : (-1 + -1 * (r : ℂ)) = -((1 + r : ℝ) : ℂ) := by push_cast; ring
    rw [one_add_aff_inv hr0, ← Complex.ofReal_log (div_pos hr0 (by linarith)).le,
      Real.log_div hr0.ne' (by linarith), e1, inv_neg]
    simp only [gapGerm]
    push_cast; ring
  have hne : ∀ r : ℝ, 0 < r → gapGerm A (2 * Real.pi * Complex.I * N) q r ≠ 0 := fun r hr => by
    simp only [gapGerm]
    refine mul_ne_zero (mul_ne_zero (neg_ne_zero.2 (inv_ne_zero ?_)) hA)
      (pow_ne_zero _ (gap_base_ne hr N))
    exact_mod_cast (by linarith : (1 + r : ℝ) ≠ 0)
  have h2pi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  cases n with
  | zero =>
    exfalso
    obtain ⟨r, ⟨hr1, hr2⟩, hr⟩ := ((h2.and heq).and self_mem_nhdsWithin).exists
    simp only at hr1
    rw [hr2] at hr1
    exact hne r hr (by simpa [h2pi] using hr1)
  | succ n =>
    obtain ⟨P, hP, hPe⟩ := h2
    have hg : InI n (gapGerm A (2 * Real.pi * Complex.I * N) q) := by
      refine hP.congr ?_
      filter_upwards [hPe, heq] with r h1 h2'
      rw [h2'] at h1
      exact mul_left_cancel₀ h2pi h1
    exact gap_lower_uncond hA (by omega) (by simpa using hg)

/-- **Proposition `gap`** (both directions): for `A ≠ 0` of level `ℓ` (`A ∈ 𝒮_ℓ`), the germ
`Δ_q` lies in `𝒱_n` exactly when some `ℓ' ≤ n - 1 - q` has `A ∈ 𝒮_{ℓ'}`, i.e. `n ≥ q + 1 + ℓ(A)`. -/
theorem gap_iff {n q : ℕ} {A : ℂ} (hA : A ≠ 0) :
    InV n (gapDelta A q) ↔ ∃ ℓ, A ∈ saSpan ℓ ∧ q + 1 + ℓ ≤ n := by
  constructor
  · intro h
    obtain ⟨h1, h2⟩ := gap_lower_full hA h
    exact ⟨n - 1 - q, h2, by omega⟩
  · rintro ⟨ℓ, hℓ, hn⟩
    exact gap_upper hℓ hn

end SemialgMoments.ArithVar
