module

public import SemialgMoments.Families.ThmDAux
public import SemialgMoments.Families.Idem
public import SemialgMoments.Families.CoreMProof
public import SemialgMoments.Families.MG1Input
public import SemialgMoments.New.HankelCongruence
public import SemialgMoments.New.BridgeTwo

/-!
# Theorem D: the branch representation

Let `G` be the moment series of a presentation with algebraic moments, `x` its germ at a real
base point `τ` in the Nilsson ring, `V` the span of its continuations and `W` the span of the
differences `γG - G`.

* `opApp_rad_rat` (D1): if `γZ - Z ∈ rad V` for all `γ` then `L_{rad V} Z` is rational.
* `act_mem_NR` (D2): a rational combination of continuations of `G` lies in the Nilsson ring.
* `core_rat` (D3): the analytic and arithmetic core of the proof (Theorem B, uniqueness of
  expansions, the Hankel congruence lemma).
* `W_le_rad`: `W ⊆ rad V`, given the inputs of Lemma lattice (`LatticeIn`).
* `thmD`: **Theorem D**: `W ≠ V` and every invariant proper subspace of `V` lies in `W`.
-/

@[expose] public section
noncomputable section

open Filter Topology Set Metric Complex Polynomial Finset
open scoped Classical

namespace SemialgMoments.ThmE.Analytic

open SemialgMoments.Monodromy SemialgMoments.DiffWr SemialgMoments.ArithVar
  SemialgMoments.RatRec SemialgMoments.HankelCongr Problem26

variable {S : Set ℂ} (hS : S.Finite) {τ : ℝ}

local notation "FNτ" => FN (t₀ := (τ : ℂ)) hS
local notation "NRτ" => NR (τ : ℂ) hS
local notation "ιN" => algebraMap NRτ FNτ
local notation "alg" => algebraMap ℂ[X] (RatFunc ℂ)

instance charZero_FN : CharZero FNτ :=
  charZero_of_injective_algebraMap (algebraMap ℂ FNτ).injective

theorem opApp_sub' {k K F : Type*} [Field k] [Field K] [Field F] [Algebra k F] (D : DF k F)
    (ι : K →+* F) (P : K[X]) (y z : F) : opApp D ι P (y - z) = opApp D ι P y - opApp D ι P z := by
  have := opApp_add D ι P (y - z) z
  rw [sub_add_cancel] at this
  rw [this, add_sub_cancel_right]

/-! ### D1: the operator of the radical applied to an invariant-mod-radical element -/

theorem opApp_rad_rat (ht₀ : (τ : ℂ) ∉ S) (V : Submodule ℂ FNτ) [FiniteDimensional ℂ V]
    (hV : Inv (Γ := Γ S (τ : ℂ)) V V) (Z : FNτ)
    (hZ : ∀ γ : Γ S (τ : ℂ), γ • Z - Z ∈ rad (Γ := Γ S (τ : ℂ)) V) :
    opApp (dfN hS (τ := τ)) (ψ hS (τ := τ))
      (LU (actHyp hS ht₀) (rad (Γ := Γ S (τ : ℂ)) V) (rad_inv hV)) Z ∈ Set.range (ψ hS (τ := τ)) := by
  set H := actHyp hS ht₀
  set L := LU H (rad (Γ := Γ S (τ : ℂ)) V) (rad_inv hV)
  refine H.fixed _ fun γ => ?_
  rw [smul_opApp H]
  have hk : γ • Z - Z ∈ kerOp (dfN hS (τ := τ)) (ψ hS (τ := τ)) L := by rw [LU_ker]; exact hZ γ
  have h0 : opApp (dfN hS (τ := τ)) (ψ hS (τ := τ)) L (γ • Z - Z) = 0 := hk
  rw [opApp_sub'] at h0
  exact sub_eq_zero.1 h0

/-! ### D2: rational combinations of continuations -/

theorem act_mem_NR (ht₀ : (τ : ℂ) ∉ S) (x : NRτ) (a : MonoidAlgebra ℚ (Γ S (τ : ℂ))) :
    ∃ (y : Γ S (τ : ℂ) → NRτ) (ℓ : Γ S (τ : ℂ) → Loop S (τ : ℂ)),
      (∀ g, Realises hS g (ℓ g)) ∧ (∀ g, g • ιN x = ιN (y g)) ∧
      act FNτ (Γ S (τ : ℂ)) a (ιN x) =
        ιN (∑ g ∈ a.coeff.support, polyN hS (Polynomial.C ((a.coeff g : ℚ) : ℂ)) * y g) ∧
      aug (Γ S (τ : ℂ)) a = ∑ g ∈ a.coeff.support, a.coeff g := by
  have hex : ∀ g : Γ S (τ : ℂ), ∃ ℓ : Loop S (τ : ℂ), Realises hS g ℓ :=
    fun g => exists_realises hS ht₀ g
  choose ℓ hℓ using hex
  have hy : ∀ g : Γ S (τ : ℂ), ∃ y : NRτ, g • ιN x = ιN y := fun g =>
    let ⟨y, hy, _⟩ := hℓ g x; ⟨y, hy⟩
  choose y hy using hy
  refine ⟨y, ℓ, hℓ, hy, ?_, ?_⟩
  · rw [act, MonoidAlgebra.lift_apply, Finsupp.sum, LinearMap.sum_apply, map_sum]
    refine sum_congr rfl fun g _ => ?_
    rw [LinearMap.smul_apply]
    show (a.coeff g) • (g • ιN x) = _
    rw [hy g, map_mul, Rat.smul_def]
    congr 1
    rw [← algebraMap_FN, map_ratCast]
  · rw [aug, MonoidAlgebra.lift_apply, Finsupp.sum]
    refine sum_congr rfl fun g _ => ?_
    simp

/-! ### D3: the analytic and arithmetic core -/

theorem opsT_sub' {A B : ℂ → ℂ} (hA : AnalyticAt ℂ A 0) (hB : AnalyticAt ℂ B 0) (m : ℕ) :
    opsT m (fun w => A w - B w) = opsT m A - opsT m B := by
  unfold opsT
  rw [iteratedDeriv_fun_sub hA.contDiffAt hB.contDiffAt, sub_div]

theorem piP_of_piSub {n : ℕ} {c : ℂ} (h : c ∈ piSub (n + 1) 0) : piP c := by
  rcases mem_piSub_iff.1 h with h0 | ⟨-, a, ha, hc⟩
  · exact ⟨0, zero_mem _, by simp [h0]⟩
  · exact ⟨a, saSpan_le_periodRing _ ha, hc⟩

theorem opsGood_iter {Sb : Submodule KZ.Qbar ℂ} {f : ℂ → ℂ} (hf : OpsGood Sb f) (k : ℕ) :
    OpsGood Sb (iteratedDeriv k f) := by
  rw [iteratedDeriv_eq_iterate]
  induction k with
  | zero => exact hf
  | succ k ih => rw [Function.iterate_succ_apply']; exact ih.deriv

theorem analyticAt_fsum {ι : Type*} (s : Finset ι) {f : ι → ℂ → ℂ} {w : ℂ}
    (h : ∀ i ∈ s, AnalyticAt ℂ (f i) w) : AnalyticAt ℂ (fun z => ∑ i ∈ s, f i z) w := by
  have := Finset.analyticAt_sum s h
  convert this using 1
  funext z; simp [Finset.sum_apply]

theorem slitDisc_mono {R R' : ℝ} (h : R ≤ R') : slitDisc R ⊆ slitDisc R' :=
  fun _ hz => ⟨hz.1, ball_subset_ball h hz.2⟩

/-- **The core of the proof of Theorem D**: the congruence modulo `πP`. -/
theorem core_cong (h0S : (0 : ℂ) ∈ S) (hτ0 : 0 < τ) (hray : RayFree S τ) {q : ℕ} {M : ℕ → ℂ}
    (hM : HasPres (q + 1) M) (halg : ∀ m, M m ∈ KZ.Qbar) {ρ : ℝ} (hτρ : τ < ρ)
    (hg : PSEval.AbsConv (PowerSeries.mk M) ρ) (x : NRτ)
    (hx : rep (x : O S (τ : ℂ)) =ᶠ[𝓝 (τ : ℂ)] PSEval.eval (PowerSeries.mk M))
    (s : Finset (Γ S (τ : ℂ))) (c : Γ S (τ : ℂ) → ℚ) (hc1 : ∑ g ∈ s, c g = 1)
    (y : Γ S (τ : ℂ) → NRτ) (ℓ : Γ S (τ : ℂ) → Loop S (τ : ℂ))
    (hℓ : ∀ g, Realises hS g (ℓ g)) (hy : ∀ g, g • ιN x = ιN (y g))
    (N : ℕ) (pp : ℕ → ℂ[X]) (hpp : ∀ k, QPoly (pp k)) (Q2 P2 : ℂ[X]) (hQ2 : Q2 ≠ 0)
    (hrel : polyN hS Q2 * ∑ k ∈ range (N + 1), polyN hS (pp k) *
      dN hS k (∑ g ∈ s, polyN hS (Polynomial.C ((c g : ℚ) : ℂ)) * y g) = polyN hS P2) :
    ∃ (m0 : ℕ) (Q2' : ℂ[X]), Q2'.eval 0 ≠ 0 ∧ Q2 = X ^ m0 * Q2' ∧ ∀ m,
      piP (opsT m (fun w => P2.eval w / Q2'.eval w) - opsT m (fun w => w ^ m0 *
        ∑ k ∈ range (N + 1), (pp k).eval w *
          iteratedDeriv k (PSEval.eval (PowerSeries.mk M)) w)) := by
  set Gf : ℂ → ℂ := PSEval.eval (PowerSeries.mk M) with hGfdef
  have hρ0 : 0 < ρ := lt_trans hτ0 hτρ
  have hGsum : ∀ t : ℂ, ‖t‖ < ρ → HasSum (fun m => M m * t ^ m) (Gf t) := fun t ht => by
    simpa using PSEval.hasSum_eval hg ht.le
  have hGan : AnalyticOnNhd ℂ Gf (ball 0 ρ) := analyticOnNhd_of_hasSum hGsum
  -- the germ `H = ∑ p_k ∂^k G` has algebraic Taylor coefficients
  set Hf : ℂ → ℂ := fun w => ∑ k ∈ range (N + 1), (pp k).eval w * iteratedDeriv k Gf w with hHf
  have hGgood : OpsGood opsQ Gf := by
    have h := opsT_of_hasSum (f := Gf) (b := M)
      (by filter_upwards [ball_mem_nhds (0 : ℂ) hρ0] with z hz
          exact hGsum z (mem_ball_zero_iff.1 hz))
    exact ⟨h.1, fun m => by rw [h.2 m]; exact mem_opsQ.2 (halg m)⟩
  have hHgood : OpsGood opsQ Hf :=
    (OpsGood.sum (range (N + 1)) _ fun k _ => (opsGood_poly _ (hpp k)).mul
      (opsGood_iter hGgood k)).congr (Eventually.of_forall fun w => rfl)
  have hHan : AnalyticOnNhd ℂ Hf (ball 0 ρ) := by
    intro w hw
    have : AnalyticAt ℂ (fun w => ∑ k ∈ range (N + 1), (pp k).eval w * iteratedDeriv k Gf w) w :=
      analyticAt_fsum _ fun k _ => ((pp k).differentiable.analyticAt w).mul (by
        rw [iteratedDeriv_eq_iterate]; exact hGan.iterated_deriv k w hw)
    exact this
  -- ray representatives of the continuations
  have hc : ∀ g, ∃ cg : ℝ, ∀ t₁ : ℝ, 0 < t₁ → t₁ ≤ τ → t₁ < Real.exp cg →
      ∃ Φ : ℂ → ℂ, AnalyticOnNhd ℂ Φ (slitDisc (Real.exp cg)) ∧
        RayRep t₁ ((y g : NRτ) : O S (τ : ℂ)) Φ :=
    fun g => exists_ray hS hray h0S (y g)
  choose cf hcf using hc
  obtain ⟨R, hR0, hRle⟩ := exists_pos_le (fun g : s => Real.exp (cf g))
    (fun _ => Real.exp_pos _)
  set R1 := min (min τ R) ρ with hR1def
  have hR1 : 0 < R1 := lt_min (lt_min hτ0 hR0) hρ0
  set t₁ := R1 / 2 with ht₁def
  have h1 : 0 < t₁ := by positivity
  have h2 : t₁ ≤ τ := by
    have : R1 ≤ τ := le_trans (min_le_left _ _) (min_le_left _ _)
    linarith
  have ht₁R : t₁ < R := by
    have : R1 ≤ R := le_trans (min_le_left _ _) (min_le_right _ _)
    linarith
  have hex : ∀ g ∈ s, ∃ Φ : ℂ → ℂ, AnalyticOnNhd ℂ Φ (slitDisc R) ∧
      RayRep t₁ ((y g : NRτ) : O S (τ : ℂ)) Φ := by
    intro g hg
    have hle : R ≤ Real.exp (cf g) := hRle ⟨g, hg⟩
    obtain ⟨Φ, hΦ, hΦr⟩ := hcf g t₁ h1 h2 (lt_of_lt_of_le ht₁R hle)
    exact ⟨Φ, hΦ.mono (slitDisc_mono hle), hΦr⟩
  choose! Φ hΦan hΦrep using hex
  set ΦZ : ℂ → ℂ := fun w => ∑ g ∈ s, ((c g : ℚ) : ℂ) * Φ g w with hΦZ
  -- the ray representative of `Z`
  have hZrep : RayRep t₁ ((∑ g ∈ s, polyN hS (Polynomial.C ((c g : ℚ) : ℂ)) * y g : NRτ) :
      O S (τ : ℂ)) ΦZ := by
    have key : ∀ s' ⊆ s, RayRep t₁ ((∑ g ∈ s', polyN hS (Polynomial.C ((c g : ℚ) : ℂ)) * y g :
        NRτ) : O S (τ : ℂ)) (fun w => ∑ g ∈ s', ((c g : ℚ) : ℂ) * Φ g w) := by
      intro s'
      induction s' using Finset.induction_on with
      | empty => intro _; simpa using rayRep_zero hS hray h1 h2
      | insert a s' ha ih =>
        intro hs
        rw [sum_insert ha]
        have e1 : ((polyN hS (Polynomial.C ((c a : ℚ) : ℂ)) * y a +
            ∑ g ∈ s', polyN hS (Polynomial.C ((c g : ℚ) : ℂ)) * y g : NRτ) : O S (τ : ℂ)) =
            polyO (Polynomial.C ((c a : ℚ) : ℂ)) * ((y a : NRτ) : O S (τ : ℂ)) +
            ((∑ g ∈ s', polyN hS (Polynomial.C ((c g : ℚ) : ℂ)) * y g : NRτ) : O S (τ : ℂ)) := rfl
        rw [e1]
        refine (((rayRep_polyO hray h1 h2 _).mul hray h1 h2
          (hΦrep a (hs (mem_insert_self _ _)))).add hray h1 h2
          (ih ((Finset.subset_insert _ _).trans hs))).of_eq fun w => ?_
        simp [sum_insert ha]
    exact key s le_rfl
  -- the relation down the ray
  have hrelRay : (fun w => Q2.eval w * ∑ k ∈ range (N + 1), (pp k).eval w * iteratedDeriv k ΦZ w)
      =ᶠ[𝓝 (t₁ : ℂ)] fun w => P2.eval w := by
    have hA := (rayRep_polyO hray h1 h2 Q2).mul hray h1 h2
      (rayRep_sumPoly hS hray h1 h2 (N + 1) pp _ hZrep)
    have e : polyO (S := S) (t₀ := (τ : ℂ)) Q2 * ((∑ k ∈ range (N + 1), polyN hS (pp k) *
        dN hS k (∑ g ∈ s, polyN hS (Polynomial.C ((c g : ℚ) : ℂ)) * y g) : NRτ) : O S (τ : ℂ)) =
        polyO P2 := congrArg Subtype.val hrel
    rw [e] at hA
    exact RayRep.unique hray h1 h2 hA (rayRep_polyO hray h1 h2 P2)
  -- the identity on a half disc
  set D : Set ℂ := {w | 0 < w.re} ∩ ball 0 R1 with hD
  have hDopen : IsOpen D := (isOpen_lt continuous_const continuous_re).inter isOpen_ball
  have hDconv : Convex ℝ D := (convex_halfSpace_re_gt 0).inter (convex_ball 0 R1)
  have hDsub : D ⊆ slitDisc R := fun w hw =>
    ⟨Or.inl hw.1, ball_subset_ball (le_trans (min_le_left _ _) (min_le_right _ _)) hw.2⟩
  have hDρ : D ⊆ ball 0 ρ := fun w hw => ball_subset_ball (min_le_right _ _) hw.2
  have ht₁D : (t₁ : ℂ) ∈ D := ⟨by simp [h1], by
    rw [mem_ball_zero_iff, norm_real, Real.norm_of_nonneg h1.le]; linarith⟩
  have hΦZan : AnalyticOnNhd ℂ ΦZ D := fun w hw =>
    analyticAt_fsum _ fun g hg => analyticAt_const.mul (hΦan g hg w (hDsub hw))
  have hident : ∀ w ∈ D, Q2.eval w * ∑ k ∈ range (N + 1), (pp k).eval w * iteratedDeriv k ΦZ w =
      P2.eval w := by
    have hL : AnalyticOnNhd ℂ (fun w => Q2.eval w * ∑ k ∈ range (N + 1),
        (pp k).eval w * iteratedDeriv k ΦZ w) D := fun w hw =>
      (Q2.differentiable.analyticAt w).mul (analyticAt_fsum _ fun k _ =>
        ((pp k).differentiable.analyticAt w).mul (by
          rw [iteratedDeriv_eq_iterate]; exact hΦZan.iterated_deriv k w hw))
    have hR : AnalyticOnNhd ℂ (fun w => P2.eval w) D := fun w _ => P2.differentiable.analyticAt w
    exact hL.eqOn_of_preconnected_of_eventuallyEq hR hDconv.isPreconnected ht₁D hrelRay
  -- Theorem B for each branch difference
  set W := piSub (q + 1) with hW
  set T : Γ S (τ : ℂ) → ℝ → ℂ := fun g t => ∑ i : Fin (N + 1),
    (pp i).eval (t : ℂ) / (1 : ℂ[X]).eval (t : ℂ) * iteratedDeriv i (fun t : ℝ => Φ g t - Gf t) t
    with hT
  have hTin : ∀ g ∈ s, CoeffIn W (T g) := by
    intro g hg
    have hvar := varOf_ray hS hray hτ0 hGsum hτρ x hx (hℓ g) (y g) (hy g) h1 h2 ht₁R
      (hΦan g hg) (hΦrep g hg)
    obtain ⟨e, k₀, J, G, hconv, hcoef⟩ := thmB_diffOp_uncond ⟨M, hM, hvar⟩ N
      (fun i => pp i) (fun _ => 1) (fun i k => hpp i k) (fun _ k => QPoly.one k)
      (fun _ => one_ne_zero)
    exact ⟨e, k₀, J, G, hconv, fun k j hj => mem_piSub_iff.2 (hcoef k j hj)⟩
  -- the factor of `t` in the denominator
  obtain ⟨Q2', hQ2eq, hndvd⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd Q2 hQ2 0
  have hQ2'0 : Q2'.eval 0 ≠ 0 := fun h => hndvd (dvd_iff_isRoot.2 h)
  simp only [map_zero, sub_zero] at hQ2eq
  set m0 := Q2.rootMultiplicity 0
  set TZ : ℝ → ℂ := fun t => ((t ^ (m0 : ℤ) : ℝ) : ℂ) * ∑ g ∈ s, ((c g : ℚ) : ℂ) * T g t with hTZ
  have hTZin : CoeffIn W TZ := by
    have := CoeffIn.sum s (fun g t => ((c g : ℚ) : ℂ) * T g t) fun g hg =>
      (hTin g hg).mul_good (φ := fun _ => ((c g : ℚ) : ℂ))
        (opsGood_const (mem_opsQ.2 (by simpa using (algebraMap ℚ KZ.Qbar (c g)).2)))
    exact this.mul_zpow (m0 : ℤ)
  set f : ℂ → ℂ := fun w => P2.eval w / Q2'.eval w - w ^ m0 * Hf w with hf
  have hfan : AnalyticAt ℂ f 0 :=
    ((P2.differentiable.analyticAt 0).div (Q2'.differentiable.analyticAt 0) hQ2'0).sub
      ((analyticAt_id.pow _).mul (hHan 0 (mem_ball_self hρ0)))
  -- the expansion agrees with `f`
  have heq : ∀ᶠ t in 𝓝[>] (0 : ℝ), TZ t = f t := by
    have hQ'ev : ∀ᶠ t : ℝ in 𝓝 0, Q2'.eval (t : ℂ) ≠ 0 :=
      (continuous_ofReal.tendsto 0).eventually
        (by simpa using (Q2'.continuous.continuousAt (x := (0 : ℂ))).eventually_ne hQ2'0)
    have hsmall : ∀ᶠ t : ℝ in 𝓝[>] 0, t < R1 := by
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hR1)] with t ht; exact ht
    filter_upwards [hsmall, self_mem_nhdsWithin, nhdsWithin_le_nhds hQ'ev] with t ht ht0 hQt
    have ht0 : (0 : ℝ) < t := ht0
    have htD : (t : ℂ) ∈ D := ⟨by simp [ht0], by
      rw [mem_ball_zero_iff, norm_real, Real.norm_of_nonneg ht0.le]; exact ht⟩
    have hQ2t : Q2.eval (t : ℂ) ≠ 0 := by
      rw [hQ2eq, eval_mul, eval_pow, eval_X]
      exact mul_ne_zero (pow_ne_zero _ (by exact_mod_cast ht0.ne')) hQt
    -- real and complex derivatives
    have hder : ∀ g ∈ s, ∀ i : ℕ, iteratedDeriv i (fun t : ℝ => Φ g t - Gf t) t =
        iteratedDeriv i (Φ g) t - iteratedDeriv i Gf t := by
      intro g hg i
      have han : AnalyticOnNhd ℂ (fun w => Φ g w - Gf w) D := fun w hw =>
        (hΦan g hg w (hDsub hw)).sub (hGan w (hDρ hw))
      rw [iteratedDeriv_ofReal hDopen i han htD]
      exact iteratedDeriv_fun_sub (hΦan g hg _ (hDsub htD)).contDiffAt
        (hGan _ (hDρ htD)).contDiffAt
    have hZder : ∀ i : ℕ, iteratedDeriv i ΦZ t = ∑ g ∈ s, ((c g : ℚ) : ℂ) * iteratedDeriv i (Φ g) t := by
      intro i
      rw [hΦZ, iteratedDeriv_fun_sum (f := fun g w => ((c g : ℚ) : ℂ) * Φ g w)
        (fun g hg => (show AnalyticAt ℂ (fun w => ((c g : ℚ) : ℂ) * Φ g w) (t : ℂ) from
          analyticAt_const.mul (hΦan g hg _ (hDsub htD))).contDiffAt)]
      refine sum_congr rfl fun g hg => ?_
      exact iteratedDeriv_const_mul _ (hΦan g hg _ (hDsub htD)).contDiffAt
    have hsumT : ∑ g ∈ s, ((c g : ℚ) : ℂ) * T g t =
        ∑ k ∈ range (N + 1), (pp k).eval (t : ℂ) * iteratedDeriv k ΦZ t - Hf t := by
      simp only [hT, eval_one, div_one, hHf]
      rw [← Fin.sum_univ_eq_sum_range (fun k => (pp k).eval (t : ℂ) * iteratedDeriv k ΦZ t),
        ← Fin.sum_univ_eq_sum_range (fun k => (pp k).eval (t : ℂ) * iteratedDeriv k Gf t),
        ← sum_sub_distrib]
      simp_rw [mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun i _ => ?_
      rw [hZder]
      have hc1' : ∑ g ∈ s, ((c g : ℚ) : ℂ) = 1 := by exact_mod_cast hc1
      calc ∑ g ∈ s, ((c g : ℚ) : ℂ) * ((pp i).eval (t : ℂ) *
            iteratedDeriv i (fun t : ℝ => Φ g t - Gf t) t)
          = ∑ g ∈ s, (((c g : ℚ) : ℂ) * ((pp i).eval (t : ℂ) * iteratedDeriv i (Φ g) t) -
              ((c g : ℚ) : ℂ) * ((pp i).eval (t : ℂ) * iteratedDeriv i Gf t)) :=
            sum_congr rfl fun g hg => by rw [hder g hg]; ring
        _ = _ := by
            rw [sum_sub_distrib, ← sum_mul, hc1', one_mul, mul_sum]
            congr 1
            refine sum_congr rfl fun g _ => by ring
    have hX : ∑ k ∈ range (N + 1), (pp k).eval (t : ℂ) * iteratedDeriv k ΦZ t =
        P2.eval (t : ℂ) / Q2.eval (t : ℂ) := by
      rw [eq_div_iff hQ2t, mul_comm]; exact hident _ htD
    simp only [hTZ, hf]
    rw [hsumT, hX, hQ2eq, eval_mul, eval_pow, eval_X]
    have htne : (t : ℂ) ≠ 0 := by exact_mod_cast ht0.ne'
    rw [zpow_natCast, ofReal_pow]
    field_simp
  have hcoef : ∀ m, piP (opsT m f) := fun m => piP_of_piSub (coeffIn_taylor hTZin hfan heq m)
  have hygood : OpsGood opsQ (fun w => w ^ m0 * Hf w) := (opsGood_pow m0).mul hHgood
  have hran : AnalyticAt ℂ (fun w => P2.eval w / Q2'.eval w) 0 :=
    (P2.differentiable.analyticAt 0).div (Q2'.differentiable.analyticAt 0) hQ2'0
  refine ⟨m0, Q2', hQ2'0, hQ2eq, fun m => ?_⟩
  have := hcoef m
  rwa [hf, opsT_sub' hran hygood.1] at this

/-- **The core of the proof of Theorem D.** -/
theorem core_rat (h0S : (0 : ℂ) ∈ S) (hτ0 : 0 < τ) (hray : RayFree S τ) {q : ℕ} {M : ℕ → ℂ}
    (hM : HasPres (q + 1) M) (halg : ∀ m, M m ∈ KZ.Qbar) {ρ : ℝ} (hτρ : τ < ρ)
    (hg : PSEval.AbsConv (PowerSeries.mk M) ρ) (x : NRτ)
    (hx : rep (x : O S (τ : ℂ)) =ᶠ[𝓝 (τ : ℂ)] PSEval.eval (PowerSeries.mk M))
    (s : Finset (Γ S (τ : ℂ))) (c : Γ S (τ : ℂ) → ℚ) (hc1 : ∑ g ∈ s, c g = 1)
    (y : Γ S (τ : ℂ) → NRτ) (ℓ : Γ S (τ : ℂ) → Loop S (τ : ℂ))
    (hℓ : ∀ g, Realises hS g (ℓ g)) (hy : ∀ g, g • ιN x = ιN (y g))
    (N : ℕ) (pp : ℕ → ℂ[X]) (hpp : ∀ k, QPoly (pp k)) (Q2 P2 : ℂ[X]) (hQ2 : Q2 ≠ 0)
    (hrel : polyN hS Q2 * ∑ k ∈ range (N + 1), polyN hS (pp k) *
      dN hS k (∑ g ∈ s, polyN hS (Polynomial.C ((c g : ℚ) : ℂ)) * y g) = polyN hS P2) :
    ∃ Q3 P3 : ℂ[X], Q3 ≠ 0 ∧
      polyN hS Q3 * ∑ k ∈ range (N + 1), polyN hS (pp k) * dN hS k x = polyN hS P3 := by
  set Gf : ℂ → ℂ := PSEval.eval (PowerSeries.mk M) with hGfdef
  have hρ0 : 0 < ρ := lt_trans hτ0 hτρ
  have hGsum : ∀ t : ℂ, ‖t‖ < ρ → HasSum (fun m => M m * t ^ m) (Gf t) := fun t ht => by
    simpa using PSEval.hasSum_eval hg ht.le
  have hGan : AnalyticOnNhd ℂ Gf (ball 0 ρ) := analyticOnNhd_of_hasSum hGsum
  -- the germ `H = ∑ p_k ∂^k G` has algebraic Taylor coefficients
  set Hf : ℂ → ℂ := fun w => ∑ k ∈ range (N + 1), (pp k).eval w * iteratedDeriv k Gf w with hHf
  have hGgood : OpsGood opsQ Gf := by
    have h := opsT_of_hasSum (f := Gf) (b := M)
      (by filter_upwards [ball_mem_nhds (0 : ℂ) hρ0] with z hz
          exact hGsum z (mem_ball_zero_iff.1 hz))
    exact ⟨h.1, fun m => by rw [h.2 m]; exact mem_opsQ.2 (halg m)⟩
  have hHgood : OpsGood opsQ Hf :=
    (OpsGood.sum (range (N + 1)) _ fun k _ => (opsGood_poly _ (hpp k)).mul
      (opsGood_iter hGgood k)).congr (Eventually.of_forall fun w => rfl)
  have hHan : AnalyticOnNhd ℂ Hf (ball 0 ρ) := by
    intro w hw
    have : AnalyticAt ℂ (fun w => ∑ k ∈ range (N + 1), (pp k).eval w * iteratedDeriv k Gf w) w :=
      analyticAt_fsum _ fun k _ => ((pp k).differentiable.analyticAt w).mul (by
        rw [iteratedDeriv_eq_iterate]; exact hGan.iterated_deriv k w hw)
    exact this
  obtain ⟨m0, Q2', hQ2'0, hQ2eq, hcongr⟩ := core_cong hS h0S hτ0 hray hM halg hτρ hg x hx s c hc1
    y ℓ hℓ hy N pp hpp Q2 P2 hQ2 hrel
  set yseq : ℕ → ℂ := fun m => opsT m (fun w => w ^ m0 * Hf w) with hyseq
  set rseq : ℕ → ℂ := fun m => opsT m (fun w => P2.eval w / Q2'.eval w) with hrseq
  have hygood : OpsGood opsQ (fun w => w ^ m0 * Hf w) := (opsGood_pow m0).mul hHgood
  have hyalg : ∀ m, yseq m ∈ KZ.Qbar := fun m => mem_opsQ.1 (hygood.2 m)
  have hran : AnalyticAt ℂ (fun w => P2.eval w / Q2'.eval w) 0 :=
    (P2.differentiable.analyticAt 0).div (Q2'.differentiable.analyticAt 0) hQ2'0
  have hrrec : EventualLinRec rseq := by
    refine ⟨Q2', fun h => hQ2'0 (by rw [h, eval_zero]), P2.natDegree + 1, fun n hn => ?_⟩
    have hprod : opsT n (fun w => Q2'.eval w * (P2.eval w / Q2'.eval w)) = P2.coeff n := by
      rw [← opsT_poly P2 n]
      apply opsT_congr
      filter_upwards [(Q2'.continuous.continuousAt (x := (0 : ℂ))).eventually_ne hQ2'0] with w hw
      field_simp
    rw [opsT_mul (Q2'.differentiable.analyticAt 0) hran] at hprod
    simp only [opsT_poly] at hprod
    rw [show (∑ p ∈ HasAntidiagonal.antidiagonal n, Q2'.coeff p.1 * rseq p.2) =
      ∑ p ∈ HasAntidiagonal.antidiagonal n, Q2'.coeff p.1 *
        opsT p.2 (fun w => P2.eval w / Q2'.eval w) from rfl, hprod]
    exact coeff_eq_zero_of_natDegree_lt (by omega)
  have hyrec := eventualLinRec_of_congr hyalg hrrec hcongr
  obtain ⟨Q3, P3, hQ3, hQP⟩ := eq_poly_of_linRec hygood.1 hyrec
  -- back to the base point
  have hball : ∀ w ∈ ball (0 : ℂ) ρ, Q3.eval w * (w ^ m0 * Hf w) = P3.eval w := by
    have hL : AnalyticOnNhd ℂ (fun w => Q3.eval w * (w ^ m0 * Hf w)) (ball 0 ρ) := fun w hw =>
      (Q3.differentiable.analyticAt w).mul ((analyticAt_id.pow _).mul (hHan w hw))
    have hR : AnalyticOnNhd ℂ (fun w => P3.eval w) (ball 0 ρ) := fun w _ =>
      P3.differentiable.analyticAt w
    exact hL.eqOn_of_preconnected_of_eventuallyEq hR (convex_ball 0 ρ).isPreconnected
      (mem_ball_self hρ0) hQP
  refine ⟨Q3 * X ^ m0, P3, mul_ne_zero hQ3 (pow_ne_zero _ X_ne_zero), ?_⟩
  apply NR_ext
  have hτball : (τ : ℂ) ∈ ball (0 : ℂ) ρ := by
    rw [mem_ball_zero_iff, norm_real, Real.norm_of_nonneg hτ0.le]; exact hτρ
  have e1 : ((polyN hS (Q3 * X ^ m0) * ∑ k ∈ range (N + 1), polyN hS (pp k) * dN hS k x : NRτ) :
      O S (τ : ℂ)) = polyO (Q3 * X ^ m0) *
        ((∑ k ∈ range (N + 1), polyN hS (pp k) * dN hS k x : NRτ) : O S (τ : ℂ)) := rfl
  rw [e1]
  refine (rep_mul _ _).trans (((rep_mk _).mul (rep_sumPoly hS (N + 1) pp x hx)).trans ?_)
  refine EventuallyEq.trans ?_
    (rep_mk (Cont.entire (S := S) (t₀ := (τ : ℂ)) P3.differentiable)).symm
  filter_upwards [isOpen_ball.mem_nhds hτball] with w hw
  simp only [Pi.mul_apply, eval_mul, eval_pow, eval_X]
  rw [← hball w hw]
  ring

/-! ### The assembly -/

/-- **The inputs of Lemma lattice**: the rational span of the continuations of `G` is finite
dimensional and carries the augmentation. -/
structure LatticeIn (x : NRτ) : Prop where
  fd : FiniteDimensional ℚ (Submodule.span ℚ (Set.range fun γ : Γ S (τ : ℂ) => γ • ιN x))
  aug : ∀ a : MonoidAlgebra ℚ (Γ S (τ : ℂ)), act FNτ (Γ S (τ : ℂ)) a (ιN x) = 0 →
    aug (Γ S (τ : ℂ)) a = 0

/-- **The branch differences lie in the radical.** -/
theorem W_le_rad (h0S : (0 : ℂ) ∈ S) (hτ0 : 0 < τ) (hray : RayFree S τ) {q : ℕ} {M : ℕ → ℂ}
    (hM : HasPres (q + 1) M) (halg : ∀ m, M m ∈ KZ.Qbar) {ρ : ℝ} (hτρ : τ < ρ)
    (hg : PSEval.AbsConv (PowerSeries.mk M) ρ) (x : NRτ)
    (hx : rep (x : O S (τ : ℂ)) =ᶠ[𝓝 (τ : ℂ)] PSEval.eval (PowerSeries.mk M))
    (V : Submodule ℂ FNτ) [FiniteDimensional ℂ V]
    (hspan : V = Submodule.span ℂ (Set.range fun γ : Γ S (τ : ℂ) => γ • ιN x))
    (hlat : LatticeIn hS x) :
    ∀ γ : Γ S (τ : ℂ), γ • ιN x - ιN x ∈ rad (Γ := Γ S (τ : ℂ)) V := by
  have ht₀ : (τ : ℂ) ∉ S := hray τ hτ0 le_rfl
  have hρ : ‖(τ : ℂ)‖ < ρ := by rw [norm_real, Real.norm_of_nonneg hτ0.le]; exact hτρ
  have halg' : ∀ n, PowerSeries.coeff n (PowerSeries.mk M) ∈ KZ.Qbar := by
    intro n; rw [PowerSeries.coeff_mk]; exact halg n
  obtain ⟨hV, hdesc⟩ := descent_coeff hS ht₀ hρ hg halg' x hx V hspan
  set H := actHyp hS ht₀
  set L := LU H (rad (Γ := Γ S (τ : ℂ)) V) (rad_inv hV) with hL
  have hLc : ∀ n, ∃ p q : ℂ[X], q ≠ 0 ∧ QPoly p ∧ QPoly q ∧ L.coeff n = alg p / alg q :=
    fun n => hdesc _ (rad_inv hV) (Or.inr rfl) n
  obtain ⟨r, pp, hr0, -, hppQ, hrpp⟩ := exists_clear_qbar L hLc
  -- Lemma idempotent
  obtain ⟨a, ha1, hZ⟩ := idempotent (k := ℂ) (F := FNτ) (Γ := Γ S (τ : ℂ))
    (smul_algebraMap_FN hS) (ιN x) hlat.fd hlat.aug
  rw [← hspan] at hZ
  obtain ⟨y, ℓ, hℓ, hy, hact, haug⟩ := act_mem_NR hS ht₀ x a
  -- `L Z` is rational
  obtain ⟨cc, hcc⟩ := opApp_rad_rat hS ht₀ V hV _ hZ
  rw [hact] at hcc
  have hcl := clear_opApp hS L r pp hrpp
    (∑ g ∈ a.coeff.support, polyN hS (Polynomial.C ((a.coeff g : ℚ) : ℂ)) * y g)
  rw [← hcc, ← map_mul] at hcl
  obtain ⟨P2, Q2, hQ2mem, hPQ⟩ := IsFractionRing.div_surjective (A := ℂ[X]) (alg r * cc)
  have hQ2 : Q2 ≠ 0 := nonZeroDivisors.ne_zero hQ2mem
  have hrel : polyN hS Q2 * ∑ k ∈ range (L.natDegree + 1), polyN hS (pp k) *
      dN hS k (∑ g ∈ a.coeff.support, polyN hS (Polynomial.C ((a.coeff g : ℚ) : ℂ)) * y g) =
      polyN hS P2 := by
    apply IsFractionRing.injective NRτ FNτ
    rw [map_mul, ← hcl, ← hPQ, ψ_div]
    show polyF hS Q2 * (polyF hS P2 / polyF hS Q2) = polyF hS P2
    have := polyF_ne_zero hS (τ := τ) hQ2
    field_simp
  have hc1 : ∑ g ∈ a.coeff.support, a.coeff g = 1 := by rw [← haug]; exact ha1
  obtain ⟨Q3, P3, hQ3, hrel3⟩ := core_rat hS h0S hτ0 hray hM halg hτρ hg x hx a.coeff.support
    (fun g => a.coeff g) hc1 y ℓ hℓ hy L.natDegree pp hppQ Q2 P2 hQ2 hrel
  -- `L G` is rational
  have hcl0 := clear_opApp hS L r pp hrpp x
  have hψr : ψ hS (τ := τ) (alg r) ≠ 0 := by rw [ψ_algebraMap]; exact polyF_ne_zero hS hr0
  have hE0 : ιN (∑ k ∈ range (L.natDegree + 1), polyN hS (pp k) * dN hS k x) =
      polyF hS P3 / polyF hS Q3 := by
    have h3 := congrArg ιN hrel3
    rw [map_mul] at h3
    have hQ3F := polyF_ne_zero hS (τ := τ) hQ3
    rw [eq_div_iff hQ3F, mul_comm]
    exact h3
  have hrat : opApp (dfN hS (τ := τ)) (ψ hS (τ := τ)) L (ιN x) =
      ψ hS (τ := τ) (alg P3 / alg Q3 / alg r) := by
    rw [map_div₀, map_div₀, ψ_algebraMap, ψ_algebraMap, ← hE0, ← hcl0, eq_div_iff hψr, mul_comm]
  intro γ
  have hk : γ • ιN x - ιN x ∈ kerOp (dfN hS (τ := τ)) (ψ hS (τ := τ)) L := by
    show opApp (dfN hS (τ := τ)) (ψ hS (τ := τ)) L (γ • ιN x - ιN x) = 0
    rw [opApp_sub', ← smul_opApp H, hrat, H.fix_K, sub_self]
  rwa [LU_ker] at hk

/-! ### The lattice of invariant subspaces -/

section MaxInv

variable {k F : Type*} [Field k] [Field F] [Algebra k F]
variable {Γ' : Type*} [Group Γ'] [MulSemiringAction Γ' F]

/-- Every invariant proper subspace of a finite dimensional `V` lies in a maximal one. -/
theorem exists_maxInv {V : Submodule k F} [FiniteDimensional k V] {U : Submodule k F}
    (hU : Inv (Γ := Γ') V U) (hUV : U ≠ V) : ∃ Mx, IsMaxInv (Γ := Γ') V Mx ∧ U ≤ Mx := by
  set A : Set (Submodule k F) := {Mx | Inv (Γ := Γ') V Mx ∧ Mx ≠ V ∧ U ≤ Mx} with hA
  set ns : Set ℕ := (fun Mx : Submodule k F => Module.finrank k Mx) '' A with hns
  have hne : ns.Nonempty := ⟨_, U, ⟨hU, hUV, le_rfl⟩, rfl⟩
  have hbdd : BddAbove ns := ⟨Module.finrank k V, by
    rintro _ ⟨Mx, hM, rfl⟩; exact Submodule.finrank_mono hM.1.1⟩
  obtain ⟨Mx, hM, hMn⟩ := Nat.sSup_mem hne hbdd
  refine ⟨Mx, ⟨hM.1, hM.2.1, fun U' hU' hMU' => ?_⟩, hM.2.2⟩
  by_contra hcon
  push Not at hcon
  have hlt : Mx < U' := lt_of_le_of_ne hMU' (Ne.symm hcon.1)
  have : FiniteDimensional k U' := Submodule.finiteDimensional_of_le hU'.1
  have h1 : Module.finrank k Mx < Module.finrank k U' := Submodule.finrank_lt_finrank_of_lt hlt
  have h2 : Module.finrank k U' ≤ sSup ns :=
    le_csSup hbdd ⟨U', ⟨hU', hcon.2, hM.2.2.trans hMU'⟩, rfl⟩
  rw [← show Module.finrank k Mx = sSup ns from hMn] at h2
  omega

theorem rad_le_maxInv {V Mx : Submodule k F} (hM : IsMaxInv (Γ := Γ') V Mx) :
    rad (Γ := Γ') V ≤ Mx :=
  inf_le_right.trans (sInf_le hM)

end MaxInv

/-- **Theorem D.** Suppose that the moments are algebraic, have a presentation and are not all
zero, and that the inputs of Lemma lattice hold. Then `W ≠ V`, and every invariant proper
subspace of `V` is contained in `W`. -/
theorem thmD (h0S : (0 : ℂ) ∈ S) (hτ0 : 0 < τ) (hray : RayFree S τ) {q : ℕ} {M : ℕ → ℂ}
    (hM : HasPres (q + 1) M) (halg : ∀ m, M m ∈ KZ.Qbar) {ρ : ℝ} (hτρ : τ < ρ)
    (hg : PSEval.AbsConv (PowerSeries.mk M) ρ) (x : NRτ)
    (hx : rep (x : O S (τ : ℂ)) =ᶠ[𝓝 (τ : ℂ)] PSEval.eval (PowerSeries.mk M)) (hx0 : x ≠ 0)
    (V : Submodule ℂ FNτ) [FiniteDimensional ℂ V]
    (hspan : V = Submodule.span ℂ (Set.range fun γ : Γ S (τ : ℂ) => γ • ιN x))
    (hlat : LatticeIn hS x) :
    Submodule.span ℂ (Set.range fun γ : Γ S (τ : ℂ) => γ • ιN x - ιN x) ≠ V ∧
      ∀ U : Submodule ℂ FNτ, Inv (Γ := Γ S (τ : ℂ)) V U → U ≠ V →
        U ≤ Submodule.span ℂ (Set.range fun γ : Γ S (τ : ℂ) => γ • ιN x - ιN x) := by
  set W := Submodule.span ℂ (Set.range fun γ : Γ S (τ : ℂ) => γ • ιN x - ιN x) with hWdef
  have hWrad : W ≤ rad (Γ := Γ S (τ : ℂ)) V := Submodule.span_le.2 (by
    rintro _ ⟨γ, rfl⟩
    exact W_le_rad hS h0S hτ0 hray hM halg hτρ hg x hx V hspan hlat γ)
  have hV : Inv (Γ := Γ S (τ : ℂ)) V V := by
    rw [hspan]; exact inv_span (actHyp hS (hray τ hτ0 le_rfl)) _
  have hy0V : ιN x ∈ V := by rw [hspan]; exact Submodule.subset_span ⟨1, one_smul _ _⟩
  have hy0 : ιN x ≠ 0 := by
    rw [ne_eq, IsFractionRing.to_map_eq_zero_iff]; exact hx0
  have hWV : W ≤ V := hWrad.trans inf_le_left
  -- a maximal invariant subspace containing `W` is `W`
  have hmax : ∀ M', IsMaxInv (Γ := Γ S (τ : ℂ)) V M' → M' ≤ W := by
    intro M' hM'
    have hWM : W ≤ M' := hWrad.trans (rad_le_maxInv hM')
    have hy0M : ιN x ∉ M' := by
      intro hin
      apply hM'.2.1
      refine le_antisymm hM'.1.1 ?_
      rw [hspan, Submodule.span_le]
      rintro _ ⟨γ, rfl⟩
      have : γ • ιN x = ιN x + (γ • ιN x - ιN x) := by abel
      show γ • ιN x ∈ M'
      rw [this]
      exact M'.add_mem hin (hWM (Submodule.subset_span ⟨γ, rfl⟩))
    intro v hv
    have hvV : v ∈ V := hM'.1.1 hv
    have hVsum : V ≤ Submodule.span ℂ {ιN x} ⊔ W := by
      rw [hspan, Submodule.span_le]
      rintro _ ⟨γ, rfl⟩
      have : γ • ιN x = ιN x + (γ • ιN x - ιN x) := by abel
      show γ • ιN x ∈ Submodule.span ℂ {ιN x} ⊔ W
      rw [this]
      exact Submodule.add_mem_sup (Submodule.mem_span_singleton_self _)
        (Submodule.subset_span ⟨γ, rfl⟩)
    obtain ⟨u, hu, w, hw, rfl⟩ := Submodule.mem_sup.1 (hVsum hvV)
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hu
    by_cases hc : c = 0
    · rw [hc, zero_smul, zero_add]; exact hw
    · exfalso
      apply hy0M
      have h1 : c • ιN x = (c • ιN x + w) - w := by abel
      have h2 : c • ιN x ∈ M' := by rw [h1]; exact M'.sub_mem hv (hWM hw)
      have := M'.smul_mem c⁻¹ h2
      rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at this
  refine ⟨fun hWeq => ?_, fun U hU hUV => ?_⟩
  · -- `V ≠ 0`, so it has a maximal invariant proper subspace
    have hbot : (⊥ : Submodule ℂ FNτ) ≠ V := fun h => hy0 (by
      have : ιN x ∈ (⊥ : Submodule ℂ FNτ) := h ▸ hy0V
      simpa using this)
    obtain ⟨M', hM', -⟩ := exists_maxInv (V := V) (Γ' := Γ S (τ : ℂ))
      ⟨bot_le, fun g y hy => by
        rw [Submodule.mem_bot] at hy ⊢; rw [hy]; exact smul_zero g⟩ hbot
    exact hM'.2.1 (le_antisymm hM'.1.1 (by rw [← hWeq]; exact hWrad.trans (rad_le_maxInv hM')))
  · obtain ⟨M', hM', hUM⟩ := exists_maxInv hU hUV
    exact hUM.trans (hmax M' hM')

end SemialgMoments.ThmE.Analytic
