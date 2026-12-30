module

public import SemialgMoments.Families.ThmDPrimeAux
public import SemialgMoments.Families.BranchAny
public import SemialgMoments.Families.MonoZero

/-!
# Theorem D′: Theorem D when `ℚ(M_0, M_1, …) ∩ π𝒫 = {0}`

The proofs of Theorem D and Corollary reducible use algebraicity of the moments only through
`ℚ̄ ∩ π𝒫 = {0}`. Here they are generalised to presentations whose moments generate a field
`K = ℚ(M_0, M_1, …)` with `K ∩ π𝒫 = {0}` (`PiFree M`); algebraic moments satisfy this
(`piFree_of_alg`).

The changes to the proof of Theorem D (`Families/ThmD.lean`):
* descent is over `K` (`descent_coeff_k`), and the operator of `rad V` is cleared to polynomial
  coefficients in `R = ℚ[M_0, M_1, …] ⊆ 𝒫` (`rpoly_of_kpoly`, `exists_clear_ring`);
* Theorem B is applied to each derivative `∂^i (G_g - G)`, and the expansion is multiplied by the
  coefficients `p_i ∈ R[t]`, giving coefficients in `π𝒫` (`CoeffIn.mul_good'`);
* the Hankel congruence lemma is used over `R` (`eventualLinRec_of_congr_ring`);
* the augmentation uses `R ∩ π𝒫 = {0}` (`lattice_aug_gen`).

Each `*_gen` theorem has the statement of the theorem without the suffix, with the hypothesis
`∀ m, M m ∈ ℚ̄` replaced by `PiFree M`.
-/

@[expose] public section
noncomputable section

open Filter Topology Set Metric Complex Polynomial Finset
open scoped Classical PowerSeries

namespace SemialgMoments.ThmE.Analytic

open SemialgMoments.Monodromy SemialgMoments.DiffWr SemialgMoments.ArithVar
  SemialgMoments.RatRec SemialgMoments.HankelCongr Problem26 SemialgMoments.MG

variable {S : Set ℂ} (hS : S.Finite) {τ : ℝ}

local notation "FNτ" => FN (t₀ := (τ : ℂ)) hS
local notation "NRτ" => NR (τ : ℂ) hS
local notation "ιN" => algebraMap NRτ FNτ
local notation "alg" => algebraMap ℂ[X] (RatFunc ℂ)

/-- **The core of the proof of Theorem D′**: the congruence modulo `πP`, for an operator with
polynomial coefficients in a subring `A ⊆ 𝒫` containing the moments. -/
theorem core_cong_gen (h0S : (0 : ℂ) ∈ S) (hτ0 : 0 < τ) (hray : RayFree S τ) {q : ℕ} {M : ℕ → ℂ}
    (hM : HasPres (q + 1) M) (A : Subring ℂ) (hMA : ∀ m, M m ∈ A)
    (hAP : ∀ c ∈ A, c ∈ KZ.periodRing) {ρ : ℝ} (hτρ : τ < ρ)
    (hg : PSEval.AbsConv (PowerSeries.mk M) ρ) (x : NRτ)
    (hx : rep (x : O S (τ : ℂ)) =ᶠ[𝓝 (τ : ℂ)] PSEval.eval (PowerSeries.mk M))
    (s : Finset (Γ S (τ : ℂ))) (c : Γ S (τ : ℂ) → ℚ) (hc1 : ∑ g ∈ s, c g = 1)
    (y : Γ S (τ : ℂ) → NRτ) (ℓ : Γ S (τ : ℂ) → Loop S (τ : ℂ))
    (hℓ : ∀ g, Realises hS g (ℓ g)) (hy : ∀ g, g • ιN x = ιN (y g))
    (N : ℕ) (pp : ℕ → ℂ[X]) (hpp : ∀ k, RPoly A (pp k)) (Q2 P2 : ℂ[X]) (hQ2 : Q2 ≠ 0)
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
  -- the germ `H = ∑ p_k ∂^k G` has Taylor coefficients in `A`
  set Hf : ℂ → ℂ := fun w => ∑ k ∈ range (N + 1), (pp k).eval w * iteratedDeriv k Gf w with hHf
  have hGgood : OpsIn A Gf := by
    have h := opsT_of_hasSum (f := Gf) (b := M)
      (by filter_upwards [ball_mem_nhds (0 : ℂ) hρ0] with z hz
          exact hGsum z (mem_ball_zero_iff.1 hz))
    exact ⟨h.1, fun m => by rw [h.2 m]; exact hMA m⟩
  have hHgood : OpsIn A Hf :=
    (OpsIn.sum (range (N + 1)) _ fun k _ => (opsIn_poly _ (hpp k)).mul
      (hGgood.iter k)).congr (Eventually.of_forall fun w => rfl)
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
  set W : ℕ → Submodule KZ.Qbar ℂ := fun _ => piPsub with hW
  set T : Γ S (τ : ℂ) → ℝ → ℂ := fun g t => ∑ i : Fin (N + 1),
    (pp i).eval (t : ℂ) / (1 : ℂ[X]).eval (t : ℂ) * iteratedDeriv i (fun t : ℝ => Φ g t - Gf t) t
    with hT
  have hTin : ∀ g ∈ s, CoeffIn W (T g) := by
    intro g hg
    have hvar := varOf_ray hS hray hτ0 hGsum hτρ x hx (hℓ g) (y g) (hy g) h1 h2 ht₁R
      (hΦan g hg) (hΦrep g hg)
    -- Theorem B for each derivative, then multiplication by the coefficients in `A ⊆ 𝒫`
    have hDi : ∀ i : ℕ, CoeffIn W (fun t : ℝ => (pp i).eval (t : ℂ) *
        iteratedDeriv i (fun t : ℝ => Φ g t - Gf t) t) := by
      intro i
      obtain ⟨e, k₀, J, G, hconv, hcoef⟩ := thmB_diffOp_uncond ⟨M, hM, hvar⟩ i
        (fun j => if (j : ℕ) = i then 1 else 0) (fun _ => 1)
        (fun j k => by split_ifs; exacts [QPoly.one k, QPoly.zero k]) (fun _ k => QPoly.one k)
        (fun _ => one_ne_zero)
      have hB : CoeffIn (piSub (q + 1))
          (fun t : ℝ => iteratedDeriv i (fun t : ℝ => Φ g t - Gf t) t) := by
        refine CoeffIn.congr ⟨e, k₀, J, G, hconv, fun k j hj => mem_piSub_iff.2 (hcoef k j hj)⟩
          (Eventually.of_forall fun t => ?_)
        rw [Finset.sum_eq_single (Fin.last i)]
        · simp
        · intro j _ hj
          have : (j : ℕ) ≠ i := fun h => hj (Fin.ext (by simp [h]))
          simp [this]
        · simp
      exact (hB.mono' fun j => piSub_le_piPsub _ _).mul_good' (T := periodSub)
        (fun _ a ha s hs => periodSub_mul_piPsub ha hs)
        ((opsIn_poly _ (hpp i)).good fun c hc => hAP c hc)
    refine (CoeffIn.sum (Finset.univ : Finset (Fin (N + 1))) (fun i t => (pp i).eval (t : ℂ) *
        iteratedDeriv i (fun t : ℝ => Φ g t - Gf t) t) fun i _ => hDi i).congr
      (Eventually.of_forall fun t => ?_)
    simp [hT]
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
  have hcoef : ∀ m, piP (opsT m f) := fun m => mem_piPsub.1 (coeffIn_taylor hTZin hfan heq m)
  have hygood : OpsIn A (fun w => w ^ m0 * Hf w) := (opsIn_pow m0).mul hHgood
  have hran : AnalyticAt ℂ (fun w => P2.eval w / Q2'.eval w) 0 :=
    (P2.differentiable.analyticAt 0).div (Q2'.differentiable.analyticAt 0) hQ2'0
  refine ⟨m0, Q2', hQ2'0, hQ2eq, fun m => ?_⟩
  have := hcoef m
  rwa [hf, opsT_sub' hran hygood.1] at this

/-- **The core of the proof of Theorem D′**, for a subring `A ⊆ 𝒫` containing the moments with
`A ∩ π𝒫 = {0}`. -/
theorem core_rat_gen (h0S : (0 : ℂ) ∈ S) (hτ0 : 0 < τ) (hray : RayFree S τ) {q : ℕ} {M : ℕ → ℂ}
    (hM : HasPres (q + 1) M) (A : Subring ℂ) (hMA : ∀ m, M m ∈ A)
    (hAP : ∀ c ∈ A, c ∈ KZ.periodRing) (hA0 : ∀ c ∈ A, piP c → c = 0) {ρ : ℝ} (hτρ : τ < ρ)
    (hg : PSEval.AbsConv (PowerSeries.mk M) ρ) (x : NRτ)
    (hx : rep (x : O S (τ : ℂ)) =ᶠ[𝓝 (τ : ℂ)] PSEval.eval (PowerSeries.mk M))
    (s : Finset (Γ S (τ : ℂ))) (c : Γ S (τ : ℂ) → ℚ) (hc1 : ∑ g ∈ s, c g = 1)
    (y : Γ S (τ : ℂ) → NRτ) (ℓ : Γ S (τ : ℂ) → Loop S (τ : ℂ))
    (hℓ : ∀ g, Realises hS g (ℓ g)) (hy : ∀ g, g • ιN x = ιN (y g))
    (N : ℕ) (pp : ℕ → ℂ[X]) (hpp : ∀ k, RPoly A (pp k)) (Q2 P2 : ℂ[X]) (hQ2 : Q2 ≠ 0)
    (hrel : polyN hS Q2 * ∑ k ∈ range (N + 1), polyN hS (pp k) *
      dN hS k (∑ g ∈ s, polyN hS (Polynomial.C ((c g : ℚ) : ℂ)) * y g) = polyN hS P2) :
    ∃ Q3 P3 : ℂ[X], Q3 ≠ 0 ∧
      polyN hS Q3 * ∑ k ∈ range (N + 1), polyN hS (pp k) * dN hS k x = polyN hS P3 := by
  set Gf : ℂ → ℂ := PSEval.eval (PowerSeries.mk M) with hGfdef
  have hρ0 : 0 < ρ := lt_trans hτ0 hτρ
  have hGsum : ∀ t : ℂ, ‖t‖ < ρ → HasSum (fun m => M m * t ^ m) (Gf t) := fun t ht => by
    simpa using PSEval.hasSum_eval hg ht.le
  have hGan : AnalyticOnNhd ℂ Gf (ball 0 ρ) := analyticOnNhd_of_hasSum hGsum
  -- the germ `H = ∑ p_k ∂^k G` has Taylor coefficients in `A`
  set Hf : ℂ → ℂ := fun w => ∑ k ∈ range (N + 1), (pp k).eval w * iteratedDeriv k Gf w with hHf
  have hGgood : OpsIn A Gf := by
    have h := opsT_of_hasSum (f := Gf) (b := M)
      (by filter_upwards [ball_mem_nhds (0 : ℂ) hρ0] with z hz
          exact hGsum z (mem_ball_zero_iff.1 hz))
    exact ⟨h.1, fun m => by rw [h.2 m]; exact hMA m⟩
  have hHgood : OpsIn A Hf :=
    (OpsIn.sum (range (N + 1)) _ fun k _ => (opsIn_poly _ (hpp k)).mul
      (hGgood.iter k)).congr (Eventually.of_forall fun w => rfl)
  have hHan : AnalyticOnNhd ℂ Hf (ball 0 ρ) := by
    intro w hw
    have : AnalyticAt ℂ (fun w => ∑ k ∈ range (N + 1), (pp k).eval w * iteratedDeriv k Gf w) w :=
      analyticAt_fsum _ fun k _ => ((pp k).differentiable.analyticAt w).mul (by
        rw [iteratedDeriv_eq_iterate]; exact hGan.iterated_deriv k w hw)
    exact this
  obtain ⟨m0, Q2', hQ2'0, hQ2eq, hcongr⟩ := core_cong_gen hS h0S hτ0 hray hM A hMA hAP hτρ hg x hx s c hc1
    y ℓ hℓ hy N pp hpp Q2 P2 hQ2 hrel
  set yseq : ℕ → ℂ := fun m => opsT m (fun w => w ^ m0 * Hf w) with hyseq
  set rseq : ℕ → ℂ := fun m => opsT m (fun w => P2.eval w / Q2'.eval w) with hrseq
  have hygood : OpsIn A (fun w => w ^ m0 * Hf w) := (opsIn_pow m0).mul hHgood
  have hyalg : ∀ m, yseq m ∈ A := fun m => hygood.2 m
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
  have hyrec := eventualLinRec_of_congr_ring A hAP hA0 hyalg hrrec hcongr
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

/-- **The branch differences lie in the radical.** -/
theorem W_le_rad_gen (h0S : (0 : ℂ) ∈ S) (hτ0 : 0 < τ) (hray : RayFree S τ) {q : ℕ} {M : ℕ → ℂ}
    (hM : HasPres (q + 1) M) (hK : PiFree M) {ρ : ℝ} (hτρ : τ < ρ)
    (hg : PSEval.AbsConv (PowerSeries.mk M) ρ) (x : NRτ)
    (hx : rep (x : O S (τ : ℂ)) =ᶠ[𝓝 (τ : ℂ)] PSEval.eval (PowerSeries.mk M))
    (V : Submodule ℂ FNτ) [FiniteDimensional ℂ V]
    (hspan : V = Submodule.span ℂ (Set.range fun γ : Γ S (τ : ℂ) => γ • ιN x))
    (hlat : LatticeIn hS x) :
    ∀ γ : Γ S (τ : ℂ), γ • ιN x - ιN x ∈ rad (Γ := Γ S (τ : ℂ)) V := by
  have ht₀ : (τ : ℂ) ∉ S := hray τ hτ0 le_rfl
  have hρ : ‖(τ : ℂ)‖ < ρ := by rw [norm_real, Real.norm_of_nonneg hτ0.le]; exact hτρ
  have hP : ∀ m, M m ∈ KZ.periodRing := mem_periodRing_of_hasPres hM
  have hK' : ∀ n, PowerSeries.coeff n (PowerSeries.mk M) ∈ momField M := by
    intro n; rw [PowerSeries.coeff_mk]; exact mem_momField M n
  obtain ⟨hV, hdesc⟩ := descent_coeff_k hS (momField M) ht₀ hρ hg hK' x hx V hspan
  set H := actHyp hS ht₀
  set L := LU H (rad (Γ := Γ S (τ : ℂ)) V) (rad_inv hV) with hL
  have hLc : ∀ n, ∃ p q : ℂ[X], q ≠ 0 ∧ RPoly (momRing M) p ∧ RPoly (momRing M) q ∧
      L.coeff n = alg p / alg q := fun n => by
    obtain ⟨p, q, hq, hp, hq', he⟩ := hdesc _ (rad_inv hV) (Or.inr rfl) n
    obtain ⟨p', q', hq0', hp'', hq'', he'⟩ := rpoly_of_kpoly (momRing M) (momField M : Set ℂ)
      (fun c hc => momField_frac M hc) p q hp hq' hq
    exact ⟨p', q', hq0', hp'', hq'', he.trans he'⟩
  obtain ⟨r, pp, hr0, -, hppQ, hrpp⟩ := exists_clear_ring (momRing M) L hLc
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
  obtain ⟨Q3, P3, hQ3, hrel3⟩ := core_rat_gen hS h0S hτ0 hray hM (momRing M) (mem_momRing M)
    (fun c hc => momRing_le_periodRing hP hc) (fun c hc hp => hK.ring hc hp) hτρ hg x hx
    a.coeff.support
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

/-- **Theorem D′.** Suppose that the moments have a presentation, are not all zero and satisfy
`ℚ(M_0, M_1, …) ∩ π𝒫 = {0}`, and that the inputs of Lemma lattice hold. Then `W ≠ V`, and every invariant proper
subspace of `V` is contained in `W`. -/
theorem thmD_gen (h0S : (0 : ℂ) ∈ S) (hτ0 : 0 < τ) (hray : RayFree S τ) {q : ℕ} {M : ℕ → ℂ}
    (hM : HasPres (q + 1) M) (hK : PiFree M) {ρ : ℝ} (hτρ : τ < ρ)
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
    exact W_le_rad_gen hS h0S hτ0 hray hM hK hτρ hg x hx V hspan hlat γ)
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

/-- **Corollary reducible.** If the monodromy representation on `V` is completely reducible, then
`G` is a rational function. -/
theorem cor_reducible_gen (h0S : (0 : ℂ) ∈ S) (hτ0 : 0 < τ) (hray : RayFree S τ) {q : ℕ}
    {M : ℕ → ℂ} (hM : HasPres (q + 1) M) (hK : PiFree M) {ρ : ℝ} (hτρ : τ < ρ)
    (hg : PSEval.AbsConv (PowerSeries.mk M) ρ) (x : NRτ)
    (hx : rep (x : O S (τ : ℂ)) =ᶠ[𝓝 (τ : ℂ)] PSEval.eval (PowerSeries.mk M))
    (V : Submodule ℂ FNτ) [FiniteDimensional ℂ V]
    (hspan : V = Submodule.span ℂ (Set.range fun γ : Γ S (τ : ℂ) => γ • ιN x))
    (hlat : LatticeIn hS x)
    (hcr : ∀ U : Submodule ℂ FNτ, Inv (Γ := Γ S (τ : ℂ)) V U →
      ∃ C : Submodule ℂ FNτ, Inv (Γ := Γ S (τ : ℂ)) V C ∧ U ⊓ C = ⊥ ∧ U ⊔ C = V) :
    ιN x ∈ Set.range (ψ hS (τ := τ)) := by
  have ht₀ : (τ : ℂ) ∉ S := hray τ hτ0 le_rfl
  by_cases hx0 : x = 0
  · exact ⟨0, by rw [hx0, map_zero, map_zero]⟩
  obtain ⟨hWV, hmax⟩ := thmD_gen hS h0S hτ0 hray hM hK hτρ hg x hx hx0 V hspan hlat
  set W := Submodule.span ℂ (Set.range fun γ : Γ S (τ : ℂ) => γ • ιN x - ιN x) with hWdef
  have hy0V : ιN x ∈ V := by rw [hspan]; exact Submodule.subset_span ⟨1, one_smul _ _⟩
  have hgV : ∀ γ : Γ S (τ : ℂ), γ • ιN x ∈ V := fun γ => by
    rw [hspan]; exact Submodule.subset_span ⟨γ, rfl⟩
  have hWle : W ≤ V := Submodule.span_le.2 (by
    rintro _ ⟨γ, rfl⟩; exact V.sub_mem (hgV γ) hy0V)
  have hWinv : Inv (Γ := Γ S (τ : ℂ)) V W := by
    refine ⟨hWle, fun g y hy => ?_⟩
    refine Submodule.span_induction (p := fun y _ => g • y ∈ W) ?_ ?_ ?_ ?_ hy
    · rintro _ ⟨γ, rfl⟩
      have : g • (γ • ιN x - ιN x) = ((g * γ) • ιN x - ιN x) - (g • ιN x - ιN x) := by
        rw [smul_sub, mul_smul]; abel
      rw [this]
      exact W.sub_mem (Submodule.subset_span ⟨_, rfl⟩) (Submodule.subset_span ⟨_, rfl⟩)
    · rw [smul_zero]; exact zero_mem _
    · intro a b _ _ ha hb; rw [smul_add]; exact add_mem ha hb
    · intro c a _ ha
      rw [smul_ksmul (actHyp hS ht₀).fix_k]; exact W.smul_mem c ha
  obtain ⟨C, hCinv, hWC, hWCV⟩ := hcr W hWinv
  have hW0 : W = ⊥ := by
    by_contra hW0
    have hCV : C ≠ V := by
      intro hCV
      apply hW0
      rw [← hWC, hCV, inf_eq_left.2 hWle]
    have hCW : C ≤ W := hmax C hCinv hCV
    apply hWV
    rw [← hWCV, sup_eq_left.2 hCW]
  refine (actHyp hS ht₀).fixed _ fun γ => ?_
  have : γ • ιN x - ιN x ∈ W := Submodule.subset_span ⟨γ, rfl⟩
  rw [hW0, Submodule.mem_bot, sub_eq_zero] at this
  exact this

/-- **Corollary reducible, algebraic case.** If `G` is algebraic over `ℂ(t)` then it is a
rational function. The lattice inputs reduce to the augmentation, as the orbit is finite. -/
theorem cor_algebraic_gen (h0S : (0 : ℂ) ∈ S) (hτ0 : 0 < τ) (hray : RayFree S τ) {q : ℕ}
    {M : ℕ → ℂ} (hM : HasPres (q + 1) M) (hK : PiFree M) {ρ : ℝ} (hτρ : τ < ρ)
    (hg : PSEval.AbsConv (PowerSeries.mk M) ρ) (x : NRτ)
    (hx : rep (x : O S (τ : ℂ)) =ᶠ[𝓝 (τ : ℂ)] PSEval.eval (PowerSeries.mk M))
    (p : Polynomial FNτ) (hp : p ≠ 0) (hpK : ∀ i, p.coeff i ∈ Set.range (ψ hS (τ := τ)))
    (hroot : p.eval (ιN x) = 0)
    (haug : ∀ a : MonoidAlgebra ℚ (Γ S (τ : ℂ)), act FNτ (Γ S (τ : ℂ)) a (ιN x) = 0 →
      aug (Γ S (τ : ℂ)) a = 0) :
    ιN x ∈ Set.range (ψ hS (τ := τ)) := by
  have ht₀ : (τ : ℂ) ∉ S := hray τ hτ0 le_rfl
  set H := actHyp hS ht₀
  -- the orbit is finite
  have hO : (Set.range fun γ : Γ S (τ : ℂ) => γ • ιN x).Finite := by
    refine (p.roots.toFinset.finite_toSet).subset ?_
    rintro _ ⟨γ, rfl⟩
    have hpγ : γ • p = p := by
      ext i
      rw [Polynomial.coeff_smul]
      obtain ⟨a, ha⟩ := hpK i
      rw [← ha, H.fix_K]
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hp, Polynomial.IsRoot.def]
    have := Polynomial.smul_eval_smul FNτ γ p (ιN x)
    rw [hpγ, hroot, smul_zero] at this
    exact this
  set V := Submodule.span ℂ (Set.range fun γ : Γ S (τ : ℂ) => γ • ιN x) with hV
  have : FiniteDimensional ℂ V := FiniteDimensional.span_of_finite ℂ hO
  have hlat : LatticeIn hS x := ⟨FiniteDimensional.span_of_finite ℚ hO, haug⟩
  exact cor_reducible_gen hS h0S hτ0 hray hM hK hτρ hg x hx V rfl hlat
    (complRed_of_finite H.fix_k inferInstance (ιN x) hO V rfl)

/-- **The augmentation input of Lemma lattice.** -/
theorem lattice_aug_gen (h0S : (0 : ℂ) ∈ S) (hτ0 : 0 < τ) (hray : RayFree S τ) {q : ℕ}
    {M : ℕ → ℂ} (hM : HasPres (q + 1) M) (hK : PiFree M) {ρ : ℝ} (hτρ : τ < ρ)
    (hg : PSEval.AbsConv (PowerSeries.mk M) ρ) (x : NRτ)
    (hx : rep (x : O S (τ : ℂ)) =ᶠ[𝓝 (τ : ℂ)] PSEval.eval (PowerSeries.mk M))
    (hM0 : ∃ m, M m ≠ 0) :
    ∀ a : MonoidAlgebra ℚ (Γ S (τ : ℂ)), act FNτ (Γ S (τ : ℂ)) a (ιN x) = 0 →
      aug (Γ S (τ : ℂ)) a = 0 := by
  have ht₀ : (τ : ℂ) ∉ S := hray τ hτ0 le_rfl
  intro a ha
  by_contra hs
  obtain ⟨y, ℓ, hℓ, hy, hact, haug⟩ := act_mem_NR hS ht₀ x a
  set s0 := aug (Γ S (τ : ℂ)) a with hs0
  set sp := a.coeff.support
  -- the vanishing combination
  have hZ' : (∑ g ∈ sp, polyN hS (Polynomial.C ((a.coeff g : ℚ) : ℂ)) * y g : NRτ) = 0 := by
    apply IsFractionRing.injective NRτ FNτ
    rw [← hact, ha, map_zero]
  set c : Γ S (τ : ℂ) → ℚ := fun g => a.coeff g / s0 with hc
  have hc1 : ∑ g ∈ sp, c g = 1 := by
    simp only [hc, ← Finset.sum_div, ← haug]; exact div_self hs
  have hZ : (∑ g ∈ sp, polyN hS (Polynomial.C ((c g : ℚ) : ℂ)) * y g : NRτ) = 0 := by
    have : (∑ g ∈ sp, polyN hS (Polynomial.C ((c g : ℚ) : ℂ)) * y g : NRτ) =
        polyN hS (Polynomial.C ((s0⁻¹ : ℚ) : ℂ)) *
          ∑ g ∈ sp, polyN hS (Polynomial.C ((a.coeff g : ℚ) : ℂ)) * y g := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [← mul_assoc, ← polyN_mul, ← Polynomial.C_mul]
      congr 3
      simp only [hc]; push_cast; ring
    rw [this, hZ', mul_zero]
  have hrel : polyN hS 1 * ∑ k ∈ range (0 + 1), polyN hS ((fun _ => (1 : ℂ[X])) k) *
      dN hS k (∑ g ∈ sp, polyN hS (Polynomial.C ((c g : ℚ) : ℂ)) * y g) = polyN hS 0 := by
    rw [hZ, polyN_zero' hS]
    simp [dN_zero']
  obtain ⟨m0, Q2', -, hQ2eq, hcong⟩ := core_cong_gen hS h0S hτ0 hray hM (momRing M) (mem_momRing M)
    (fun c hc => momRing_le_periodRing (mem_periodRing_of_hasPres hM) hc) hτρ hg x hx sp c hc1
    y ℓ hℓ hy 0 (fun _ => 1) (fun _ => RPoly.one) 1 0 one_ne_zero hrel
  have hm0 : m0 = 0 := by
    by_contra h
    have := congrArg (Polynomial.eval 0) hQ2eq
    rw [eval_one, eval_mul, eval_pow, eval_X, zero_pow h, zero_mul] at this
    exact one_ne_zero this
  subst hm0
  set Gf : ℂ → ℂ := PSEval.eval (PowerSeries.mk M) with hGfdef
  have hρ0 : 0 < ρ := lt_trans hτ0 hτρ
  have hGsum : ∀ t : ℂ, ‖t‖ < ρ → HasSum (fun m => M m * t ^ m) (Gf t) := fun t ht => by
    simpa using PSEval.hasSum_eval hg ht.le
  have hT := opsT_of_hasSum (f := Gf) (b := M)
    (by filter_upwards [ball_mem_nhds (0 : ℂ) hρ0] with z hz
        exact hGsum z (mem_ball_zero_iff.1 hz))
  obtain ⟨m, hm⟩ := hM0
  apply hm
  have h := hcong m
  have e1 : (fun w => (0 : ℂ[X]).eval w / Q2'.eval w) = fun w => (0 : ℂ[X]).eval w := by
    funext w; simp
  have e2 : (fun w => w ^ 0 * ∑ k ∈ range (0 + 1), ((fun _ => (1 : ℂ[X])) k).eval w *
      iteratedDeriv k (PSEval.eval (PowerSeries.mk M)) w) = Gf := by
    funext w; simp [hGfdef]
  rw [e1, e2, opsT_poly, coeff_zero, zero_sub, hT.2 m] at h
  exact hK.ring (mem_momRing M m) (piP_neg' h)

/-- `G ≠ 0` when the moments are not all zero. -/
theorem x_ne_zero_gen (h0S : (0 : ℂ) ∈ S) (hτ0 : 0 < τ) (hray : RayFree S τ) {q : ℕ}
    {M : ℕ → ℂ} (hM : HasPres (q + 1) M) (hK : PiFree M) {ρ : ℝ} (hτρ : τ < ρ)
    (hg : PSEval.AbsConv (PowerSeries.mk M) ρ) (x : NRτ)
    (hx : rep (x : O S (τ : ℂ)) =ᶠ[𝓝 (τ : ℂ)] PSEval.eval (PowerSeries.mk M))
    (hM0 : ∃ m, M m ≠ 0) : x ≠ 0 := by
  intro hx0
  have := lattice_aug_gen hS h0S hτ0 hray hM hK hτρ hg x hx hM0 (MonoidAlgebra.single 1 1)
    (by rw [hx0, map_zero, map_zero])
  rw [aug_single] at this
  exact one_ne_zero this

/-- **Theorem D**, with only the finite dimensionality input of Lemma lattice. -/
theorem thmD_fd_gen (h0S : (0 : ℂ) ∈ S) (hτ0 : 0 < τ) (hray : RayFree S τ) {q : ℕ} {M : ℕ → ℂ}
    (hM : HasPres (q + 1) M) (hK : PiFree M) (hM0 : ∃ m, M m ≠ 0) {ρ : ℝ}
    (hτρ : τ < ρ) (hg : PSEval.AbsConv (PowerSeries.mk M) ρ) (x : NRτ)
    (hx : rep (x : O S (τ : ℂ)) =ᶠ[𝓝 (τ : ℂ)] PSEval.eval (PowerSeries.mk M))
    (V : Submodule ℂ FNτ)
    (hspan : V = Submodule.span ℂ (Set.range fun γ : Γ S (τ : ℂ) => γ • ιN x))
    (hfd : FiniteDimensional ℚ (Submodule.span ℚ (Set.range fun γ : Γ S (τ : ℂ) => γ • ιN x))) :
    Submodule.span ℂ (Set.range fun γ : Γ S (τ : ℂ) => γ • ιN x - ιN x) ≠ V ∧
      ∀ U : Submodule ℂ FNτ, Inv (Γ := Γ S (τ : ℂ)) V U → U ≠ V →
        U ≤ Submodule.span ℂ (Set.range fun γ : Γ S (τ : ℂ) => γ • ιN x - ιN x) :=
  have : FiniteDimensional ℂ V := hspan ▸ fd_of_fdQ _ hfd
  thmD_gen hS h0S hτ0 hray hM hK hτρ hg x hx
    (x_ne_zero_gen hS h0S hτ0 hray hM hK hτρ hg x hx hM0) V hspan
    ⟨hfd, lattice_aug_gen hS h0S hτ0 hray hM hK hτρ hg x hx hM0⟩

/-- **Corollary reducible, algebraic case**, with no further hypothesis: if `G` is algebraic over
`ℂ(t)` then it is a rational function. -/
theorem cor_algebraic_uncond_gen (h0S : (0 : ℂ) ∈ S) (hτ0 : 0 < τ) (hray : RayFree S τ) {q : ℕ}
    {M : ℕ → ℂ} (hM : HasPres (q + 1) M) (hK : PiFree M) {ρ : ℝ} (hτρ : τ < ρ)
    (hg : PSEval.AbsConv (PowerSeries.mk M) ρ) (x : NRτ)
    (hx : rep (x : O S (τ : ℂ)) =ᶠ[𝓝 (τ : ℂ)] PSEval.eval (PowerSeries.mk M))
    (p : Polynomial FNτ) (hp : p ≠ 0) (hpK : ∀ i, p.coeff i ∈ Set.range (ψ hS (τ := τ)))
    (hroot : p.eval (ιN x) = 0) :
    ιN x ∈ Set.range (ψ hS (τ := τ)) := by
  by_cases hM0 : ∃ m, M m ≠ 0
  · exact cor_algebraic_gen hS h0S hτ0 hray hM hK hτρ hg x hx p hp hpK hroot
      (lattice_aug_gen hS h0S hτ0 hray hM hK hτρ hg x hx hM0)
  · push Not at hM0
    have hM' : M = fun _ => 0 := funext hM0
    have hx0 : x = 0 := by
      apply NR_ext
      refine hx.trans ?_
      refine EventuallyEq.trans ?_ (rep_zero_NR hS).symm
      rw [hM', eval_mk_zero]
    exact ⟨0, by rw [hx0, map_zero, map_zero]⟩

/-- **Corollary reducible**, with only the finite dimensionality input of Lemma lattice. -/
theorem cor_reducible_fd_gen (h0S : (0 : ℂ) ∈ S) (hτ0 : 0 < τ) (hray : RayFree S τ) {q : ℕ}
    {M : ℕ → ℂ} (hM : HasPres (q + 1) M) (hK : PiFree M) {ρ : ℝ} (hτρ : τ < ρ)
    (hg : PSEval.AbsConv (PowerSeries.mk M) ρ) (x : NRτ)
    (hx : rep (x : O S (τ : ℂ)) =ᶠ[𝓝 (τ : ℂ)] PSEval.eval (PowerSeries.mk M))
    (V : Submodule ℂ FNτ)
    (hspan : V = Submodule.span ℂ (Set.range fun γ : Γ S (τ : ℂ) => γ • ιN x))
    (hfd : FiniteDimensional ℚ (Submodule.span ℚ (Set.range fun γ : Γ S (τ : ℂ) => γ • ιN x)))
    (hcr : ∀ U : Submodule ℂ FNτ, Inv (Γ := Γ S (τ : ℂ)) V U →
      ∃ C : Submodule ℂ FNτ, Inv (Γ := Γ S (τ : ℂ)) V C ∧ U ⊓ C = ⊥ ∧ U ⊔ C = V) :
    ιN x ∈ Set.range (ψ hS (τ := τ)) := by
  by_cases hM0 : ∃ m, M m ≠ 0
  · have : FiniteDimensional ℂ V := hspan ▸ fd_of_fdQ _ hfd
    exact cor_reducible_gen hS h0S hτ0 hray hM hK hτρ hg x hx V hspan
      ⟨hfd, lattice_aug_gen hS h0S hτ0 hray hM hK hτρ hg x hx hM0⟩ hcr
  · push Not at hM0
    have hM' : M = fun _ => 0 := funext hM0
    have hx0 : x = 0 := by
      apply NR_ext
      refine hx.trans ?_
      refine EventuallyEq.trans ?_ (rep_zero_NR hS).symm
      rw [hM', eval_mk_zero]
    exact ⟨0, by rw [hx0, map_zero, map_zero]⟩

/-- **Theorem D** from `FibPerFinHyp`. -/
theorem thmD_fib_gen (hF : FibPerFinHyp) (h0S : (0 : ℂ) ∈ S) (hτ0 : 0 < τ) (hray : RayFree S τ)
    {q : ℕ} {M : ℕ → ℂ} (hM : HasPres (q + 1) M) (hK : PiFree M)
    (hM0 : ∃ m, M m ≠ 0) {ρ : ℝ} (hτρ : τ < ρ) (hg : PSEval.AbsConv (PowerSeries.mk M) ρ)
    (x : NRτ) (hx : rep (x : O S (τ : ℂ)) =ᶠ[𝓝 (τ : ℂ)] PSEval.eval (PowerSeries.mk M))
    (V : Submodule ℂ FNτ)
    (hspan : V = Submodule.span ℂ (Set.range fun γ : Γ S (τ : ℂ) => γ • ιN x)) :
    Submodule.span ℂ (Set.range fun γ : Γ S (τ : ℂ) => γ • ιN x - ιN x) ≠ V ∧
      ∀ U : Submodule ℂ FNτ, DiffWr.Inv (Γ := Γ S (τ : ℂ)) V U → U ≠ V →
        U ≤ Submodule.span ℂ (Set.range fun γ : Γ S (τ : ℂ) => γ • ιN x - ιN x) :=
  thmD_fd_gen hS h0S hτ0 hray hM hK hM0 hτρ hg x hx V hspan
    (orbit_fd_of_fibPer hS hF hτ0 hray hM hτρ hg x hx)

/-- **Corollary reducible** from `FibPerFinHyp`. -/
theorem cor_reducible_fib_gen (hF : FibPerFinHyp) (h0S : (0 : ℂ) ∈ S) (hτ0 : 0 < τ)
    (hray : RayFree S τ) {q : ℕ} {M : ℕ → ℂ} (hM : HasPres (q + 1) M)
    (hK : PiFree M) {ρ : ℝ} (hτρ : τ < ρ)
    (hg : PSEval.AbsConv (PowerSeries.mk M) ρ) (x : NRτ)
    (hx : rep (x : O S (τ : ℂ)) =ᶠ[𝓝 (τ : ℂ)] PSEval.eval (PowerSeries.mk M))
    (V : Submodule ℂ FNτ)
    (hspan : V = Submodule.span ℂ (Set.range fun γ : Γ S (τ : ℂ) => γ • ιN x))
    (hcr : ∀ U : Submodule ℂ FNτ, DiffWr.Inv (Γ := Γ S (τ : ℂ)) V U →
      ∃ C : Submodule ℂ FNτ, DiffWr.Inv (Γ := Γ S (τ : ℂ)) V C ∧ U ⊓ C = ⊥ ∧ U ⊔ C = V) :
    ιN x ∈ Set.range (ψ hS (τ := τ)) :=
  cor_reducible_fd_gen hS h0S hτ0 hray hM hK hτρ hg x hx V hspan
    (orbit_fd_of_fibPer hS hF hτ0 hray hM hτρ hg x hx) hcr

/-- **Theorem D**, unconditionally. -/
theorem thmD_uncond_gen (h0S : (0 : ℂ) ∈ S) (hτ0 : 0 < τ) (hray : RayFree S τ)
    {q : ℕ} {M : ℕ → ℂ} (hM : HasPres (q + 1) M) (hK : PiFree M)
    (hM0 : ∃ m, M m ≠ 0) {ρ : ℝ} (hτρ : τ < ρ) (hg : PSEval.AbsConv (PowerSeries.mk M) ρ)
    (x : NRτ) (hx : rep (x : O S (τ : ℂ)) =ᶠ[𝓝 (τ : ℂ)] PSEval.eval (PowerSeries.mk M))
    (V : Submodule ℂ FNτ)
    (hspan : V = Submodule.span ℂ (Set.range fun γ : Γ S (τ : ℂ) => γ • ιN x)) :
    Submodule.span ℂ (Set.range fun γ : Γ S (τ : ℂ) => γ • ιN x - ιN x) ≠ V ∧
      ∀ U : Submodule ℂ FNτ, DiffWr.Inv (Γ := Γ S (τ : ℂ)) V U → U ≠ V →
        U ≤ Submodule.span ℂ (Set.range fun γ : Γ S (τ : ℂ) => γ • ιN x - ιN x) :=
  thmD_fib_gen hS fibPerFinHyp h0S hτ0 hray hM hK hM0 hτρ hg x hx V hspan

/-- **Corollary reducible**, unconditionally. -/
theorem cor_reducible_uncond_gen (h0S : (0 : ℂ) ∈ S) (hτ0 : 0 < τ)
    (hray : RayFree S τ) {q : ℕ} {M : ℕ → ℂ} (hM : HasPres (q + 1) M)
    (hK : PiFree M) {ρ : ℝ} (hτρ : τ < ρ)
    (hg : PSEval.AbsConv (PowerSeries.mk M) ρ) (x : NRτ)
    (hx : rep (x : O S (τ : ℂ)) =ᶠ[𝓝 (τ : ℂ)] PSEval.eval (PowerSeries.mk M))
    (V : Submodule ℂ FNτ)
    (hspan : V = Submodule.span ℂ (Set.range fun γ : Γ S (τ : ℂ) => γ • ιN x))
    (hcr : ∀ U : Submodule ℂ FNτ, DiffWr.Inv (Γ := Γ S (τ : ℂ)) V U →
      ∃ C : Submodule ℂ FNτ, DiffWr.Inv (Γ := Γ S (τ : ℂ)) V C ∧ U ⊓ C = ⊥ ∧ U ⊔ C = V) :
    ιN x ∈ Set.range (ψ hS (τ := τ)) :=
  cor_reducible_fib_gen hS fibPerFinHyp h0S hτ0 hray hM hK hτρ hg x hx V hspan hcr

/-- **Theorem D** for every admissible `Σ = S ∪ {∞}` and base point `τ`: with `V` the span of
the continuations of `G` along loops off `S` at `τ` and `W` that of the branch differences,
`W ≠ V`, and every invariant proper subspace of `V` lies in `W`. -/
theorem thmD_any_gen {n : ℕ} {M : ℕ → ℂ} (hM : HasPres n M) (hK : PiFree M)
    (hM0 : ∃ m, M m ≠ 0) (h0S : (0 : ℂ) ∈ S) {ρ : ℝ}
    (hG : ∀ t : ℂ, ‖t‖ < ρ → HasSum (fun m => M m * t ^ m) (∑' m, M m * t ^ m))
    (hτ : 0 < τ) (hτρ : τ < ρ) (hray : RayFree S τ) (φ : O S (τ : ℂ))
    (hφ : rep φ =ᶠ[𝓝 (τ : ℂ)] fun z => ∑' m, M m * z ^ m) :
    ∃ x : NRτ, (x : O S (τ : ℂ)) = φ ∧
      Submodule.span ℂ (Set.range fun γ : Γ S (τ : ℂ) => γ • ιN x - ιN x) ≠
        Submodule.span ℂ (Set.range fun γ : Γ S (τ : ℂ) => γ • ιN x) ∧
      ∀ U : Submodule ℂ FNτ,
        Inv (Γ := Γ S (τ : ℂ)) (Submodule.span ℂ (Set.range fun γ : Γ S (τ : ℂ) => γ • ιN x)) U →
        U ≠ Submodule.span ℂ (Set.range fun γ : Γ S (τ : ℂ) => γ • ιN x) →
        U ≤ Submodule.span ℂ (Set.range fun γ : Γ S (τ : ℂ) => γ • ιN x - ιN x) := by
  obtain ⟨x, hxφ, hx, ρ', hτρ', hg⟩ := exists_nr hS hM hG hτ hτρ φ hφ
  obtain ⟨h1, h2⟩ := thmD_uncond_gen hS h0S hτ hray (hasPres_succ_of_le hM) hK hM0 hτρ' hg x hx _
    rfl
  exact ⟨x, hxφ, h1, h2⟩

/-- **Corollary reducible** for every admissible `Σ` and base point: if the monodromy
representation on `V` is completely reducible, the germ of `G` is rational. -/
theorem cor_reducible_any_gen {n : ℕ} {M : ℕ → ℂ} (hM : HasPres n M)
    (hK : PiFree M) (h0S : (0 : ℂ) ∈ S) {ρ : ℝ}
    (hG : ∀ t : ℂ, ‖t‖ < ρ → HasSum (fun m => M m * t ^ m) (∑' m, M m * t ^ m))
    (hτ : 0 < τ) (hτρ : τ < ρ) (hray : RayFree S τ) (φ : O S (τ : ℂ))
    (hφ : rep φ =ᶠ[𝓝 (τ : ℂ)] fun z => ∑' m, M m * z ^ m) :
    ∃ x : NRτ, (x : O S (τ : ℂ)) = φ ∧
      ((∀ U : Submodule ℂ FNτ,
        Inv (Γ := Γ S (τ : ℂ)) (Submodule.span ℂ (Set.range fun γ : Γ S (τ : ℂ) => γ • ιN x)) U →
        ∃ C : Submodule ℂ FNτ,
          Inv (Γ := Γ S (τ : ℂ)) (Submodule.span ℂ (Set.range fun γ : Γ S (τ : ℂ) =>
            γ • ιN x)) C ∧ U ⊓ C = ⊥ ∧
          U ⊔ C = Submodule.span ℂ (Set.range fun γ : Γ S (τ : ℂ) => γ • ιN x)) →
        ιN x ∈ Set.range (ψ hS (τ := τ))) := by
  obtain ⟨x, hxφ, hx, ρ', hτρ', hg⟩ := exists_nr hS hM hG hτ hτρ φ hφ
  exact ⟨x, hxφ, fun hcr =>
    cor_reducible_uncond_gen hS h0S hτ hray (hasPres_succ_of_le hM) hK hτρ' hg x hx _ rfl hcr⟩

/-- **Corollary reducible, algebraic case**, for every admissible `Σ = S ∪ {∞}` (`0 ∈ S`) and base
point `τ`: if the germ of `G` is algebraic over `ℂ(t)`, it is rational. -/
theorem cor_algebraic_any_gen {n : ℕ} {M : ℕ → ℂ} (hM : HasPres n M)
    (hK : PiFree M) (h0S : (0 : ℂ) ∈ S) {ρ : ℝ}
    (hG : ∀ t : ℂ, ‖t‖ < ρ → HasSum (fun m => M m * t ^ m) (∑' m, M m * t ^ m))
    (hτ : 0 < τ) (hτρ : τ < ρ) (hray : RayFree S τ) (φ : O S (τ : ℂ))
    (hφ : rep φ =ᶠ[𝓝 (τ : ℂ)] fun z => ∑' m, M m * z ^ m) :
    ∃ x : NRτ, (x : O S (τ : ℂ)) = φ ∧
      ∀ p : Polynomial FNτ, p ≠ 0 → (∀ i, p.coeff i ∈ Set.range (ψ hS (τ := τ))) →
        p.eval (ιN x) = 0 → ιN x ∈ Set.range (ψ hS (τ := τ)) := by
  obtain ⟨x, hxφ, hx, ρ', hτρ', hg⟩ := exists_nr hS hM hG hτ hτρ φ hφ
  exact ⟨x, hxφ, fun p hp hpK hroot =>
    cor_algebraic_uncond_gen hS h0S hτ hray (hasPres_succ_of_le hM) hK hτρ' hg x hx p hp hpK
      hroot⟩

end SemialgMoments.ThmE.Analytic
