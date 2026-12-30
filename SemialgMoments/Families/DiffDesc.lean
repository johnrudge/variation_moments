module

public import SemialgMoments.Families.DiffK
public import SemialgMoments.ThmE.Analytic.SpecialAux
public import SemialgMoments.ThmE.Analytic.OperatorPoly

/-!
# Lemma descent

* `series_rel_rev`: a differential relation between power series holds for their sums on the disc.
* `opApp_map_τσ`: if an operator with coefficients in `ℂ(t)` annihilates the sum of a power
  series with coefficients fixed by `σ`, so does its transform under `σ`.
* `descent_LV`, `descent`: **Lemma descent**. If `V` is spanned by the continuations of the sum `G`
  of a series with algebraic coefficients, then `L_V` and `L_{rad V}` have coefficients in `ℚ̄(t)`.
-/

@[expose] public section
noncomputable section

open Filter Topology Set Complex Polynomial Metric
open scoped Classical PowerSeries

namespace SemialgMoments.ThmE.Analytic

open SemialgMoments.Monodromy SemialgMoments.DiffWr SemialgMoments.PSEval
open OAI.NumberTheory.Transcendence Problem26

/-- **A relation between series holds for the sums on the disc.** -/
theorem series_rel_rev {f : ℂ⟦X⟧} {ρ : ℝ} (hρ : 0 < ρ) (hf : AbsConv f ρ) {m : ℕ}
    (P : Fin (m + 1) → Polynomial ℂ) (hrel : ∑ k, (P k : ℂ⟦X⟧) * Concrete.dt k f = 0)
    {t : ℂ} (ht : t ∈ ball (0 : ℂ) ρ) :
    ∑ k, (P k).eval t * iteratedDeriv k (PSEval.eval f) t = 0 := by
  set G : ℂ → ℂ := fun t => ∑ k, (P k).eval t * iteratedDeriv k (PSEval.eval f) t with hGdef
  have han : AnalyticOnNhd ℂ (PSEval.eval f) (ball 0 ρ) := Monodromy.analyticOnNhd_eval hf
  have hG : AnalyticOnNhd ℂ G (ball 0 ρ) := fun t ht => by
    have hk : ∀ k : Fin (m + 1), AnalyticAt ℂ (fun t => (P k).eval t * iteratedDeriv k (PSEval.eval f) t) t :=
      fun k => ((P k).differentiable.analyticAt t).mul (by
        rw [iteratedDeriv_eq_iterate]; exact (han.iterated_deriv k) t ht)
    have := Finset.analyticAt_sum (N := Finset.univ) (fun k _ => hk k)
    convert this using 1
    funext t; simp [G]
  obtain ⟨C, hC⟩ := gbnd_of_absConv hρ hf
  have hR : 0 ≤ ρ⁻¹ := by positivity
  set r := ρ / 2 ^ (m + 1)
  have hr : 0 < r := by positivity
  have hrk : ∀ k : Fin (m + 1), r * (2 ^ (k : ℕ) * ρ⁻¹) < 1 := by
    intro k
    have hk : (2 : ℝ) ^ (k : ℕ) < 2 ^ (m + 1) := pow_lt_pow_right₀ (by norm_num) (by omega)
    calc r * (2 ^ (k : ℕ) * ρ⁻¹) = 2 ^ (k : ℕ) / 2 ^ (m + 1) := by
          simp only [r]; field_simp
      _ < 1 := (div_lt_one (by positivity)).2 hk
  have hrρ : r ≤ ρ := by
    simp only [r]; rw [div_le_iff₀ (by positivity)]
    nlinarith [one_le_pow₀ (show (1 : ℝ) ≤ 2 by norm_num) (n := m + 1)]
  choose Ck hCk using fun k : Fin (m + 1) => GBnd.dt' hR hC k
  have habs : ∀ k : Fin (m + 1), AbsConv (Concrete.dt k f) r := fun k =>
    (hCk k).absConv hr.le (hrk k) (by positivity)
  have habs' : ∀ k ∈ (Finset.univ : Finset (Fin (m + 1))),
      AbsConv ((P k : ℂ⟦X⟧) * Concrete.dt k f) r :=
    fun k _ => (AbsConv.polynomial hr.le _).mul hr.le (habs k)
  -- `G` vanishes near `0`
  have hnear : G =ᶠ[𝓝 0] 0 := by
    filter_upwards [ball_mem_nhds (0 : ℂ) hr] with s hs
    have hs' : ‖s‖ < r := mem_ball_zero_iff.1 hs
    have h0 := congrArg (fun F => PSEval.eval F s) hrel
    rw [PSEval.eval_sum hr.le hs'.le _ _ habs', PSEval.eval_zero] at h0
    rw [Pi.zero_apply, ← h0]
    simp only [G]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [PSEval.eval_mul hr.le (AbsConv.polynomial hr.le _) (habs k) hs'.le,
      PSEval.eval_polynomial hr.le _ hs'.le,
      hC.iteratedDeriv_eval k hR s ?_]
    calc ‖s‖ * (2 ^ (k : ℕ) * ρ⁻¹) ≤ r * (2 ^ (k : ℕ) * ρ⁻¹) :=
          mul_le_mul_of_nonneg_right hs'.le (by positivity)
      _ < 1 := hrk k
  exact hG.eqOn_zero_of_preconnected_of_eventuallyEq_zero (convex_ball 0 ρ).isPreconnected
    (mem_ball_self hρ) hnear ht

theorem map_dt (σ : ℂ →+* ℂ) (f : ℂ⟦X⟧) (k : ℕ) :
    PowerSeries.map σ (Concrete.dt k f) = Concrete.dt k (PowerSeries.map σ f) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [Concrete.dt, Function.iterate_succ_apply'] at ih ⊢
    rw [← ih]
    ext n
    rw [PowerSeries.coeff_map, PowerSeries.coeff_derivative, PowerSeries.coeff_derivative,
      PowerSeries.coeff_map, map_mul, map_add, map_natCast, map_one]

section Desc

variable {S : Set ℂ} (hS : S.Finite) {τ : ℝ}

local notation "FNτ" => FN (t₀ := (τ : ℂ)) hS
local notation "NRτ" => NR (τ : ℂ) hS
local notation "ιN" => algebraMap NRτ FNτ

theorem dF_iter_ι (i : ℕ) (x : NRτ) : (dfN hS (τ := τ)).δ^[i] (ιN x) = ιN (dN hS i x) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply', ih, dfN_apply, dF_ι]
    simp only [dN, Function.iterate_succ_apply']

theorem rep_zero_NR : rep ((0 : NRτ) : O S (τ : ℂ)) =ᶠ[𝓝 (τ : ℂ)] 0 := Germ.coe_eq.1 (rep_coe 0)

/-- Clearing the denominators of an operator. -/
theorem exists_clear (P : (RatFunc ℂ)[X]) :
    ∃ (q : ℂ[X]) (p : ℕ → ℂ[X]), q ≠ 0 ∧ ∀ i, algebraMap ℂ[X] (RatFunc ℂ) q * P.coeff i =
      algebraMap ℂ[X] (RatFunc ℂ) (p i) := by
  choose pp qq hqq hpq using fun i => IsFractionRing.div_surjective (A := ℂ[X]) (P.coeff i)
  set N := P.natDegree
  set q : ℂ[X] := ∏ j ∈ Finset.range (N + 1), qq j
  have hq0 : ∀ j, qq j ≠ 0 := fun j => nonZeroDivisors.ne_zero (hqq j)
  have hqF : ∀ j, algebraMap ℂ[X] (RatFunc ℂ) (qq j) ≠ 0 := fun j =>
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (hqq j)
  refine ⟨q, fun i => if i ≤ N then pp i * ∏ j ∈ (Finset.range (N + 1)).erase i, qq j else 0,
    Finset.prod_ne_zero_iff.2 fun j _ => hq0 j, fun i => ?_⟩
  dsimp only
  split_ifs with hi
  · rw [← hpq i, show q = qq i * ∏ j ∈ (Finset.range (N + 1)).erase i, qq j from
      (Finset.mul_prod_erase _ _ (Finset.mem_range.2 (Nat.lt_succ_of_le hi))).symm]
    simp only [map_mul, map_prod]
    have := hqF i
    field_simp
  · rw [coeff_eq_zero_of_natDegree_lt (by omega), mul_zero, map_zero]

/-- **The power series step of Lemma descent.** -/
theorem opApp_map_τσ {g : ℂ⟦X⟧} {ρ : ℝ} (hρ : ‖(τ : ℂ)‖ < ρ) (hg : AbsConv g ρ) (x : NRτ)
    (hx : rep (x : O S (τ : ℂ)) =ᶠ[𝓝 (τ : ℂ)] PSEval.eval g) (σ : ℂ ≃+* ℂ)
    (hgσ : PowerSeries.map (σ : ℂ →+* ℂ) g = g) (P : (RatFunc ℂ)[X])
    (hP : opApp (dfN hS (τ := τ)) (ψ hS (τ := τ)) P (ιN x) = 0) :
    opApp (dfN hS (τ := τ)) (ψ hS (τ := τ)) (P.map (τσ σ : RatFunc ℂ →+* RatFunc ℂ)) (ιN x) = 0 := by
  have hρ0 : 0 < ρ := lt_of_le_of_lt (norm_nonneg _) hρ
  obtain ⟨q, p, hq0, hqp⟩ := exists_clear P
  set N := P.natDegree
  set p' : Fin (N + 1) → ℂ[X] := fun k => p k
  set pσ : Fin (N + 1) → ℂ[X] := fun k => (p k).map (σ : ℂ →+* ℂ)
  -- the operator after clearing denominators
  have hclear : ∀ (Q : (RatFunc ℂ)[X]) (r : ℂ[X]) (pp : Fin (Q.natDegree + 1) → ℂ[X]),
      (∀ k : Fin (Q.natDegree + 1), algebraMap ℂ[X] (RatFunc ℂ) r * Q.coeff k =
        algebraMap ℂ[X] (RatFunc ℂ) (pp k)) →
      ψ hS (τ := τ) (algebraMap ℂ[X] (RatFunc ℂ) r) * opApp (dfN hS) (ψ hS) Q (ιN x) =
        ιN (∑ k, polyN hS (pp k) * dN hS k x) := by
    intro Q r pp hpp
    rw [opApp_eq_range, Finset.mul_sum, ← Fin.sum_univ_eq_sum_range
      (fun a => ψ hS (τ := τ) (algebraMap ℂ[X] (RatFunc ℂ) r) *
        (ψ hS (Q.coeff a) * (dfN hS).δ^[a] (ιN x))), map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← mul_assoc, ← map_mul, hpp k, ψ_algebraMap, dF_iter_ι, map_mul]
    rfl
  have h1 := hclear P q p' (fun k => hqp k)
  rw [hP, mul_zero] at h1
  have h2 : (∑ k, polyN hS (p' k) * dN hS k x : NRτ) = 0 :=
    (IsFractionRing.injective NRτ FNτ) (by rw [← h1, map_zero])
  -- the relation for the series
  have h3 : (fun t => ∑ k, (p' k).eval t * iteratedDeriv k (PSEval.eval g) t) =ᶠ[𝓝 (τ : ℂ)] 0 := by
    have := rep_poly_rel hS p' x hx
    rw [h2] at this
    exact this.symm.trans (rep_zero_NR hS)
  have h4 := series_rel hρ0 hg p' hρ h3
  have h5 : ∑ k, (pσ k : ℂ⟦X⟧) * Concrete.dt k g = 0 := by
    have := congrArg (PowerSeries.map (σ : ℂ →+* ℂ)) h4
    rw [map_sum, map_zero] at this
    rw [← this]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_mul, map_dt, hgσ, ← Polynomial.polynomial_map_coe]
  have h6 : (fun t => ∑ k, (pσ k).eval t * iteratedDeriv k (PSEval.eval g) t) =ᶠ[𝓝 (τ : ℂ)] 0 := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hρ)] with t ht
    exact series_rel_rev hρ0 hg pσ h5 ht
  have h7 : (∑ k, polyN hS (pσ k) * dN hS k x : NRτ) = 0 :=
    NR_ext hS ((rep_poly_rel hS pσ x hx).trans (h6.trans (rep_zero_NR hS).symm))
  -- back to the transformed operator
  have hdeg : (P.map (τσ σ : RatFunc ℂ →+* RatFunc ℂ)).natDegree = N :=
    natDegree_map_eq_of_injective (τσ σ).injective _
  have hdeg' : (P.map (τσ σ : RatFunc ℂ →+* RatFunc ℂ)).natDegree + 1 = N + 1 := by rw [hdeg]
  have h8 := hclear (P.map (τσ σ : RatFunc ℂ →+* RatFunc ℂ)) (q.map (σ : ℂ →+* ℂ))
    (fun k => pσ (Fin.cast hdeg' k)) (fun k => by
      rw [coeff_map]
      show algebraMap ℂ[X] (RatFunc ℂ) (q.map (σ : ℂ →+* ℂ)) * (τσ σ) (P.coeff k) = _
      rw [← τσ_algebraMap, ← map_mul, hqp k, τσ_algebraMap]
      rfl)
  have hsum : (∑ k : Fin ((P.map (τσ σ : RatFunc ℂ →+* RatFunc ℂ)).natDegree + 1),
      polyN hS (pσ (Fin.cast hdeg' k)) * dN hS k x : NRτ) = ∑ k, polyN hS (pσ k) * dN hS k x := by
    simp only [pσ, Fin.val_cast]
    rw [Fin.sum_univ_eq_sum_range (fun i => polyN hS ((p i).map (σ : ℂ →+* ℂ)) * dN hS i x),
      Fin.sum_univ_eq_sum_range (fun i => polyN hS ((p i).map (σ : ℂ →+* ℂ)) * dN hS i x), hdeg]
  rw [hsum, h7, map_zero] at h8
  have hqσ : ψ hS (τ := τ) (algebraMap ℂ[X] (RatFunc ℂ) (q.map (σ : ℂ →+* ℂ))) ≠ 0 := by
    rw [ψ_algebraMap]
    exact polyF_ne_zero hS ((Polynomial.map_ne_zero_iff σ.injective).2 hq0)
  exact (mul_eq_zero.1 h8).resolve_left hqσ

end Desc

/-! ### The abstract descent step -/

section Abstract

variable {k K F : Type*} [Field k] [Field K] [Field F] [Algebra k F]
variable {D : DF k F} {E : DK K} {ι : K →+* F}
variable {Γ : Type*} [Group Γ] [MulSemiringAction Γ F]
variable (H : ActHyp D E ι Γ)

include H in
/-- The span of an orbit is invariant. -/
theorem inv_span (y₀ : F) :
    Inv (Γ := Γ) (Submodule.span k (Set.range fun g : Γ => g • y₀))
      (Submodule.span k (Set.range fun g : Γ => g • y₀)) := by
  refine ⟨le_rfl, fun g x hx => ?_⟩
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨h, rfl⟩ := hy
    exact Submodule.subset_span ⟨g * h, mul_smul g h y₀⟩
  | zero => rw [smul_zero]; exact Submodule.zero_mem _
  | add a b _ _ ha hb => rw [smul_add]; exact Submodule.add_mem _ ha hb
  | smul c a _ ha =>
    rw [Algebra.smul_def, smul_mul', H.fix_k, ← Algebra.smul_def]
    exact Submodule.smul_mem _ c ha

/-- **Descent for the span of an orbit.** If every operator annihilating `y₀` still annihilates it
after applying `τ`, then `L_V` is fixed by `τ`. -/
theorem fix_of_orbit {V : Submodule k F} [FiniteDimensional k V] (y₀ : F)
    (hspan : V = Submodule.span k (Set.range fun g : Γ => g • y₀)) (hV : Inv (Γ := Γ) V V)
    {τ : K ≃+* K} (hy : ∀ P : K[X], opApp D ι P y₀ = 0 → opApp D ι (P.map (τ : K →+* K)) y₀ = 0) :
    (LU H V hV).map (τ : K →+* K) = LU H V hV := by
  refine (LU_spec H V hV).2.2.2 _ ((LU_monic H V hV).map _) ?_ ?_
  · rw [natDegree_map_eq_of_injective τ.injective, LU_natDegree]
  · have hy₀ : y₀ ∈ V := by rw [hspan]; exact Submodule.subset_span ⟨1, one_smul _ _⟩
    have h0 : opApp D ι ((LU H V hV).map (τ : K →+* K)) y₀ = 0 := by
      refine hy _ ?_
      have : y₀ ∈ kerOp D ι (LU H V hV) := by rw [LU_ker]; exact hy₀
      exact this
    conv_lhs => rw [hspan]
    rw [Submodule.span_le]
    rintro _ ⟨g, rfl⟩
    show opApp D ι _ (g • y₀) = 0
    rw [← smul_opApp H, h0, smul_zero]

end Abstract

/-! ### Lemma descent -/

section Descent

variable {S : Set ℂ} (hS : S.Finite) {τ : ℝ}

local notation "FNτ" => FN (t₀ := (τ : ℂ)) hS
local notation "NRτ" => NR (τ : ℂ) hS
local notation "ιN" => algebraMap NRτ FNτ

theorem map_series_fixed {g : ℂ⟦X⟧} (halg : ∀ n, PowerSeries.coeff n g ∈ KZ.Qbar)
    (σ : ℂ ≃ₐ[KZ.Qbar] ℂ) : PowerSeries.map (σ.toRingEquiv : ℂ →+* ℂ) g = g := by
  ext n
  rw [PowerSeries.coeff_map]
  exact σ.commutes ⟨_, halg n⟩

/-- **Lemma descent.** Let `V` be spanned by the continuations of the germ at `τ` of the sum of
a power series with algebraic coefficients. Then `L_V` and `L_{rad V}` are fixed by every
automorphism of `ℂ` over `ℚ̄`, and so their coefficients are quotients of polynomials with
algebraic coefficients. -/
theorem descent (ht₀ : (τ : ℂ) ∉ S) {g : ℂ⟦X⟧} {ρ : ℝ} (hρ : ‖(τ : ℂ)‖ < ρ) (hg : AbsConv g ρ)
    (halg : ∀ n, PowerSeries.coeff n g ∈ KZ.Qbar) (x : NRτ)
    (hx : rep (x : O S (τ : ℂ)) =ᶠ[𝓝 (τ : ℂ)] PSEval.eval g)
    (V : Submodule ℂ FNτ) [FiniteDimensional ℂ V]
    (hspan : V = Submodule.span ℂ (Set.range fun γ : Γ S (τ : ℂ) => γ • ιN x)) :
    ∃ hV : Inv (Γ := Γ S (τ : ℂ)) V V,
      (∀ σ : ℂ ≃ₐ[KZ.Qbar] ℂ,
        (LU (actHyp hS ht₀) V hV).map (τσ σ.toRingEquiv : RatFunc ℂ →+* RatFunc ℂ) =
          LU (actHyp hS ht₀) V hV) ∧
      (∀ σ : ℂ ≃ₐ[KZ.Qbar] ℂ,
        (LU (actHyp hS ht₀) (rad (Γ := Γ S (τ : ℂ)) V) (rad_inv hV)).map
          (τσ σ.toRingEquiv : RatFunc ℂ →+* RatFunc ℂ) =
          LU (actHyp hS ht₀) (rad (Γ := Γ S (τ : ℂ)) V) (rad_inv hV)) := by
  have hV : Inv (Γ := Γ S (τ : ℂ)) V V := by rw [hspan]; exact inv_span (actHyp hS ht₀) _
  have hfix : ∀ σ : ℂ ≃ₐ[KZ.Qbar] ℂ,
      (LU (actHyp hS ht₀) V hV).map (τσ σ.toRingEquiv : RatFunc ℂ →+* RatFunc ℂ) =
        LU (actHyp hS ht₀) V hV := fun σ =>
    fix_of_orbit (actHyp hS ht₀) _ hspan hV fun P hP =>
      opApp_map_τσ hS hρ hg x hx σ.toRingEquiv (map_series_fixed halg σ) P hP
  exact ⟨hV, hfix, fun σ => descent_rad (actHyp hS ht₀) hV (commutes_τσ hS _) (hfix σ)⟩

/-- **Lemma descent, coefficients.** The coefficients of `L_V` and `L_{rad V}` lie in `ℚ̄(t)`. -/
theorem descent_coeff (ht₀ : (τ : ℂ) ∉ S) {g : ℂ⟦X⟧} {ρ : ℝ} (hρ : ‖(τ : ℂ)‖ < ρ)
    (hg : AbsConv g ρ) (halg : ∀ n, PowerSeries.coeff n g ∈ KZ.Qbar) (x : NRτ)
    (hx : rep (x : O S (τ : ℂ)) =ᶠ[𝓝 (τ : ℂ)] PSEval.eval g)
    (V : Submodule ℂ FNτ) [FiniteDimensional ℂ V]
    (hspan : V = Submodule.span ℂ (Set.range fun γ : Γ S (τ : ℂ) => γ • ιN x)) :
    Inv (Γ := Γ S (τ : ℂ)) V V ∧ ∀ U, ∀ hU : Inv (Γ := Γ S (τ : ℂ)) V U,
      (U = V ∨ U = rad (Γ := Γ S (τ : ℂ)) V) → ∀ n,
      ∃ p q : ℂ[X], q ≠ 0 ∧ (∀ i, p.coeff i ∈ KZ.Qbar) ∧ (∀ i, q.coeff i ∈ KZ.Qbar) ∧
        (LU (actHyp hS ht₀) U hU).coeff n =
          algebraMap ℂ[X] (RatFunc ℂ) p / algebraMap ℂ[X] (RatFunc ℂ) q := by
  obtain ⟨hV, h1, h2⟩ := descent hS ht₀ hρ hg halg x hx V hspan
  refine ⟨hV, fun U hU hUV n => qbar_of_fixed _ fun σ => ?_⟩
  have key : (LU (actHyp hS ht₀) U hU).map (τσ σ.toRingEquiv : RatFunc ℂ →+* RatFunc ℂ) =
      LU (actHyp hS ht₀) U hU := by
    rcases hUV with rfl | rfl
    · exact h1 σ
    · exact h2 σ
  have := congrArg (fun P => P.coeff n) key
  simpa [coeff_map] using this

end Descent

end SemialgMoments.ThmE.Analytic
