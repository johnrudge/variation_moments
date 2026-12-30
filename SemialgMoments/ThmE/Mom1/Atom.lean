module

public import SemialgMoments.ThmE.Mom1.RootGerms
public import SemialgMoments.ThmE.Mom1.Formula

/-!
# Lemma complexdata for the one-variable moment series

`atomData_moment_one`: the moment series `G_{f,h}` of a non-constant `f` in one variable has the
data of Lemma complexdata. By `moment_formula`, near `t₀` its sum is a Laurent polynomial in `t`
plus `∑_ρ c(ρ) (log (ρ - 1) - log ρ + κ_ρ)` over the root germs `ρ` of `1 - t F`, with algebraic
coefficients `c(ρ)`. Continuation permutes the root germs and shifts the logarithms by
constants, so the span of the products of `{q₀, c(ρ)}` and `{1, log ρ, log (ρ - 1)}` is stable.
-/

@[expose] public section
noncomputable section

open Filter Topology Set Complex Polynomial
open scoped Classical

namespace SemialgMoments.ThmE.Mom1

open SemialgMoments.Monodromy SemialgMoments.ThmE.Analytic SemialgMoments.ThmE.LogN
  SemialgMoments.ThmE.Concrete SemialgMoments.PSEval

variable {S : Set ℂ} {t₀ : ℂ} (hS : S.Finite)

/-! ### Germs -/

/-- The germ of an element of the Nilsson ring. -/
def toGerm : NR t₀ hS →+* Germ (𝓝 t₀) ℂ := (O S t₀).subtype.comp (NR t₀ hS).subtype

theorem toGerm_eq_iff {x : NR t₀ hS} {f : ℂ → ℂ} :
    toGerm hS x = (f : Germ (𝓝 t₀) ℂ) ↔ rep (x : O S t₀) =ᶠ[𝓝 t₀] f := by
  rw [← Germ.coe_eq]
  show ((x : O S t₀) : Germ (𝓝 t₀) ℂ) = _ ↔ _
  rw [← rep_coe (x : O S t₀)]

theorem toGerm_of {x : NR t₀ hS} {f : ℂ → ℂ} (h : rep (x : O S t₀) =ᶠ[𝓝 t₀] f) :
    toGerm hS x = (f : Germ (𝓝 t₀) ℂ) := (toGerm_eq_iff hS).2 h

theorem toGerm_polyN (P : ℂ[X]) : toGerm hS (polyN hS P) = ((fun z => P.eval z : ℂ → ℂ) : Germ (𝓝 t₀) ℂ) :=
  toGerm_of hS (rep_polyN' hS P)

/-- A shifted logarithm. -/
theorem shift_of_exp {f g : ℂ → ℂ} {a : ℂ} (hf : ContinuousAt f a) (hg : ContinuousAt g a)
    (h : ∀ᶠ z in 𝓝 a, cexp (f z) = cexp (g z)) : f =ᶠ[𝓝 a] fun z => g z + (f a - g a) := by
  have hc : cexp (f a - g a) = 1 := by
    rw [Complex.exp_sub, h.self_of_nhds, div_self (Complex.exp_ne_zero _)]
  refine eventuallyEq_of_exp hf (hg.add continuousAt_const) ?_ (by ring)
  filter_upwards [h] with z hz
  rw [hz, Complex.exp_add, hc, mul_one]

/-! ### Polynomial facts -/

theorem eval_coeff_zero (q : ℂ[X][X]) (z : ℂ) : (q.coeff 0).eval z = (spec q z).eval 0 := by
  rw [← coeff_zero_eq_eval_zero]; simp [spec, coeff_map]

theorem coeff_zero_Bp (G : ℂ[X]) (z : ℂ) : ((Bp G).coeff 0).eval z = 1 - z * G.eval 0 := by
  rw [eval_coeff_zero, spec_Bp]; simp

theorem spec_Bp_comp (F : ℂ[X]) (z w : ℂ) :
    (spec (Bp (F.comp (X + C 1))) z).eval (w - 1) = (spec (Bp F) z).eval w := by
  rw [spec_Bp, spec_Bp]; simp

theorem finite_one_sub (c : ℂ) : {z : ℂ | 1 - z * c = 0}.Finite :=
  (Set.finite_singleton c⁻¹).subset fun z hz =>
    eq_inv_of_mul_eq_one_left (sub_eq_zero.1 hz).symm

theorem spec_Du_eq_prod {F : ℂ[X]} (hd : 0 < F.natDegree) {t : ℂ} (ht : t ≠ 0) {s : Finset ℂ}
    (hroot : ∀ ξ ∈ s, t * F.eval ξ = 1) (hcard : s.card = F.natDegree) :
    spec (Du F) t⁻¹ = ∏ ξ ∈ s, (X - C ξ) := by
  have hm : (spec (Du F) t⁻¹).Monic := (Du_monic hd).map _
  have hdeg : (spec (Du F) t⁻¹).natDegree = F.natDegree := by
    rw [spec, (Du_monic hd).natDegree_map, natDegree_Du hd]
  have hle : s.val ≤ (spec (Du F) t⁻¹).roots := by
    rw [Multiset.le_iff_subset s.nodup]
    intro ξ hξ
    rw [mem_roots hm.ne_zero, IsRoot.def, spec_Du]
    have : F.eval ξ = t⁻¹ := eq_inv_of_mul_eq_one_right (hroot ξ hξ)
    simp [this]
  have heq : s.val = (spec (Du F) t⁻¹).roots :=
    Multiset.eq_of_le_of_card_le hle (by
      rw [Finset.card_val, hcard, ← hdeg]; exact card_roots' _)
  have hc : Multiset.card (spec (Du F) t⁻¹).roots = (spec (Du F) t⁻¹).natDegree := by
    rw [← heq, Finset.card_val, hcard, hdeg]
  rw [← prod_multiset_X_sub_C_of_monic_of_roots_card_eq hm hc, ← heq, Finset.prod_eq_multiset_prod]

theorem natDegree_spec_Bp {F : ℂ[X]} (hd : 0 < F.natDegree) {t : ℂ} (ht : t ≠ 0) :
    (spec (Bp F) t).natDegree = F.natDegree := by
  rw [spec_Bp, natDegree_sub_eq_right_of_natDegree_lt] <;> rw [natDegree_C_mul ht]
  simpa using hd

theorem one_lt_norm_of_root {F : ℂ[X]} {t ξ : ℂ} (ht : ‖t‖ * pbound F < 1)
    (h : t * F.eval ξ = 1) : 1 < ‖ξ‖ := by
  by_contra hle
  push Not at hle
  have h1 : ‖t * F.eval ξ‖ < 1 := by
    rw [norm_mul]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (norm_eval_le hle) (norm_nonneg _)) ht
  rw [h] at h1; simp at h1

theorem gBnd_moment_one (f h : MvPolynomial (Fin 1) ℂ) :
    GBnd (pbound (F1 h)) (pbound (F1 f)) (momentSeries 1 f h) := by
  intro N
  rw [momentSeries, PowerSeries.coeff_mk, cubeMoment_one]
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
    (C := pbound (F1 f) ^ N * pbound (F1 h))
    (f := fun y : ℝ => (F1 f).eval (y : ℂ) ^ N * (F1 h).eval (y : ℂ)) (fun y hy => by
      have hy' := norm_ofReal_le (uIoc_subset_uIcc hy)
      rw [norm_mul, norm_pow]
      exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (norm_eval_le hy') N)
        (norm_eval_le hy') (norm_nonneg _) (pow_nonneg (pbound_nonneg _) _))
  simpa [mul_comm] using this

/-! ### Germ arithmetic -/

theorem rep_addN (x y : NR t₀ hS) :
    rep ((x + y : NR t₀ hS) : O S t₀) =ᶠ[𝓝 t₀] fun z => rep (x : O S t₀) z + rep (y : O S t₀) z :=
  rep_add (x : O S t₀) (y : O S t₀)

theorem rep_mulN (x y : NR t₀ hS) :
    rep ((x * y : NR t₀ hS) : O S t₀) =ᶠ[𝓝 t₀] fun z => rep (x : O S t₀) z * rep (y : O S t₀) z :=
  rep_mul (x : O S t₀) (y : O S t₀)

theorem rep_oneN : rep ((1 : NR t₀ hS) : O S t₀) =ᶠ[𝓝 t₀] fun _ => 1 :=
  Germ.coe_eq.1 (rep_coe 1)

theorem rep_subN (x y : NR t₀ hS) :
    rep ((x - y : NR t₀ hS) : O S t₀) =ᶠ[𝓝 t₀] fun z => rep (x : O S t₀) z - rep (y : O S t₀) z := by
  have h := rep_add (x : O S t₀) ((-y : NR t₀ hS) : O S t₀)
  have h2 := rep_neg (y : O S t₀)
  rw [show ((x - y : NR t₀ hS) : O S t₀) = (x : O S t₀) + ((-y : NR t₀ hS) : O S t₀) by
    rw [sub_eq_add_neg]; rfl]
  filter_upwards [h, h2] with z a b
  rw [a, Pi.add_apply, show ((-y : NR t₀ hS) : O S t₀) = -(y : O S t₀) from rfl, b]
  simp [sub_eq_add_neg]

theorem rep_sumN {κ : Type*} (s : Finset κ) (x : κ → NR t₀ hS) :
    rep ((∑ k ∈ s, x k : NR t₀ hS) : O S t₀) =ᶠ[𝓝 t₀]
      fun z => ∑ k ∈ s, rep ((x k : NR t₀ hS) : O S t₀) z := by
  induction s using Finset.induction_on with
  | empty =>
    have : rep ((0 : NR t₀ hS) : O S t₀) =ᶠ[𝓝 t₀] 0 := Germ.coe_eq.1 (rep_coe 0)
    simp only [Finset.sum_empty]; exact this
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    filter_upwards [rep_addN hS (x a) (∑ k ∈ s, x k), ih] with z h1 h2
    rw [h1, h2, Finset.sum_insert ha]

theorem spec_map_C (P : ℂ[X]) (z : ℂ) : spec (P.map C) z = P := by
  rw [spec, Polynomial.map_map, evalC, Polynomial.map_id]

/-- An inverse germ `1/Q`. -/
theorem exists_invN {Q : ℂ[X]} (hQ : Q ≠ 0) (hsub : {z | Q.eval z = 0} ⊆ S) (ht₀ : t₀ ∉ S) :
    ∃ y : NR t₀ hS, rep (y : O S t₀) =ᶠ[𝓝 t₀] (fun z => (Q.eval z)⁻¹) ∧ y * polyN hS Q = 1 := by
  have hQt : Q.eval t₀ ≠ 0 := fun h => ht₀ (hsub h)
  have hQev : ∀ᶠ z in 𝓝 t₀, Q.eval z ≠ 0 :=
    (isOpen_ne_fun Q.continuous continuous_const).mem_nhds hQt
  have han : AnalyticAt ℂ (fun z => (Q.eval z)⁻¹) t₀ := (Q.differentiable.analyticAt _).inv hQt
  have hroot : ∀ᶠ z in 𝓝 t₀, (spec (invEqn Q) z).eval ((Q.eval z)⁻¹) = 0 := by
    filter_upwards [hQev] with z hz
    rw [spec_invEqn]; simp [hz]
  have hreg := (regular_invEqn hQ).trans hsub
  refine ⟨algN hS hreg ht₀ han hroot, rep_mk (cont_of_root hreg ht₀ han hroot), ?_⟩
  apply NR_ext hS
  filter_upwards [rep_mulN hS (algN hS hreg ht₀ han hroot) (polyN hS Q),
    rep_mk (cont_of_root hreg ht₀ han hroot), rep_polyN' hS Q, rep_oneN hS, hQev]
    with z a b c d e
  rw [a, d]
  rw [show ((algN hS hreg ht₀ han hroot : NR t₀ hS) : O S t₀) =
    Analytic.mk (cont_of_root hreg ht₀ han hroot) from rfl, b, c]
  exact inv_mul_cancel₀ e

end SemialgMoments.ThmE.Mom1
