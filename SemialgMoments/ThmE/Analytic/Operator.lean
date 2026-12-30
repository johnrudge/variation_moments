module

public import SemialgMoments.ThmE.Analytic.NilsDeriv
public import SemialgMoments.ThmE.Analytic.Artin
public import SemialgMoments.ThmE.Analytic.NilsRing

/-!
# Differential operators from finite monodromy orbits

* `contMap_derivO`: continuation commutes with `d/dt`.
* `exists_operator`: if `v_1, …, v_m ∈ NR` span a `ℂ`-space which is stable under every
  continuation, there are rational functions `a_0, …, a_m`, not all zero, with
  `∑ a_k ∂^k v_i = 0` for all `i` (the step "Differential equations" of Lemma special; via
  Lemma invariants(2) instead of the Wronskian).
-/

@[expose] public section
noncomputable section

open Filter Topology Set Complex
open scoped Classical

namespace SemialgMoments.ThmE.Analytic

open SemialgMoments.Monodromy

variable {S : Set ℂ} {t₀ : ℂ}

/-- **Continuation commutes with `d/dt`.** -/
theorem contMap_derivO (γ : Loop S t₀) (φ : O S t₀) :
    Analytic.contMap γ (derivO φ) = derivO (Analytic.contMap γ φ) := by
  obtain ⟨hF, hF0⟩ := contFam_spec γ φ
  have hD := hF.deriv
  have h0 : (fun t => _root_.deriv (contFam γ φ t)) 0 =ᶠ[𝓝 t₀] rep (derivO φ) :=
    (hF0.deriv).trans (rep_derivO φ).symm
  rw [eq_mk (derivO φ), contMap_eq γ (rep_cont (derivO φ)) hD h0, eq_mk (contMap γ φ)]
  apply mk_eq_mk
  have e2 : rep (contMap γ φ) =ᶠ[𝓝 t₀] contFam γ φ 1 :=
    rep_mk (cont_end γ (rep_cont φ) (contFam_spec γ φ).1 (contFam_spec γ φ).2)
  exact (((rep_mk (rep_cont (contMap γ φ))).trans e2).deriv).symm

theorem O_ext {φ ψ : O S t₀} (h : rep φ =ᶠ[𝓝 t₀] rep ψ) : φ = ψ := by
  rw [eq_mk φ, eq_mk ψ]; exact mk_eq_mk _ _ h

theorem derivO_add (φ ψ : O S t₀) : derivO (φ + ψ) = derivO φ + derivO ψ := by
  apply O_ext
  have ha := ((rep_cont φ).1.eventually_analyticAt).and (rep_cont ψ).1.eventually_analyticAt
  have h1 := (rep_derivO (φ + ψ)).trans (rep_add φ ψ).deriv
  filter_upwards [h1, rep_add (derivO φ) (derivO ψ), rep_derivO φ, rep_derivO ψ,
    ha.eventually_nhds] with z hz h2 h3 h4 h5
  rw [hz, h2, Pi.add_apply, h3, h4]
  obtain ⟨hφ, hψ⟩ := h5.self_of_nhds
  exact deriv_add hφ.differentiableAt hψ.differentiableAt

theorem derivO_const_mul (c : ℂ) (φ : O S t₀) :
    derivO (polyO (Polynomial.C c) * φ) = polyO (Polynomial.C c) * derivO φ := by
  apply O_ext
  have hc : rep (polyO (S := S) (t₀ := t₀) (Polynomial.C c)) =ᶠ[𝓝 t₀] fun _ => c := by
    filter_upwards [rep_mk (Cont.entire (S := S) (t₀ := t₀) (Polynomial.C c).differentiable)]
      with z hz
    rw [show polyO (S := S) (t₀ := t₀) (Polynomial.C c) = mk _ from rfl, hz]; simp
  have h1 := (rep_derivO (polyO (Polynomial.C c) * φ)).trans
    ((rep_mul _ φ).trans (hc.mul (EventuallyEq.refl _ _))).deriv
  filter_upwards [h1, rep_mul (polyO (Polynomial.C c)) (derivO φ), hc, rep_derivO φ] with
    z hz h2 h3 h4
  rw [hz, h2, Pi.mul_apply, h3, h4,
    show ((fun _ => c) * rep φ) = fun y => c * rep φ y from rfl, deriv_const_mul_field']

/-- Iterated `d/dt` on `NR`. -/
def dN (hS : S.Finite) (k : ℕ) : NR t₀ hS → NR t₀ hS := (derivN hS)^[k]

variable (hS : S.Finite)

theorem dN_coe_add (k : ℕ) (x y : NR t₀ hS) : dN hS k (x + y) = dN hS k x + dN hS k y := by
  induction k generalizing x y with
  | zero => rfl
  | succ k ih =>
    simp only [dN, Function.iterate_succ_apply'] at ih ⊢
    rw [ih]; exact Subtype.ext (derivO_add _ _)

theorem dN_const_mul (k : ℕ) (c : ℂ) (x : NR t₀ hS) :
    dN hS k (polyN hS (Polynomial.C c) * x) = polyN hS (Polynomial.C c) * dN hS k x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [dN, Function.iterate_succ_apply'] at ih ⊢
    rw [ih]; exact Subtype.ext (derivO_const_mul _ _)

theorem dN_zero' (k : ℕ) : dN hS k (0 : NR t₀ hS) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [dN, Function.iterate_succ_apply'] at ih ⊢
    rw [ih]
    have : derivO (0 : O S t₀) = 0 := by
      apply O_ext
      have h0 : rep (0 : O S t₀) =ᶠ[𝓝 t₀] 0 := Germ.coe_eq.1 (rep_coe 0)
      filter_upwards [(rep_derivO (0 : O S t₀)).trans h0.deriv, h0] with z hz hz'
      rw [hz, hz']; simp
    exact Subtype.ext this

/-- The `ℂ`-span of finitely many elements of `NR`. -/
def cSpan {m : ℕ} (v : Fin m → NR t₀ hS) : Set (NR t₀ hS) :=
  {x | ∃ c : Fin m → ℂ, x = ∑ i, polyN hS (Polynomial.C (c i)) * v i}

theorem dN_sum {m : ℕ} (k : ℕ) (v : Fin m → NR t₀ hS) (c : Fin m → ℂ) :
    dN hS k (∑ i, polyN hS (Polynomial.C (c i)) * v i) =
      ∑ i, polyN hS (Polynomial.C (c i)) * dN hS k (v i) := by
  induction (Finset.univ : Finset (Fin m)) using Finset.cons_induction with
  | empty => simp [dN_zero']
  | cons a T ha ih => rw [Finset.sum_cons, Finset.sum_cons, dN_coe_add, dN_const_mul, ih]

local notation "ι" => algebraMap (NR t₀ hS) (FN (t₀ := t₀) hS)

theorem ι_injective : Function.Injective (ι) := IsFractionRing.injective _ _

theorem gen_smul (γ : Loop S t₀) (x : NR t₀ hS) :
    FreeGroup.of γ • ι x = ι (contEquivN hS γ x) := by
  rw [smul_of, contFieldN_algebraMap]

theorem contEquivN_derivN (γ : Loop S t₀) (x : NR t₀ hS) :
    contEquivN hS γ (derivN hS x) = derivN hS (contEquivN hS γ x) :=
  Subtype.ext (contMap_derivO γ x)

/-- The action preserves `NR` and commutes with `d/dt`. -/
theorem act_NR (g : Γ S t₀) :
    (∀ x : NR t₀ hS, ∃ z, g • ι x = ι z) ∧
      ∀ x z : NR t₀ hS, g • ι x = ι z → g • ι (derivN hS x) = ι (derivN hS z) := by
  induction g using FreeGroup.induction_on with
  | one => exact ⟨fun x => ⟨x, one_smul _ _⟩, fun x z h => by
      rw [one_smul] at h ⊢; rw [ι_injective hS h]⟩
  | of γ =>
    refine ⟨fun x => ⟨_, gen_smul hS γ x⟩, fun x z h => ?_⟩
    rw [gen_smul] at h ⊢
    rw [← ι_injective hS h, contEquivN_derivN]
  | inv_of γ _ =>
    refine ⟨fun x => ⟨(contEquivN hS γ).symm x, ?_⟩, fun x z h => ?_⟩
    · rw [inv_smul_eq_iff, gen_smul, RingEquiv.apply_symm_apply]
    · rw [inv_smul_eq_iff, gen_smul] at h ⊢
      rw [ι_injective hS h, contEquivN_derivN]
  | mul g h hg hh =>
    refine ⟨fun x => ?_, fun x z hxz => ?_⟩
    · obtain ⟨y, hy⟩ := hh.1 x
      obtain ⟨w, hw⟩ := hg.1 y
      exact ⟨w, by rw [mul_smul, hy, hw]⟩
    · obtain ⟨y, hy⟩ := hh.1 x
      have h2 : g • ι y = ι z := by rw [← hy, ← mul_smul, hxz]
      rw [mul_smul, hh.2 x y hy, hg.2 y z h2]

theorem act_dN (g : Γ S t₀) (k : ℕ) (x z : NR t₀ hS) (h : g • ι x = ι z) :
    g • ι (dN hS k x) = ι (dN hS k z) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    simp only [dN, Function.iterate_succ_apply'] at ih ⊢
    exact (act_NR hS g).2 _ _ ih

/-- **Differential operators from a finite monodromy-stable span** (step "Differential
equations" of Lemma special). -/
theorem exists_operator (ht₀ : t₀ ∉ S) {m : ℕ} (v : Fin m → NR t₀ hS)
    (hV : ∀ (g : Γ S t₀) (x : NR t₀ hS), x ∈ cSpan hS v → ∃ y ∈ cSpan hS v, g • ι x = ι y) :
    ∃ a : Fin (m + 1) → FN (t₀ := t₀) hS, a ≠ 0 ∧ (∀ k, a k ∈ KN (t₀ := t₀) hS) ∧
      ∀ x ∈ cSpan hS v, ∑ k, a k * ι (dN hS k x) = 0 := by
  -- the relation space
  let M : Submodule (FN (t₀ := t₀) hS) (Fin (m + 1) → FN (t₀ := t₀) hS) :=
    { carrier := {a | ∀ x ∈ cSpan hS v, ∑ k, a k * ι (dN hS k x) = 0}
      zero_mem' := fun x _ => by simp
      add_mem' := fun {a b} ha hb x hx => by
        simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, ha x hx, hb x hx, add_zero]
      smul_mem' := fun c a ha x hx => by
        simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, ha x hx, mul_zero] }
  have hM : ∀ g : Γ S t₀, ∀ a ∈ M, (fun k => g • a k) ∈ M := by
    intro g a ha x hx
    obtain ⟨y, hy, hxy⟩ := hV g⁻¹ x hx
    have hk : ∀ k, g • ι (dN hS k y) = ι (dN hS k x) := by
      intro k
      have := act_dN hS g⁻¹ k x y hxy
      rw [inv_smul_eq_iff] at this; exact this.symm
    have := congrArg (fun z => g • z) (ha y hy)
    simp only [smul_zero, Finset.smul_sum, smul_mul', hk] at this
    exact this
  have hne : M ≠ ⊥ := by
    -- `m + 1` vectors in `FN^m` are dependent
    set w : Fin (m + 1) → (Fin m → FN (t₀ := t₀) hS) := fun k i => ι (dN hS k (v i))
    have hdep : ¬ LinearIndependent (FN (t₀ := t₀) hS) w := by
      intro hli
      have := hli.fintype_card_le_finrank
      simp at this
    obtain ⟨a, ha, i0, hi0⟩ := Fintype.not_linearIndependent_iff.1 hdep
    intro hbot
    have haM : a ∈ M := by
      rintro x ⟨c, rfl⟩
      simp only [dN_sum, map_sum, map_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun i _ => ?_
      have := congrFun ha i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, w] at this
      calc ∑ k, a k * (ι (polyN hS (Polynomial.C (c i))) * ι (dN hS k (v i)))
          = ι (polyN hS (Polynomial.C (c i))) * ∑ k, a k * ι (dN hS k (v i)) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
        _ = 0 := by rw [this, mul_zero]
    rw [hbot] at haM
    exact hi0 (congrFun ((Submodule.mem_bot _).1 haM) i0)
  have hK : ∀ x : FN (t₀ := t₀) hS, (∀ γ : Γ S t₀, γ • x = x) ↔ x ∈ KN (t₀ := t₀) hS :=
    fun x => ⟨fixedN hS ht₀ x, fun hx γ => fixKN hS γ x hx⟩
  obtain ⟨a, haM, ha0, haK⟩ := exists_fixed_vector (KN hS) hK M hM hne
  exact ⟨a, ha0, haK, haM⟩

end SemialgMoments.ThmE.Analytic
