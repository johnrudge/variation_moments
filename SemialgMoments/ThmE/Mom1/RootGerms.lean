module

public import SemialgMoments.ThmE.Mom1.LogStab

/-!
# The root germs at a regular point

At a regular point `t₀` of `p` the root germs `RootN p` form a finite set `rootSet` whose
values at `t₀` are the roots of `p(t₀, ·)` (`image_rootSet`), one each, so there are
`natDegree (p(t₀, ·))` of them (`card_rootSet`). Near `t₀` they stay roots and stay distinct.
We also evaluate polynomials over `ℂ[t]` at germs (`evalN`).
-/

@[expose] public section
noncomputable section

open Filter Topology Set Complex Polynomial
open scoped Classical

namespace SemialgMoments.ThmE.Mom1

open SemialgMoments.Monodromy SemialgMoments.ThmE.Analytic SemialgMoments.ThmE.LogN

variable {S : Set ℂ} {t₀ : ℂ} {p : ℂ[X][X]} (hS : S.Finite)

/-- Polynomials as a ring homomorphism into the Nilsson ring. -/
def polyNHom : ℂ[X] →+* NR t₀ hS where
  toFun := polyN hS
  map_one' := polyN_one' hS
  map_mul' := polyN_mul hS
  map_zero' := polyN_zero' hS
  map_add' := polyN_add hS

/-- Evaluation of `P(t, x)` at a germ `x`. -/
def evalN (P : ℂ[X][X]) (x : NR t₀ hS) : NR t₀ hS := P.eval₂ (polyNHom hS) x

theorem rep_evalN (P : ℂ[X][X]) (x : NR t₀ hS) :
    rep ((evalN hS P x : NR t₀ hS) : O S t₀) =ᶠ[𝓝 t₀]
      fun z => (spec P z).eval (rep (x : O S t₀) z) := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ =>
    have e : evalN hS (P + Q) x = evalN hS P x + evalN hS Q x := eval₂_add _ _
    rw [e]
    filter_upwards [rep_add ((evalN hS P x : NR t₀ hS) : O S t₀) (evalN hS Q x : NR t₀ hS),
      hP, hQ] with z a b c
    rw [show ((evalN hS P x + evalN hS Q x : NR t₀ hS) : O S t₀) =
      (evalN hS P x : O S t₀) + (evalN hS Q x : O S t₀) from rfl, a]
    simp [spec, b, c]
  | monomial n a =>
    have e : evalN hS (monomial n a) x = polyN hS a * x ^ n := eval₂_monomial _ _
    rw [e]
    have hpow : ∀ k : ℕ, rep (((x ^ k : NR t₀ hS)) : O S t₀) =ᶠ[𝓝 t₀]
        fun z => rep (x : O S t₀) z ^ k := by
      intro k
      induction k with
      | zero =>
        have : rep ((1 : NR t₀ hS) : O S t₀) =ᶠ[𝓝 t₀] 1 := Germ.coe_eq.1 (rep_coe 1)
        simp only [pow_zero]; exact this
      | succ k ih =>
        filter_upwards [rep_mul ((x ^ k : NR t₀ hS) : O S t₀) (x : O S t₀), ih] with z a b
        rw [pow_succ, show ((x ^ k * x : NR t₀ hS) : O S t₀) =
          ((x ^ k : NR t₀ hS) : O S t₀) * (x : O S t₀) from rfl, a]
        simp only [Pi.mul_apply, b, pow_succ]
    filter_upwards [rep_mul ((polyN hS a : NR t₀ hS) : O S t₀) ((x ^ n : NR t₀ hS) : O S t₀),
      rep_polyN' hS a, hpow n] with z h1 h2 h3
    rw [show ((polyN hS a * x ^ n : NR t₀ hS) : O S t₀) =
      ((polyN hS a : NR t₀ hS) : O S t₀) * ((x ^ n : NR t₀ hS) : O S t₀) from rfl, h1]
    simp only [Pi.mul_apply, h2, h3, spec, Polynomial.map_monomial, eval_monomial, coe_evalRingHom]

theorem contEquivN_evalN (γ : Loop S t₀) (P : ℂ[X][X]) (x : NR t₀ hS) :
    contEquivN hS γ (evalN hS P x) = evalN hS P (contEquivN hS γ x) := by
  have h : ((contEquivN hS γ : NR t₀ hS ≃+* NR t₀ hS) : NR t₀ hS →+* NR t₀ hS).comp
      (polyNHom hS) = polyNHom hS := by
    ext a
    · exact congrArg Subtype.val (congrArg Subtype.val (contEquivN_polyN hS γ (C a)))
    · exact congrArg Subtype.val (congrArg Subtype.val (contEquivN_polyN hS γ X))
  have := Polynomial.hom_eval₂ P (polyNHom hS)
    ((contEquivN hS γ : NR t₀ hS ≃+* NR t₀ hS) : NR t₀ hS →+* NR t₀ hS) x
  rw [h] at this
  exact this

/-! ### The root germs -/

/-- The finite set of root germs at a regular point. -/
def rootSet (h₀ : t₀ ∈ Regular p) : Finset (NR t₀ hS) := (rootN_finite hS h₀).toFinset

theorem mem_rootSet {h₀ : t₀ ∈ Regular p} {ρ : NR t₀ hS} :
    ρ ∈ rootSet hS h₀ ↔ ρ ∈ RootN hS p := Set.Finite.mem_toFinset _

theorem image_rootSet (hreg : (Regular p)ᶜ ⊆ S) (ht₀ : t₀ ∉ S) (h₀ : t₀ ∈ Regular p) :
    (rootSet hS h₀).image (fun ρ : NR t₀ hS => rep (ρ : O S t₀) t₀) = (spec p t₀).roots.toFinset := by
  have hp : spec p t₀ ≠ 0 := spec_ne_zero h₀.1
  ext w
  simp only [Finset.mem_image, mem_rootSet, Multiset.mem_toFinset, mem_roots hp, IsRoot.def]
  constructor
  · rintro ⟨ρ, hρ, rfl⟩; exact hρ.self_of_nhds
  · intro hw
    have hd : (spec p t₀).derivative.eval w ≠ 0 := by
      have := h₀.2.aeval_derivative_ne_zero (x := w) (by rwa [coe_aeval_eq_eval])
      rwa [coe_aeval_eq_eval] at this
    obtain ⟨g, hg, hgw, hroot⟩ := exists_analytic_root hw hd
    refine ⟨algN hS hreg ht₀ hg hroot, ?_, ?_⟩
    · have h1 := rep_mk (cont_of_root hreg ht₀ hg hroot)
      show ∀ᶠ z in 𝓝 t₀, _
      filter_upwards [h1, hroot] with z a b
      rw [show ((algN hS hreg ht₀ hg hroot : NR t₀ hS) : O S t₀) =
        Analytic.mk (cont_of_root hreg ht₀ hg hroot) from rfl, a]; exact b
    · have h1 := rep_mk (cont_of_root hreg ht₀ hg hroot)
      rw [show ((algN hS hreg ht₀ hg hroot : NR t₀ hS) : O S t₀) =
        Analytic.mk (cont_of_root hreg ht₀ hg hroot) from rfl, h1.self_of_nhds, hgw]

theorem card_rootSet (hreg : (Regular p)ᶜ ⊆ S) (ht₀ : t₀ ∉ S) (h₀ : t₀ ∈ Regular p) :
    (rootSet hS h₀).card = (spec p t₀).natDegree := by
  rw [← Finset.card_image_of_injOn (fun a ha b hb e =>
    root_injOn hS h₀ (mem_rootSet hS |>.1 ha) (mem_rootSet hS |>.1 hb) e),
    image_rootSet hS hreg ht₀ h₀, Multiset.toFinset_card_of_nodup (nodup_roots h₀.2),
    IsAlgClosed.card_roots_eq_natDegree]

theorem eventually_root (h₀ : t₀ ∈ Regular p) :
    ∀ᶠ z in 𝓝 t₀, ∀ ρ ∈ rootSet hS h₀, (spec p z).eval (rep (ρ : O S t₀) z) = 0 :=
  (eventually_all_finset _).2 fun ρ hρ => (mem_rootSet hS).1 hρ

theorem eventually_injOn (h₀ : t₀ ∈ Regular p) :
    ∀ᶠ z in 𝓝 t₀, Set.InjOn (fun ρ : NR t₀ hS => rep (ρ : O S t₀) z) (rootSet hS h₀) := by
  have h : ∀ q ∈ rootSet hS h₀ ×ˢ rootSet hS h₀, ∀ᶠ z in 𝓝 t₀,
      q.1 ≠ q.2 → rep (q.1 : O S t₀) z ≠ rep (q.2 : O S t₀) z := by
    rintro ⟨a, b⟩ hq
    rw [Finset.mem_product] at hq
    by_cases hab : a = b
    · exact Eventually.of_forall fun _ h => absurd hab h
    have hne : rep (a : O S t₀) t₀ ≠ rep (b : O S t₀) t₀ := fun e =>
      hab (root_injOn hS h₀ ((mem_rootSet hS).1 hq.1) ((mem_rootSet hS).1 hq.2) e)
    have hc : ContinuousAt (fun z => rep (a : O S t₀) z - rep (b : O S t₀) z) t₀ :=
      (rep_cont _).1.continuousAt.sub (rep_cont _).1.continuousAt
    filter_upwards [hc.eventually_ne (sub_ne_zero.2 hne)] with z hz _ e
    exact hz (sub_eq_zero.2 e)
  filter_upwards [(eventually_all_finset _).2 h] with z hz a ha b hb e
  by_contra hab
  exact hz (a, b) (Finset.mem_product.2 ⟨ha, hb⟩) hab e

end SemialgMoments.ThmE.Mom1
