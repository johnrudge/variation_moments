module

public import SemialgMoments.ThmE.LogN.LogNR
public import SemialgMoments.ThmE.Analytic.AlgOrbit

/-!
# Continuation of logarithms

If `exp L = g` near `t₀` for germs `L, g` of the Nilsson ring, the same holds for their
continuations along any loop (`contEquivN_exp`). Two logarithms of the same germ differ by a
constant (`log_shift`). Elements with a polynomial inverse are fixed by continuation
(`contEquivN_fixed`).
-/

@[expose] public section
noncomputable section

open Filter Topology Set Complex Polynomial
open scoped Classical

namespace SemialgMoments.ThmE.Mom1

open SemialgMoments.Monodromy SemialgMoments.ThmE.Analytic SemialgMoments.ThmE.LogN

variable {S : Set ℂ} {t₀ : ℂ} (hS : S.Finite)

theorem rep_contMap (γ : Loop S t₀) (φ : O S t₀) :
    rep (Analytic.contMap γ φ) =ᶠ[𝓝 t₀] contFam γ φ 1 :=
  rep_mk (cont_end γ (rep_cont φ) (contFam_spec γ φ).1 (contFam_spec γ φ).2)

theorem contMap_exp (γ : Loop S t₀) {L g : O S t₀}
    (h : ∀ᶠ z in 𝓝 t₀, cexp (rep L z) = rep g z) :
    ∀ᶠ z in 𝓝 t₀, cexp (rep (Analytic.contMap γ L) z) = rep (Analytic.contMap γ g) z := by
  obtain ⟨hF, hF0⟩ := contFam_spec γ L
  have h0 : (fun z => cexp (contFam γ L 0 z)) =ᶠ[𝓝 t₀] rep g := by
    filter_upwards [hF0, h] with z h1 h2; rw [h1, h2]
  have e := contMap_eq γ (rep_cont g) (IsContinuation.exp hF) h0
  rw [← eq_mk] at e
  have h1 : rep (Analytic.contMap γ g) =ᶠ[𝓝 t₀] fun z => cexp (contFam γ L 1 z) := by
    rw [e]; exact rep_mk _
  filter_upwards [rep_contMap γ L, h1] with z a b
  rw [a, b]

theorem contEquivN_exp (γ : Loop S t₀) {L g : NR t₀ hS}
    (h : ∀ᶠ z in 𝓝 t₀, cexp (rep (L : O S t₀) z) = rep (g : O S t₀) z) :
    ∀ᶠ z in 𝓝 t₀, cexp (rep ((contEquivN hS γ L : NR t₀ hS) : O S t₀) z) =
      rep ((contEquivN hS γ g : NR t₀ hS) : O S t₀) z :=
  contMap_exp γ h

/-- Two logarithms of the same germ differ by a constant. -/
theorem log_shift {L L' : NR t₀ hS}
    (h : ∀ᶠ z in 𝓝 t₀, cexp (rep (L : O S t₀) z) = cexp (rep (L' : O S t₀) z)) :
    L = L' + polyN hS (C (rep (L : O S t₀) t₀ - rep (L' : O S t₀) t₀)) := by
  set c := rep (L : O S t₀) t₀ - rep (L' : O S t₀) t₀
  have hc : cexp c = 1 := by
    rw [Complex.exp_sub, h.self_of_nhds, div_self (Complex.exp_ne_zero _)]
  have h1 : rep (L : O S t₀) =ᶠ[𝓝 t₀] fun z => rep (L' : O S t₀) z + c := by
    refine eventuallyEq_of_exp (rep_cont _).1.continuousAt
      ((rep_cont _).1.continuousAt.add continuousAt_const) ?_ (by simp [c])
    filter_upwards [h] with z hz
    rw [hz, Complex.exp_add, hc, mul_one]
  apply NR_ext hS
  refine h1.trans ?_
  have h2 := rep_add (L' : O S t₀) ((polyN hS (C c) : NR t₀ hS) : O S t₀)
  filter_upwards [h2, rep_polyN' hS (C c)] with z a b
  rw [show ((L' + polyN hS (C c) : NR t₀ hS) : O S t₀) =
    (L' : O S t₀) + ((polyN hS (C c) : NR t₀ hS) : O S t₀) from rfl, a]
  simp only [Pi.add_apply, b, eval_C]

/-- Elements with a polynomial inverse are fixed by continuation. -/
theorem contEquivN_fixed (γ : Loop S t₀) {x : NR t₀ hS} {Q : ℂ[X]} (h : x * polyN hS Q = 1) :
    contEquivN hS γ x = x := by
  have h2 : contEquivN hS γ x * polyN hS Q = 1 := by
    rw [← contEquivN_polyN hS γ Q, ← map_mul, h, map_one]
  calc contEquivN hS γ x = contEquivN hS γ x * (x * polyN hS Q) := by rw [h, mul_one]
    _ = x * (contEquivN hS γ x * polyN hS Q) := by ring
    _ = x := by rw [h2, mul_one]

end SemialgMoments.ThmE.Mom1
