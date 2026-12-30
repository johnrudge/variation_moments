module

public import SemialgMoments.ThmE.Analytic.Local
public import SemialgMoments.ThmE.Analytic.Rational

/-!
# Lemma invariants(1)

`invariants_core`: let `S` be finite, `t₀ ∉ S`, and `a, b` continuable germs at `t₀` which are of
Nilsson class at every puncture `p ∈ S` and at `∞`, with `b ≠ 0`. If `a/b` is fixed by every loop,
`γ(a) b = a γ(b)`, then `a/b` is a rational function: `Q a = P b` for polynomials `P` and `Q ≠ 0`.
-/

@[expose] public section
noncomputable section

open Filter Topology Set Metric Complex Polynomial
open scoped Classical

namespace SemialgMoments.ThmE.Analytic

open SemialgMoments.Monodromy

variable {S : Set ℂ} {t₀ : ℂ}

/-- The chart at a finite puncture. -/
def chartAt (p : ℂ) : ℂ → ℂ := fun w => p + cexp w
/-- The chart at `∞`. -/
def chartInf : ℂ → ℂ := fun w => (cexp w)⁻¹

theorem meromorphicAt_of_translate {V : ℂ → ℂ} {p : ℂ}
    (h : MeromorphicAt (fun s => V (p + s)) 0) : MeromorphicAt V p := by
  obtain ⟨n, hn⟩ := h
  refine ⟨n, ?_⟩
  have h2 : AnalyticAt ℂ (fun z : ℂ => z - p) p := analyticAt_id.sub analyticAt_const
  have := hn.comp_of_eq h2 (by simp)
  refine this.congr (Eventually.of_forall fun z => ?_)
  simp

theorem rep_ne_zero {b : O S t₀} (hb : b ≠ 0) : ¬ rep b =ᶠ[𝓝 t₀] 0 := by
  intro h0
  apply hb
  rw [eq_mk b]
  have : Analytic.mk (rep_cont b) =
      Analytic.mk (Cont.entire (S := S) (t₀ := t₀) (differentiable_const (0 : ℂ))) :=
    mk_eq_mk _ _ h0
  rw [this]
  rfl

/-- **Lemma invariants(1).** -/
theorem invariants_core (hS : S.Finite) (ht₀ : t₀ ∉ S) {a b : O S t₀}
    (hfix : ∀ γ : Loop S t₀, contMap γ a * b = a * contMap γ b) (hb : b ≠ 0)
    (hNa : ∀ p ∈ S, NilsAt a (chartAt p)) (hNb : ∀ p ∈ S, NilsAt b (chartAt p))
    (hNa' : NilsAt a chartInf) (hNb' : NilsAt b chartInf) :
    ∃ P Q : ℂ[X], Q ≠ 0 ∧ polyO Q * a = polyO P * b := by
  have hSc : IsClosed S := hS.isClosed
  have hSn : S.Countable := hS.countable
  -- meromorphic everywhere
  have hV : ∀ z, MeromorphicAt (ratio a b) z := by
    intro z
    by_cases hz : z ∈ S
    · apply meromorphicAt_of_translate
      exact mero_chart (h := fun s => z + s) hSc hSn ht₀ hfix hb
        (differentiable_const _ |>.add differentiable_exp)
        ((Homeomorph.addLeft z).isOpenMap.comp isOpenMap_exp) (hNa z hz) (hNb z hz)
    · exact ratio_meromorphicAt hfix hb hSc hSn ht₀ hz
  have hinv : (fun w => (cexp w)⁻¹) = fun w => cexp (-w) := funext fun w => (exp_neg w).symm
  have hinf : MeromorphicAt (fun s => ratio a b s⁻¹) 0 := by
    refine mero_chart (h := fun s => s⁻¹) hSc hSn ht₀ hfix hb ?_ ?_ hNa' hNb'
    · show Differentiable ℂ (fun w => (cexp w)⁻¹)
      rw [hinv]; exact differentiable_exp.comp differentiable_neg
    · show IsOpenMap (fun w => (cexp w)⁻¹)
      rw [hinv]; exact isOpenMap_exp.comp (Homeomorph.neg ℂ).isOpenMap
  obtain ⟨P, Q, hQ, hPQ⟩ := rational_of_meromorphic hV hinf
  refine ⟨P, Q, hQ, ?_⟩
  -- compare near `t₀`
  have hbase := ratio_base hfix hb hSc ht₀
  have haA := (rep_cont a).1
  have hbA := (rep_cont b).1
  have hne : ∀ᶠ y in 𝓝[≠] t₀, rep b y ≠ 0 :=
    (hbA.eventually_eq_zero_or_eventually_ne_zero).resolve_left (rep_ne_zero hb)
  set f : ℂ → ℂ := fun y => Q.eval y * rep a y - P.eval y * rep b y
  have hfA : AnalyticAt ℂ f t₀ :=
    ((Q.differentiable.analyticAt t₀).mul haA).sub ((P.differentiable.analyticAt t₀).mul hbA)
  have hf0 : ∀ᶠ y in 𝓝[≠] t₀, f y = 0 := by
    filter_upwards [hbase, hne] with y h1 h2
    have := hPQ y
    rw [h1] at this
    simp only [f]
    field_simp at this
    linear_combination this
  have hf : f =ᶠ[𝓝 t₀] 0 := by
    rcases hfA.eventually_eq_zero_or_eventually_ne_zero with h | h
    · exact h
    · exfalso
      have := (hf0.and h).exists
      obtain ⟨y, h1, h2⟩ := this
      exact h2 h1
  rw [eq_mk a, eq_mk b]
  simp only [polyO]
  rw [← mk_mul, ← mk_mul]
  apply mk_eq_mk
  filter_upwards [hf] with y hy
  simp only [f, Pi.zero_apply] at hy
  simp only [Pi.mul_apply]
  linear_combination hy

end SemialgMoments.ThmE.Analytic
