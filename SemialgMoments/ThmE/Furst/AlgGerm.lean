module

public import SemialgMoments.ThmE.Analytic.AlgAtom

/-!
# Algebraic germs

The ring of germs at `t₁` of functions `ℂ → ℂ` is a `ℂ[t]`-algebra. `AlgF t₁ f` says that the germ
of `f` is algebraic over `ℂ[t]`. Algebraic germs are closed under ring operations and inverses of
germs nonvanishing at `t₁`, and contain root germs of nonzero polynomials in `ℂ[t][w]`. A
convergent power series whose sum has an algebraic germ at a point of its disc is algebraic
(`isAlgebraic_of_algF`).
-/

@[expose] public section
noncomputable section

open Filter Topology Set Metric Complex Polynomial
open scoped Classical PowerSeries

namespace SemialgMoments.ThmE.Furst

open SemialgMoments.Monodromy SemialgMoments.PSEval SemialgMoments.ThmE.Analytic

variable {t₁ : ℂ}

/-- Polynomial functions as germs. -/
def pG (t₁ : ℂ) : ℂ[X] →+* Germ (𝓝 t₁) ℂ :=
  (Germ.coeRingHom (𝓝 t₁)).comp (RingHom.pi fun z => Polynomial.evalRingHom z)

/-- The `ℂ[t]`-algebra structure on germs. -/
abbrev algG (t₁ : ℂ) : Algebra ℂ[X] (Germ (𝓝 t₁) ℂ) := (pG t₁).toAlgebra

attribute [local instance] algG

theorem algebraMap_algG (p : ℂ[X]) :
    algebraMap ℂ[X] (Germ (𝓝 t₁) ℂ) p = ((fun z => p.eval z : ℂ → ℂ) : Germ (𝓝 t₁) ℂ) := rfl

/-- Algebraic germs. -/
def AlgF (t₁ : ℂ) (f : ℂ → ℂ) : Prop := IsAlgebraic ℂ[X] ((f : ℂ → ℂ) : Germ (𝓝 t₁) ℂ)

theorem coe_add' (f g : ℂ → ℂ) :
    (((fun z => f z + g z) : ℂ → ℂ) : Germ (𝓝 t₁) ℂ) = (f : Germ (𝓝 t₁) ℂ) + g := rfl
theorem coe_mul' (f g : ℂ → ℂ) :
    (((fun z => f z * g z) : ℂ → ℂ) : Germ (𝓝 t₁) ℂ) = (f : Germ (𝓝 t₁) ℂ) * g := rfl

theorem AlgF.add {f g : ℂ → ℂ} (hf : AlgF t₁ f) (hg : AlgF t₁ g) : AlgF t₁ fun z => f z + g z :=
  by rw [AlgF, coe_add']; exact IsAlgebraic.add hf hg

theorem AlgF.mul {f g : ℂ → ℂ} (hf : AlgF t₁ f) (hg : AlgF t₁ g) : AlgF t₁ fun z => f z * g z :=
  by rw [AlgF, coe_mul']; exact IsAlgebraic.mul hf hg

theorem AlgF.poly (p : ℂ[X]) : AlgF t₁ fun z => p.eval z := by
  rw [AlgF, ← algebraMap_algG]; exact isAlgebraic_algebraMap p

theorem AlgF.const (c : ℂ) : AlgF t₁ fun _ => c := by
  simpa using AlgF.poly (t₁ := t₁) (Polynomial.C c)

theorem AlgF.id : AlgF t₁ fun z => z := by simpa using AlgF.poly (t₁ := t₁) Polynomial.X

theorem AlgF.congr {f g : ℂ → ℂ} (hf : AlgF t₁ f) (h : f =ᶠ[𝓝 t₁] g) : AlgF t₁ g := by
  rw [AlgF, ← Germ.coe_eq.2 h]; exact hf

theorem AlgF.neg {f : ℂ → ℂ} (hf : AlgF t₁ f) : AlgF t₁ fun z => -f z := by
  simpa using (AlgF.const (t₁ := t₁) (-1)).mul hf

theorem AlgF.sub {f g : ℂ → ℂ} (hf : AlgF t₁ f) (hg : AlgF t₁ g) : AlgF t₁ fun z => f z - g z := by
  simpa [sub_eq_add_neg] using hf.add hg.neg

theorem AlgF.pow {f : ℂ → ℂ} (hf : AlgF t₁ f) (n : ℕ) : AlgF t₁ fun z => f z ^ n := by
  induction n with
  | zero => simpa using AlgF.const (t₁ := t₁) 1
  | succ n ih => simpa [pow_succ] using ih.mul hf

theorem AlgF.sum {κ : Type*} (s : Finset κ) {f : κ → ℂ → ℂ} (hf : ∀ k ∈ s, AlgF t₁ (f k)) :
    AlgF t₁ fun z => ∑ k ∈ s, f k z := by
  induction s using Finset.induction_on with
  | empty => simpa using AlgF.const (t₁ := t₁) 0
  | insert k s hk ih =>
    simp_rw [Finset.sum_insert hk]
    exact (hf k (Finset.mem_insert_self _ _)).add (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

theorem AlgF.prod {κ : Type*} (s : Finset κ) {f : κ → ℂ → ℂ} (hf : ∀ k ∈ s, AlgF t₁ (f k)) :
    AlgF t₁ fun z => ∏ k ∈ s, f k z := by
  induction s using Finset.induction_on with
  | empty => simpa using AlgF.const (t₁ := t₁) 1
  | insert k s hk ih =>
    simp_rw [Finset.prod_insert hk]
    exact (hf k (Finset.mem_insert_self _ _)).mul (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

theorem AlgF.inv {f : ℂ → ℂ} (hf : AlgF t₁ f) (hc : ContinuousAt f t₁) (h0 : f t₁ ≠ 0) :
    AlgF t₁ fun z => (f z)⁻¹ := by
  have hev : ∀ᶠ z in 𝓝 t₁, f z ≠ 0 := hc.eventually_ne h0
  have h1 : ((f : ℂ → ℂ) : Germ (𝓝 t₁) ℂ) * (((fun z => (f z)⁻¹) : ℂ → ℂ) : Germ (𝓝 t₁) ℂ) = 1 :=
    Germ.coe_eq.2 (hev.mono fun z hz => by simp [hz])
  let _ : Invertible ((f : ℂ → ℂ) : Germ (𝓝 t₁) ℂ) :=
    ⟨_, (mul_comm _ _).trans h1, h1⟩
  have := IsAlgebraic.invOf hf
  rw [show ⅟((f : ℂ → ℂ) : Germ (𝓝 t₁) ℂ) = (((fun z => (f z)⁻¹) : ℂ → ℂ) : Germ (𝓝 t₁) ℂ)
    from rfl] at this
  exact this

theorem AlgF.div {f g : ℂ → ℂ} (hf : AlgF t₁ f) (hg : AlgF t₁ g) (hc : ContinuousAt g t₁)
    (h0 : g t₁ ≠ 0) : AlgF t₁ fun z => f z / g z := by
  simpa [div_eq_mul_inv] using hf.mul (hg.inv hc h0)

theorem aeval_germ (p : ℂ[X][X]) (f : ℂ → ℂ) :
    aeval ((f : ℂ → ℂ) : Germ (𝓝 t₁) ℂ) p =
      (((fun z => (spec p z).eval (f z)) : ℂ → ℂ) : Germ (𝓝 t₁) ℂ) := by
  rw [aeval_eq_sum_range]
  simp_rw [spec_eval]
  rw [show (((fun z => ∑ n ∈ Finset.range (p.natDegree + 1), (p.coeff n).eval z * f z ^ n) :
      ℂ → ℂ) : Germ (𝓝 t₁) ℂ) = Germ.coeRingHom (𝓝 t₁)
      (∑ n ∈ Finset.range (p.natDegree + 1), (fun z => (p.coeff n).eval z) * f ^ n) by
    congr 1; funext z; simp [Finset.sum_apply]]
  rw [map_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [Algebra.smul_def, map_mul, map_pow]
  rfl

/-- **Root germs are algebraic.** -/
theorem AlgF.root {p : ℂ[X][X]} (hp : p ≠ 0) {f : ℂ → ℂ}
    (hf : ∀ᶠ z in 𝓝 t₁, (spec p z).eval (f z) = 0) : AlgF t₁ f :=
  ⟨p, hp, by rw [aeval_germ]; exact Germ.coe_eq.2 hf⟩

theorem eval_aeval {f : ℂ⟦X⟧} {ρ : ℝ} (hρ : 0 ≤ ρ) (hf : AbsConv f ρ) (p : ℂ[X][X]) :
    AbsConv (aeval f p) ρ ∧
      ∀ z : ℂ, ‖z‖ ≤ ρ → PSEval.eval (aeval f p) z = (spec p z).eval (PSEval.eval f z) := by
  rw [aeval_eq_sum_range]
  simp only [Algebra.smul_def, algebraMap_polynomial_powerSeries]
  have hc : ∀ n ∈ Finset.range (p.natDegree + 1),
      AbsConv (((p.coeff n : ℂ[X]) : ℂ⟦X⟧) * f ^ n) ρ :=
    fun n _ => (AbsConv.polynomial hρ _).mul hρ (hf.pow hρ n)
  refine ⟨AbsConv.sum hρ _ _ hc, fun z hz => ?_⟩
  rw [eval_sum hρ hz _ _ hc, spec_eval]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [eval_mul hρ (AbsConv.polynomial hρ _) (hf.pow hρ n) hz, eval_polynomial hρ _ hz,
    eval_pow hρ hf hz]

/-- **Transfer**: a convergent power series whose sum is an algebraic germ is algebraic. -/
theorem isAlgebraic_of_algF {f : ℂ⟦X⟧} {ρ : ℝ} (hf : AbsConv f ρ) (ht₁ : ‖t₁‖ < ρ)
    (h : AlgF t₁ (PSEval.eval f)) : IsAlgebraic ℂ[X] f := by
  obtain ⟨p, hp, hp0⟩ := h
  have hρ0 : 0 < ρ := (norm_nonneg _).trans_lt ht₁
  obtain ⟨hac, hev⟩ := eval_aeval hρ0.le hf p
  refine ⟨p, hp, ?_⟩
  rw [aeval_germ] at hp0
  have h0 : ∀ᶠ z in 𝓝 t₁, (spec p z).eval (PSEval.eval f z) = 0 := Germ.coe_eq.1 hp0
  have h1 : PSEval.eval (aeval f p) =ᶠ[𝓝 t₁] 0 := by
    filter_upwards [h0, (isOpen_lt continuous_norm continuous_const).mem_nhds ht₁] with z h1 h2
    rw [hev z h2.le, h1]; rfl
  have han := analyticOnNhd_eval hac
  have hz := han.eqOn_zero_of_preconnected_of_eventuallyEq_zero (convex_ball 0 ρ).isPreconnected
    (mem_ball_zero_iff.2 ht₁) h1
  exact eq_zero_of_eval_eq_zero hρ0 hac fun t ht => hz (mem_ball_zero_iff.2 ht)

end SemialgMoments.ThmE.Furst
