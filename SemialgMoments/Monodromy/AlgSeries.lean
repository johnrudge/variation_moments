module

public import SemialgMoments.Monodromy.Singular
public import SemialgMoments.New.PowerSeriesEval
public import OAI.NumberTheory.Transcendence.Shared.TaylorSeries

/-!
# Algebraic power series are globally continuable

This file connects the monodromy layer to the objects of the project: a formal power series
`f ∈ ℂ⟦X⟧` that is algebraic over `ℂ[X]` and converges on a disc (`PSEval.AbsConv`).

* `exists_separable_annihilator`: `f` is annihilated by some `p(z, w)` that is irreducible,
  hence separable, over `ℂ(z)`.  So the singular set of `p` is finite.
* `spec_eval_eq_zero`: the sum of `f` is a root of `p(z, ·)` on the disc of convergence, i.e.
  the germ of `f` is a branch of the curve of `p`.
* `exists_continuation_of_isAlgebraic`: **the sum of a convergent algebraic power series can be
  analytically continued along every path avoiding a finite set**, and the continuation
  consists of roots of `p`.
-/

@[expose] public section
noncomputable section

open Polynomial Filter Topology Set unitInterval
open scoped PowerSeries

namespace SemialgMoments.Monodromy

open SemialgMoments.PSEval

lemma algebraMap_polynomial_powerSeries (q : ℂ[X]) :
    algebraMap ℂ[X] ℂ⟦X⟧ q = (q : ℂ⟦X⟧) := by
  rw [PowerSeries.algebraMap_apply']
  simp

/-- An algebraic power series is annihilated by a polynomial `p(z, w)` that is irreducible over
`ℂ(z)`. -/
theorem exists_irreducible_annihilator {f : ℂ⟦X⟧} (hf : IsAlgebraic ℂ[X] f) :
    ∃ p : ℂ[X][X], Irreducible (p.map (algebraMap ℂ[X] (RatFunc ℂ))) ∧ aeval f p = 0 := by
  classical
  have hex : ∃ n, ∃ p : ℂ[X][X], p ≠ 0 ∧ aeval f p = 0 ∧ p.natDegree = n := by
    obtain ⟨p, hp, h⟩ := hf
    exact ⟨_, p, hp, h, rfl⟩
  obtain ⟨p, hp0, hpf, hpn⟩ := Nat.find_spec hex
  have hmin : ∀ q : ℂ[X][X], q ≠ 0 → aeval f q = 0 → p.natDegree ≤ q.natDegree := fun q hq hqf =>
    hpn ▸ Nat.find_min' hex ⟨q, hq, hqf, rfl⟩
  have hinj : Function.Injective (algebraMap ℂ[X] (RatFunc ℂ)) :=
    IsFractionRing.injective ℂ[X] (RatFunc ℂ)
  have hdeg : (p.map (algebraMap ℂ[X] (RatFunc ℂ))).natDegree = p.natDegree :=
    natDegree_map_eq_of_injective hinj p
  have hP0 : p.map (algebraMap ℂ[X] (RatFunc ℂ)) ≠ 0 :=
    (Polynomial.map_ne_zero_iff hinj).mpr hp0
  have hpos : p.natDegree ≠ 0 := by
    intro h0
    rw [eq_C_of_natDegree_eq_zero h0, aeval_C, algebraMap_polynomial_powerSeries] at hpf
    have : p.coeff 0 = 0 := Polynomial.coe_injective ℂ (by simpa using hpf)
    exact hp0 (by rw [eq_C_of_natDegree_eq_zero h0, this, C_0])
  refine ⟨p, ⟨fun hu => hpos (hdeg ▸ natDegree_eq_zero_of_isUnit hu), ?_⟩, hpf⟩
  -- a factorisation over `ℂ(z)` gives, after clearing denominators, one over `ℂ[z]`
  have key : ∀ a b : (RatFunc ℂ)[X], p.map (algebraMap ℂ[X] (RatFunc ℂ)) = a * b →
      aeval f (IsLocalization.integerNormalization (nonZeroDivisors ℂ[X]) a) = 0 → IsUnit b := by
    intro a b hab ha
    have ha0 : a ≠ 0 := fun h => hP0 (by rw [hab, h, zero_mul])
    have hb0 : b ≠ 0 := fun h => hP0 (by rw [hab, h, mul_zero])
    obtain ⟨da, hda, hqa⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℂ[X]) a
    have hda0 : algebraMap ℂ[X] (RatFunc ℂ) da ≠ 0 :=
      (map_ne_zero_iff _ hinj).mpr (nonZeroDivisors.ne_zero hda)
    have hsm : da • a = C (algebraMap ℂ[X] (RatFunc ℂ) da) * a := by
      rw [Algebra.smul_def, Polynomial.algebraMap_apply]
    have hqa0 : IsLocalization.integerNormalization (nonZeroDivisors ℂ[X]) a ≠ 0 := by
      intro h
      rw [h, Polynomial.map_zero, hsm] at hqa
      exact mul_ne_zero (C_ne_zero.mpr hda0) ha0 hqa.symm
    have h1 := hmin _ hqa0 ha
    have h2 : (IsLocalization.integerNormalization (nonZeroDivisors ℂ[X]) a).natDegree =
        a.natDegree := by
      rw [← natDegree_map_eq_of_injective hinj, hqa, hsm, natDegree_C_mul hda0]
    have h3 : p.natDegree = a.natDegree + b.natDegree := by
      rw [← hdeg, hab, natDegree_mul ha0 hb0]
    have hb : b.natDegree = 0 := by omega
    rw [eq_C_of_natDegree_eq_zero hb]
    refine isUnit_C.mpr (IsUnit.mk0 _ fun h => hb0 ?_)
    rw [eq_C_of_natDegree_eq_zero hb, h, C_0]
  intro a b hab
  obtain ⟨da, hda, hqa⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℂ[X]) a
  obtain ⟨db, hdb, hqb⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℂ[X]) b
  have hprod : C (da * db) * p = IsLocalization.integerNormalization (nonZeroDivisors ℂ[X]) a *
      IsLocalization.integerNormalization (nonZeroDivisors ℂ[X]) b := by
    apply Polynomial.map_injective _ hinj
    rw [Polynomial.map_mul, Polynomial.map_mul, hqa, hqb, hab, map_C, Algebra.smul_def,
      Algebra.smul_def, Polynomial.algebraMap_apply, Polynomial.algebraMap_apply, map_mul, C_mul]
    ring
  have hzero := congrArg (aeval f) hprod
  rw [map_mul, hpf, mul_zero, map_mul] at hzero
  rcases mul_eq_zero.mp hzero.symm with h | h
  · exact Or.inr (key a b hab h)
  · exact Or.inl (key b a (by rw [hab, mul_comm]) h)

/-- An algebraic power series is annihilated by a polynomial `p(z, w)` that is separable over
`ℂ(z)`. -/
theorem exists_separable_annihilator {f : ℂ⟦X⟧} (hf : IsAlgebraic ℂ[X] f) :
    ∃ p : ℂ[X][X], (p.map (algebraMap ℂ[X] (RatFunc ℂ))).Separable ∧ aeval f p = 0 := by
  obtain ⟨p, hirr, hp⟩ := exists_irreducible_annihilator hf
  exact ⟨p, hirr.separable, hp⟩

/-- The sum of a convergent power series annihilated by `p` is a root of `p(z, ·)`. -/
theorem spec_eval_eq_zero {f : ℂ⟦X⟧} {p : ℂ[X][X]} (hp : aeval f p = 0) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hf : AbsConv f ρ) {z : ℂ} (hz : ‖z‖ ≤ ρ) : (spec p z).eval (PSEval.eval f z) = 0 := by
  have h := congrArg (fun g => PSEval.eval g z) hp
  simp only [PSEval.eval_zero] at h
  rw [aeval_eq_sum_range] at h
  simp only [Algebra.smul_def, algebraMap_polynomial_powerSeries] at h
  rw [eval_sum hρ hz _ _ fun n _ => (AbsConv.polynomial hρ _).mul hρ (hf.pow hρ n)] at h
  rw [spec_eval, ← h]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [eval_mul hρ (AbsConv.polynomial hρ _) (hf.pow hρ n) hz, eval_polynomial hρ _ hz,
    eval_pow hρ hf hz]

/-- The sum of an absolutely convergent power series is holomorphic on the open disc. -/
theorem analyticOnNhd_eval {f : ℂ⟦X⟧} {ρ : ℝ} (hf : AbsConv f ρ) :
    AnalyticOnNhd ℂ (PSEval.eval f) (Metric.ball 0 ρ) := by
  refine OAI.NumberTheory.Transcendence.analyticOnNhd_ball_of_hasSum
    (a := fun n => PowerSeries.coeff n f) fun z hz => ?_
  simpa using hasSum_eval hf (t := z) (mem_ball_zero_iff.mp hz).le

/-- On the regular part of the disc of convergence, the sum of `f` is the branch of the curve
through `(z₀, f(z₀))`. -/
theorem branch_eq_eval {f : ℂ⟦X⟧} {p : ℂ[X][X]} (hp : aeval f p = 0) {ρ : ℝ}
    (hf : AbsConv f ρ) {z₀ : ℂ} (hz₀ : ‖z₀‖ < ρ) (hreg : z₀ ∈ Regular p) :
    ∃ e : Curve p, e.z = z₀ ∧ e.w = PSEval.eval f z₀ ∧ e.branch =ᶠ[𝓝 z₀] PSEval.eval f := by
  have hρ : 0 ≤ ρ := (norm_nonneg _).trans hz₀.le
  have hmem : z₀ ∈ Metric.ball (0 : ℂ) ρ := by simpa using hz₀
  refine ⟨⟨(z₀, PSEval.eval f z₀), hreg, spec_eval_eq_zero hp hρ hf hz₀.le⟩, rfl, rfl, ?_⟩
  refine (Curve.branch_unique _ ((analyticOnNhd_eval hf) z₀ hmem).continuousAt rfl ?_).symm
  filter_upwards [Metric.isOpen_ball.mem_nhds hmem] with z hz
  exact spec_eval_eq_zero hp hρ hf (mem_ball_zero_iff.mp hz).le

/-- **Global analytic continuation of a convergent algebraic power series.**

Let `f ∈ ℂ⟦X⟧` be algebraic over `ℂ[X]` and absolutely convergent on `‖z‖ ≤ ρ`.  There is a
polynomial `p(z, w)` with *finite* singular set such that, from any regular point `z₀` of the
open disc, the sum of `f` has an analytic continuation along **every** path in the regular
locus starting at `z₀`; all the germs of the continuation are roots of `p`.  (By
`continuation_eq_of_homotopicRel` the final germ only depends on the homotopy class of the
path, and by `card_fiber` there are at most `deg_w p` possible final germs.) -/
theorem exists_continuation_of_isAlgebraic {f : ℂ⟦X⟧} (halg : IsAlgebraic ℂ[X] f) {ρ : ℝ}
    (hf : AbsConv f ρ) :
    ∃ p : ℂ[X][X], (Regular p)ᶜ.Finite ∧ aeval f p = 0 ∧
      ∀ γ : C(I, Regular p), ‖(γ 0 : ℂ)‖ < ρ →
        ∃ F : I → ℂ → ℂ, IsContinuation (fun t => (γ t : ℂ)) F ∧
          F 0 =ᶠ[𝓝 (γ 0 : ℂ)] PSEval.eval f ∧
          ∀ t, ∀ᶠ z in 𝓝 (γ t : ℂ), (spec p z).eval (F t z) = 0 := by
  obtain ⟨p, hsep, hp⟩ := exists_separable_annihilator halg
  refine ⟨p, finite_compl_regular hsep, hp, fun γ hγ => ?_⟩
  obtain ⟨e, hez, -, hbr⟩ := branch_eq_eval hp hf hγ (γ 0).2
  obtain ⟨F, hF, hF0, hroot⟩ := exists_continuation γ e (Subtype.ext hez.symm)
  exact ⟨F, hF, by rw [hF0]; exact hbr, hroot⟩

end SemialgMoments.Monodromy
