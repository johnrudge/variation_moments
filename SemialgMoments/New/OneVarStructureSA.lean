module

public import SemialgMoments.New.OneVarStructureDefs
public import SemialgMoments.Monodromy.Singular
public import Mathlib.RingTheory.Radical.Basic
public import Mathlib.FieldTheory.Perfect

/-!
# One-variable structure theorem for semialgebraic functions

* `sa_algRel`: a semialgebraic `h : ℝ → ℝ` satisfies a nonzero polynomial relation with
  integer (hence `ℚ̄`) coefficients.
* `sa_continuousAt_finite`: a semialgebraic `h : ℝ → ℝ` is continuous off a finite set.
* `sa_cxAn_finite`: it has a holomorphic extension near every point outside a finite set.
* `sa_structure`: the conjunction.
* `sa_deriv`: the derivative of a semialgebraic function `ℝ → ℂ` is semialgebraic.
-/

open MeasureTheory Metric Set Filter Topology Polynomial
open OAI.NumberTheory.Transcendence

set_option linter.unusedVariables false

@[expose] public section
noncomputable section

namespace SemialgMoments.OneVar

open Monodromy

/-- Squarefree part: a polynomial `Q`, separable over `ℂ(z)`, whose specialisations have (off the
zero set of `d`) all the roots of the specialisations of `P`. -/
theorem partS_squarefree (P : ℂ[X][X]) (hP : P ≠ 0) :
    ∃ (Q : ℂ[X][X]) (d : ℂ[X]), (Q.map (algebraMap ℂ[X] (RatFunc ℂ))).Separable ∧ d ≠ 0 ∧
      ∀ z w : ℂ, d.eval z ≠ 0 → (spec P z).eval w = 0 → (spec Q z).eval w = 0 := by
  classical
  set φ := algebraMap ℂ[X] (RatFunc ℂ) with hφ
  have hinj : Function.Injective φ := IsFractionRing.injective ℂ[X] (RatFunc ℂ)
  have hPK : P.map φ ≠ 0 := (Polynomial.map_ne_zero_iff hinj).2 hP
  set R := UniqueFactorizationMonoid.radical (P.map φ) with hR
  have hsep : R.Separable :=
    PerfectField.separable_iff_squarefree.2 UniqueFactorizationMonoid.squarefree_radical
  obtain ⟨n, hn⟩ := UniqueFactorizationMonoid.exists_dvd_radical_self_pow hPK
  obtain ⟨b, hb, hQ⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℂ[X]) R
  set Q := IsLocalization.integerNormalization (nonZeroDivisors ℂ[X]) R with hQdef
  have hb0 : φ b ≠ 0 := fun h0 => nonZeroDivisors.ne_zero hb (hinj (h0.trans (map_zero φ).symm))
  have hQ' : Q.map φ = C (φ b) * R := by
    rw [hQ, Algebra.smul_def, Polynomial.algebraMap_apply]
  have hu : IsUnit (C (φ b) : (RatFunc ℂ)[X]) := Polynomial.isUnit_C.2 (isUnit_iff_ne_zero.2 hb0)
  have hQsep : (Q.map φ).Separable := by rw [hQ']; exact hsep.unit_mul hu
  have hdiv : P.map φ ∣ (Q.map φ) ^ n := by
    rw [hQ', mul_pow]; exact hn.mul_left _
  obtain ⟨AK, hAK⟩ := hdiv
  obtain ⟨a, ha, hA⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℂ[X]) AK
  set A := IsLocalization.integerNormalization (nonZeroDivisors ℂ[X]) AK with hAdef
  have hA' : A.map φ = C (φ a) * AK := by
    rw [hA, Algebra.smul_def, Polynomial.algebraMap_apply]
  have hrel : P * A = C a * Q ^ n := by
    apply Polynomial.map_injective _ hinj
    simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C]
    rw [hA', hAK]; ring
  refine ⟨Q, a, hQsep, nonZeroDivisors.ne_zero ha, fun z w hz hw => ?_⟩
  have h := congrArg (fun p : ℂ[X][X] => (p.map (evalRingHom z)).eval w) hrel
  simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C, eval_mul, eval_pow, eval_C,
    coe_evalRingHom] at h
  change (spec P z).eval w * _ = _ * (spec Q z).eval w ^ n at h
  rw [hw, zero_mul] at h
  rcases mul_eq_zero.1 h.symm with h | h
  · exact absurd h hz
  · exact (pow_eq_zero_iff (by rintro rfl; simp at h)).1 h

/-- A semialgebraic `h : ℝ → ℝ` satisfies a nonzero polynomial relation with integer
coefficients. -/
theorem sa_algRel {h : ℝ → ℝ} (hh : Geo.SA ∅ h) : AlgRel (fun x => (h x : ℂ)) := by
  set Γ : Set (Fin 2 → ℝ) := {v | v 0 = h (v 1)} with hΓdef
  have hΓ : Geo.SA ∅ (fun v : Fin 2 → ℝ => v ∈ Γ) := by
    have : Geo.SA ∅ (fun v : Fin 2 → ℝ => v 0 = h (v 1)) := by sadef
    exact this
  have hint : interior Γ = ∅ := by
    by_contra hne
    obtain ⟨v, hv⟩ := nonempty_iff_ne_empty.2 hne
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hv
    obtain ⟨ε, hε, hb⟩ := hv
    have h1 : v ∈ Γ := hb (mem_ball_self hε)
    have h2 : Function.update v 0 (v 0 + ε / 2) ∈ Γ := by
      refine hb (mem_ball.2 ((dist_pi_lt_iff hε).2 fun i => ?_))
      fin_cases i
      · simp [abs_of_pos hε]; linarith
      · simpa using hε
    have h1' : v 0 = h (v 1) := h1
    have h2' : v 0 + ε / 2 = h (v 1) := by simpa [Γ] using h2
    linarith
  obtain ⟨P₀, hP₀, hvan⟩ := hΓ.qf.vanishes_of_interior_empty hint
  set e := (Subring.closure (∅ : Set ℝ)).subtype with he
  let ψ : MvPolynomial (Fin 1) (Subring.closure (∅ : Set ℝ)) →+* ℂ[X] :=
    MvPolynomial.eval₂Hom (Polynomial.C.comp (Complex.ofRealHom.comp e)) fun _ => Polynomial.X
  have hψ : ∀ p (t : ℝ), (ψ p).eval (t : ℂ) =
      ((MvPolynomial.eval₂Hom e (fun _ => t) p : ℝ) : ℂ) := by
    intro p t
    have : (Polynomial.evalRingHom (t : ℂ)).comp ψ =
        Complex.ofRealHom.comp (MvPolynomial.eval₂Hom e (fun _ => t)) := by
      ext x <;> simp [ψ]
    exact congrArg (fun f => f p) this
  have hψi : Function.Injective ψ := by
    rw [injective_iff_map_eq_zero]
    intro p hp
    have : MvPolynomial.map e p = 0 := by
      refine MvPolynomial.funext fun x => ?_
      have hx : x = fun _ => x 0 := by ext i; exact congrArg x (Subsingleton.elim i 0)
      rw [MvPolynomial.eval_map, hx, map_zero]
      have := hψ p (x 0)
      rw [hp, Polynomial.eval_zero] at this
      exact_mod_cast this.symm
    exact (MvPolynomial.map_injective e (Subring.subtype_injective _)) (by rw [this, map_zero])
  have hψQ : ∀ p j, (ψ p).coeff j ∈ Problem26.KZ.Qbar := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C a =>
      intro j
      have ha : (a : ℝ) ∈ (⊥ : Subring ℝ) := (Subring.closure_empty (R := ℝ)).le a.2
      obtain ⟨m, hm⟩ := Subring.mem_bot.1 ha
      have : ψ (MvPolynomial.C a) = Polynomial.C ((m : ℤ) : ℂ) := by
        simp [ψ, he, ← hm]
      rw [this, Polynomial.coeff_C]
      split_ifs
      · exact intCast_mem _ m
      · exact zero_mem _
    | add p q hp hq =>
      intro j; rw [map_add, Polynomial.coeff_add]; exact add_mem (hp j) (hq j)
    | mul_X p i hp =>
      intro j
      have : ψ (p * MvPolynomial.X i) = ψ p * Polynomial.X := by simp [ψ]
      rw [this]
      rcases j with _ | j
      · rw [Polynomial.coeff_mul_X_zero]; exact zero_mem _
      · rw [Polynomial.coeff_mul_X]; exact hp j
  refine ⟨(MvPolynomial.finSuccEquiv _ 1 P₀).map ψ, ?_, fun i j => ?_, fun x => ?_⟩
  · rw [Ne, Polynomial.map_eq_zero_iff hψi]
    exact ((MvPolynomial.finSuccEquiv _ 1).injective.ne hP₀).trans_eq (map_zero _)
  · rw [Polynomial.coeff_map]; exact hψQ _ j
  · have h1 := Geo.SA.eval₂_finSuccEquiv (e := e) P₀ (h x) (fun _ => x)
    rw [hvan _ (by simp [Γ])] at h1
    rw [spec, Polynomial.map_map, Polynomial.eval_map]
    have h2 := congrArg (Complex.ofRealHom) h1
    rw [map_zero, Polynomial.hom_eval₂] at h2
    rw [← h2]
    congr 1
    ext y <;> simp [ψ]

/-- A semialgebraic `h : ℝ → ℝ` is continuous off a finite set. -/
theorem sa_continuousAt_finite {h : ℝ → ℝ} (hh : Geo.SA ∅ h) :
    {x : ℝ | ¬ ContinuousAt h x}.Finite := by
  set D := {x : ℝ | ¬ ContinuousAt h x} with hDdef
  have hD : Geo.SA ∅ (fun x : ℝ => x ∈ D) := by
    have : Geo.SA ∅ (fun x : ℝ => ¬ ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
        ∀ y : ℝ, |y - x| < δ → |h y - h x| < ε) := by sadef
    refine this.congr fun x => ?_
    simp [D, Metric.continuousAt_iff, Real.dist_eq]
  rcases hD.finite_or_interior with hf | ⟨x₀, hx₀⟩
  · exact hf
  exfalso
  have hfr1 : ∀ q : ℚ, (frontier {x | h x < (q : ℝ)}).Finite := by
    intro q
    have hq : Geo.SA {(q : ℝ)} (fun _ : ℝ => (q : ℝ)) := Geo.SA.of_mem rfl
    have hh' := hh.mono (empty_subset {(q : ℝ)})
    have : Geo.SA {(q : ℝ)} (fun x : ℝ => h x < (q : ℝ)) := by sadef
    exact Geo.SA.frontier_finite (s := {x | h x < (q : ℝ)}) this
  have hfr2 : ∀ q : ℚ, (frontier {x | (q : ℝ) < h x}).Finite := by
    intro q
    have hq : Geo.SA {(q : ℝ)} (fun _ : ℝ => (q : ℝ)) := Geo.SA.of_mem rfl
    have hh' := hh.mono (empty_subset {(q : ℝ)})
    have : Geo.SA {(q : ℝ)} (fun x : ℝ => (q : ℝ) < h x) := by sadef
    exact Geo.SA.frontier_finite (s := {x | (q : ℝ) < h x}) this
  set F : Set ℝ := ⋃ q : ℚ, (frontier {x | h x < (q : ℝ)} ∪ frontier {x | (q : ℝ) < h x}) with hF
  have hFc : F.Countable := countable_iUnion fun q => ((hfr1 q).union (hfr2 q)).countable
  obtain ⟨x₁, hx₁, hx₁F⟩ := (hFc.dense_compl ℝ).inter_open_nonempty _ isOpen_interior ⟨x₀, hx₀⟩
  refine interior_subset hx₁ ?_
  refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
  · obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn ha
    have hint : x₁ ∈ interior {x | (q : ℝ) < h x} := by
      by_contra hni
      exact hx₁F (mem_iUnion.2 ⟨q, Or.inr ⟨subset_closure hq2, hni⟩⟩)
    filter_upwards [mem_interior_iff_mem_nhds.1 hint] with y hy using hq1.trans hy
  · obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn ha
    have hint : x₁ ∈ interior {x | h x < (q : ℝ)} := by
      by_contra hni
      exact hx₁F (mem_iUnion.2 ⟨q, Or.inl ⟨subset_closure hq1, hni⟩⟩)
    filter_upwards [mem_interior_iff_mem_nhds.1 hint] with y hy using lt_trans hy hq2

/-- A semialgebraic `h : ℝ → ℝ` has a holomorphic extension near every point outside a finite
set. -/
theorem sa_cxAn_finite {h : ℝ → ℝ} (hh : Geo.SA ∅ h) :
    {x : ℝ | ¬ CxAn (fun x => (h x : ℂ)) x}.Finite := by
  obtain ⟨P, hP, -, hroot⟩ := sa_algRel hh
  obtain ⟨Q, d, hsep, hd, hQ⟩ := partS_squarefree P hP
  have hreg := finite_compl_regular hsep
  have hfin : ({x : ℝ | ¬ ContinuousAt h x} ∪
      (fun x : ℝ => (x : ℂ)) ⁻¹' ((Regular Q)ᶜ ∪ {z | d.IsRoot z})).Finite :=
    (sa_continuousAt_finite hh).union ((hreg.union (Polynomial.finite_setOfPred_isRoot hd)).preimage
      Complex.ofReal_injective.injOn)
  refine hfin.subset fun x hx => ?_
  by_contra hmem
  obtain ⟨hc, hr, hdx⟩ : ContinuousAt h x ∧ (x : ℂ) ∈ Regular Q ∧ d.eval (x : ℂ) ≠ 0 := by
    simpa [not_or] using hmem
  apply hx
  set B := localBranches hr with hB
  obtain ⟨j0, (hj0 : ((h x : ℝ) : ℂ) = B.φ j0 x)⟩ :=
    B.exists_eq B.center_mem (hQ _ _ hdx (hroot x))
  refine ⟨B.φ j0, B.analytic j0 _ B.center_mem, ?_⟩
  have hcoe : ContinuousAt (fun y : ℝ => (y : ℂ)) x := Complex.continuous_ofReal.continuousAt
  have hball : ∀ᶠ y : ℝ in 𝓝 x, (y : ℂ) ∈ ball (x : ℂ) B.ε :=
    hcoe.eventually (ball_mem_nhds _ B.pos)
  have hdy : ∀ᶠ y : ℝ in 𝓝 x, d.eval (y : ℂ) ≠ 0 :=
    (d.continuous.continuousAt.comp hcoe).eventually_ne hdx
  have hne : ∀ᶠ y : ℝ in 𝓝 x, ∀ j, j ≠ j0 → B.φ j (y : ℂ) ≠ (h y : ℂ) := by
    refine eventually_all.2 fun j => ?_
    by_cases hj : j = j0
    · exact Eventually.of_forall fun _ h => (h hj).elim
    have hcj : ContinuousAt (fun y : ℝ => B.φ j (y : ℂ) - (h y : ℂ)) x :=
      ContinuousAt.sub
        (ContinuousAt.comp (f := fun y : ℝ => (y : ℂ)) (B.analytic j _ B.center_mem).continuousAt
          hcoe)
        (Complex.continuous_ofReal.continuousAt.comp hc)
    have hne0 : B.φ j (x : ℂ) - (h x : ℂ) ≠ 0 := by
      rw [hj0]; exact sub_ne_zero.2 fun e => hj (B.inj _ B.center_mem e)
    filter_upwards [hcj.eventually_ne hne0] with y hy _ using sub_ne_zero.1 hy
  filter_upwards [hball, hdy, hne] with y h1 h2 h3
  obtain ⟨j, (hj : ((h y : ℝ) : ℂ) = B.φ j y)⟩ := B.exists_eq h1 (hQ _ _ h2 (hroot y))
  by_cases hjj : j = j0
  · rw [hj, hjj]
  · exact absurd hj.symm (h3 j hjj)

/-- **Structure theorem**: a semialgebraic `h : ℝ → ℝ` satisfies a nonzero polynomial relation
over `ℚ̄` (indeed over `ℤ`), and has a holomorphic extension near every point outside a finite
set. -/
theorem sa_structure {h : ℝ → ℝ} (hh : Geo.SA ∅ h) :
    AlgRel (fun x => (h x : ℂ)) ∧ {x : ℝ | ¬ CxAn (fun x => (h x : ℂ)) x}.Finite :=
  ⟨sa_algRel hh, sa_cxAn_finite hh⟩

/-- The derivative of a semialgebraic function is semialgebraic. -/
theorem sa_deriv {f : ℝ → ℂ} (hf : Geo.SA ∅ f) : Geo.SA ∅ (fun x : ℝ => deriv f x) := by
  rw [Geo.SA.graph_iff]
  let HD : ℝ → ℂ → Prop := fun x y => ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ t : ℝ, |t| < δ → ‖f (x + t) - f x - (t : ℂ) * y‖ ≤ ε * |t|
  have hHD : ∀ x y, HD x y ↔ HasDerivAt f y x := by
    intro x y
    rw [hasDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
    simp only [HD, Metric.eventually_nhds_iff, dist_zero_right, Real.norm_eq_abs,
      Complex.real_smul, gt_iff_lt]
  have key : Geo.SA ∅ (fun p : ℝ × ℂ => ((∃ y' : ℂ, HD p.1 y') ∧ HD p.1 p.2) ∨
      ((¬ ∃ y' : ℂ, HD p.1 y') ∧ p.2 = 0)) := by
    simp only [HD]; sadef
  refine key.congr fun p => propext ?_
  simp only [hHD]
  by_cases hdf : DifferentiableAt ℝ f p.1
  · have h1 : ∃ y', HasDerivAt f y' p.1 := ⟨_, hdf.hasDerivAt⟩
    simp only [h1, true_and, not_true_eq_false, false_and, or_false]
    exact ⟨fun h => h.deriv, fun h => h ▸ hdf.hasDerivAt⟩
  · have h1 : ¬ ∃ y', HasDerivAt f y' p.1 := fun ⟨y', hy⟩ => hdf hy.differentiableAt
    simp only [h1, false_and, not_false_eq_true, true_and, false_or,
      deriv_zero_of_not_differentiableAt hdf]
    exact eq_comm

end SemialgMoments.OneVar
