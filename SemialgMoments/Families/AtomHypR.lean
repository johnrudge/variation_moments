module

public import SemialgMoments.Families.AtomR
public import SemialgMoments.Families.DiagPres
public import SemialgMoments.Families.ThmEFinal
public import SemialgMoments.ThmE.Transc
public import SemialgMoments.Families.SAResDens

/-!
# `AtomHyp₃`, Theorem E and Corollary transc, unconditionally

* `MG.hasPresR_cube`, `DiagPres.hasPresR_diag`: the moment sequence of `(f, h)` on the cube and the
  scaled diagonal of `P/Q` have presentations over `ℝ`, for arbitrary complex coefficients.
* **`atomHyp₃`**: `AtomHyp₃` (Lemma complexdata for complex data), from `atomData_presR`.
* **`theoremE_uncond`**: Theorem E with no hypotheses.
* **`transc_one_uncond`, `transc_two_uncond`, `transc_three_uncond`**: Corollary transc.
-/

@[expose] public section
noncomputable section

open Filter Topology Set Complex MeasureTheory
open scoped PowerSeries
open OAI.NumberTheory.Transcendence

namespace SemialgMoments.MG

open SemialgMoments.ArithVar SemialgMoments.ThmE.Concrete

/-- The cube moments of `(f, h)` (complex coefficients) have a presentation over `ℝ`. -/
theorem hasPresR_cube {n : ℕ} (f h : MvPolynomial (Fin n) ℂ) : HasPresR n (cubeMoment n f h) := by
  refine ⟨polyPairR (r := 1) (n := fun _ => n) (fun _ => f) (fun _ => h), fun _ => le_rfl,
    fun m => ?_⟩
  rw [polyPairR_moment]
  simp only [polyMoment, Fin.sum_univ_one, cubeMoment, evR]

end SemialgMoments.MG

namespace SemialgMoments.DiagPres

variable {n : ℕ}

theorem sa_bER (P Q : MvPolynomial (Fin n) ℂ) {ρ : ℂ} (hρ : IsAlgebraic ℚ ρ) (ε : Fin n → Bool) :
    Geo.SA Set.univ (fun v : Fin n → ℝ => bE P Q ρ ε v) := by
  have h := (sa_pt hρ ε).to_univ
  have hP' := ArithVar.VarN.sa_evalU P h
  have hQ' := ArithVar.VarN.sa_evalU Q h
  have hj := sa_jH.to_univ
  simp only [bE, jP]
  sadef

theorem hasPresR_diag (P Q : MvPolynomial (Fin n) ℂ) (hQ1 : MvPolynomial.constantCoeff Q = 1) :
    ArithVar.HasPresR n (fun m => (2 * (Real.pi : ℂ) * I) ^ n *
      PowerSeries.coeff m (ThmE.Concrete.diagSeries n P Q)) := by
  classical
  set K := max 1 (ThmE.Analytic.l1 (1 - Q)) with hK
  set N₀ : ℕ := ⌈K⌉₊ + 1 with hN₀
  have hN0 : (0 : ℝ) < N₀ := by positivity
  set ρ : ℝ := 1 / N₀ with hρdef
  have hρ : 0 < ρ := by positivity
  have hρK : ρ * K < 1 := by
    rw [hρdef, one_div_mul_eq_div, div_lt_one hN0, hN₀]
    push_cast
    linarith [Nat.le_ceil K]
  have hρ0 : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
  have hρa : IsAlgebraic ℚ (ρ : ℂ) := by
    have : (ρ : ℂ) = algebraMap ℚ ℂ (1 / N₀) := by rw [hρdef]; push_cast; rfl
    rw [this]; exact isAlgebraic_algebraMap _
  have hQne : ∀ ε v, MvPolynomial.eval (pt (ρ : ℂ) ε v) Q ≠ 0 := fun ε v =>
    (En_div P Q hQ1 (fun i => (norm_pt hρ.le ε v i).le) hρ.le hρK).1
  set e := (Fintype.equivFin (Fin n → Bool)).symm
  have hmul : ∀ (ε : Fin n → Bool) (m : ℕ),
      (fun x => fE (ρ : ℂ) ε x ^ m * (Set.Icc 0 1).indicator (bE P Q ρ ε) x) =
        (Set.Icc 0 1).indicator fun x => fE (ρ : ℂ) ε x ^ m * bE P Q ρ ε x := by
    intro ε m; ext x; by_cases hx : x ∈ Set.Icc (0 : Fin n → ℝ) 1 <;> simp [hx, Set.indicator]
  let pair : SemialgPairR :=
    { r := Fintype.card (Fin n → Bool)
      N := fun _ => n
      f := fun i => fE (ρ : ℂ) (e i)
      g := fun i => (Set.Icc 0 1).indicator (bE P Q ρ (e i))
      semialg_f := fun i => semialgFunR_iff.2 (sa_fE hρa (e i)).to_univ
      semialg_g := fun i => semialgFunR_iff.2 (by
        have h1 := sa_bER P Q hρa (e i)
        have h2 : (Set.Icc (0 : Fin n → ℝ) 1).indicator (bE P Q ρ (e i)) =
            fun x => if ∀ j, 0 ≤ x j ∧ x j ≤ 1 then bE P Q ρ (e i) x else 0 := by
          ext x
          simp only [indicator, Set.mem_Icc, Pi.le_def, ← forall_and, Pi.zero_apply, Pi.one_apply]
        rw [h2]; sadef)
      integrable := fun i m => by
        show Integrable (fun x => fE (ρ : ℂ) (e i) x ^ m * (Set.Icc 0 1).indicator (bE P Q ρ (e i)) x)
        rw [hmul, integrable_indicator_iff measurableSet_Icc]
        exact (((continuous_fE hρ0 _).pow m).mul (continuous_bE _ (hQne _))).continuousOn.integrableOn_compact
          isCompact_Icc }
  refine ⟨pair, fun _ => le_rfl, fun m => ?_⟩
  show ∑ i, ∫ x, fE (ρ : ℂ) (e i) x ^ m * (Set.Icc 0 1).indicator (bE P Q ρ (e i)) x = _
  simp_rw [hmul, integral_indicator measurableSet_Icc]
  rw [Equiv.sum_comp e (fun ε => ∫ x in Set.Icc (0 : Fin n → ℝ) 1, fE (ρ : ℂ) ε x ^ m * bE P Q ρ ε x),
    diag_moment P Q hQ1 hρ hρK m, ThmE.Concrete.diagSeries, PowerSeries.coeff_mk]
  rfl

end SemialgMoments.DiagPres

namespace SemialgMoments.ThmE.Analytic

open SemialgMoments.ThmE.Concrete SemialgMoments.ThmE.Mom1

/-- **`AtomHyp₃`**: Lemma complexdata for moment and diagonal series with complex coefficients. -/
theorem atomHyp₃ : AtomHyp₃ := by
  refine ⟨fun n _ f h => atomData_presR (MG.hasPresR_cube f h), fun n _ P Q hQ => ?_⟩
  have h1 := (atomData_presR (DiagPres.hasPresR_diag P Q hQ)).C_mul
    ((2 * (Real.pi : ℂ) * I) ^ n)⁻¹
  have hc : (2 * (Real.pi : ℂ) * I) ^ n ≠ 0 := pow_ne_zero _ (by simp [Real.pi_ne_zero, I_ne_zero])
  convert h1 using 1
  ext m
  simp [PowerSeries.coeff_C_mul, hc]

/-- The model input of Theorem E. -/
theorem inputHyp : InputHyp := inputHyp_of_lattice ArithVar.VarN.RayTop.latticeHyp

variable {Ω : Type} [Field Ω] [CharZero Ω] [Algebra ℂ Ω] (emb : ℂ⟦X⟧ →ₐ[ℂ] Ω)

/-- **Theorem E**, unconditionally. -/
theorem theoremE_uncond (hemb : Function.Injective emb) :
    (Mf emb).LinearDisjoint ((algebraicClosure (Rf emb) Ω).restrictScalars (Kt emb)) ∧
      AlgClosedIn (Mf emb) :=
  theoremE₉ emb hemb atomHyp₃ inputHyp

end SemialgMoments.ThmE.Analytic

namespace SemialgMoments.ThmE.Transc

open Analytic Mom1 Concrete

variable {Ω : Type} [Field Ω] [CharZero Ω] [Algebra ℂ Ω] (emb : ℂ⟦X⟧ →ₐ[ℂ] Ω)

/-- **Corollary `transc`(1)**, unconditionally. -/
theorem transc_one_uncond (hemb : Function.Injective emb) {u : Ω} (hu : u ∈ Mf emb)
    (halg : IsAlgebraic (Rf emb) u) : u ∈ (⊥ : IntermediateField (Kt emb) Ω) :=
  transc_one emb hemb atomHyp₃ inputHyp hu halg

/-- **Corollary `transc`(2)**, unconditionally. -/
theorem transc_two_uncond (hemb : Function.Injective emb) {ι : Type*} {x : ι → Ω}
    (hx : ∀ i, x i ∈ Mf emb) (hind : AlgebraicIndependent (Kt emb) x) :
    AlgebraicIndependent (Rbar emb) x :=
  transc_two emb hemb atomHyp₃ inputHyp hx hind

/-- **Corollary `transc`(3)**, unconditionally. -/
theorem transc_three_uncond (hemb : Function.Injective emb) {x : Ω} (hdiag : x ∈ diagGen emb)
    (hx : x ∈ Mf emb) : x ∈ (⊥ : IntermediateField (Kt emb) Ω) :=
  transc_three emb hemb atomHyp₃ inputHyp hdiag hx

end SemialgMoments.ThmE.Transc

end
