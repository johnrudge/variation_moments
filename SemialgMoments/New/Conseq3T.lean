module

public import SemialgMoments.New.ConseqBase
public import SemialgMoments.MatrixThm
public import Mathlib.RingTheory.PowerSeries.Substitution
public import Mathlib.Algebra.Polynomial.Bivariate

/-!
# Proposition 3 (3): free and Boolean transforms are transcendental

For a normalised moment series `G = Σ M_m t^m` (`M_0 = 1`) which is transcendental over `ℂ(t)`:

* the Cauchy transform `H = Σ M_m s^{-m-1}`, as the series `t G(t)` in `t = s⁻¹`
  (`cauchy_transcendental`);
* the Boolean cumulant series `η = 1 - 1/G` (`boolean_transcendental`);
* Voiculescu's free cumulant series `C` defined by `G(t) = C(t G(t))`, and the `R`-transform
  `R` with `C(w) = 1 + w R(w)` (`cumulant_transcendental`, `R_transcendental`);
* Voiculescu's `S`-transform, characterised by `(G - 1) · S(G - 1) = t G`
  (`S_transcendental`; existence when `M_1 ≠ 0` in `exists_S`)

are all transcendental. Applied to polynomial pairs on polytopes (Theorem 1.9 (ii)) and to matrix
ensembles (Theorem 1.11 (ii)) in `prop3_3` and `prop3_3_matrix`.
-/

open MeasureTheory Set Filter Problem26

@[expose] public section
noncomputable section

namespace SemialgMoments.Transforms

open PowerSeries

local notation "PY" => Polynomial (Polynomial ℂ)

/-- The inner variable. -/
abbrev cX : PY := Polynomial.C Polynomial.X
/-- The outer variable. -/
abbrev cY : PY := Polynomial.X

theorem eq_aevalAeval {A : Type*} [CommRing A] [Algebra ℂ A] (f : PY →ₐ[ℂ] A) :
    f = Polynomial.aevalAeval (f cX) (f cY) :=
  ((Polynomial.aevalAevalEquiv ℂ A).apply_symm_apply f).symm

theorem aevalAeval_comp {A : Type*} [CommRing A] [Algebra ℂ A] (x y : A) (a b : PY) :
    (Polynomial.aevalAeval x y).comp (Polynomial.aevalAeval a b) =
      Polynomial.aevalAeval (Polynomial.aevalAeval x y a) (Polynomial.aevalAeval x y b) := by
  rw [eq_aevalAeval ((Polynomial.aevalAeval x y).comp (Polynomial.aevalAeval a b))]
  simp only [AlgHom.comp_apply, Polynomial.aevalAeval_X, Polynomial.aevalAeval_Y]

theorem aevalAeval_eq_sum {A : Type*} [CommRing A] [Algebra ℂ A] (x y : A) (Q : PY) :
    Polynomial.aevalAeval x y Q =
      ∑ j ∈ Finset.range (Q.natDegree + 1), Polynomial.aeval x (Q.coeff j) * y ^ j := by
  conv_lhs => rw [Q.as_sum_range_C_mul_X_pow]
  simp only [map_sum, map_mul, map_pow, Polynomial.aevalAeval_C, Polynomial.aevalAeval_Y]

/-- A bivariate polynomial vanishing on `(ℂ \ F)²` is zero. -/
theorem eq_zero_of_aevalAeval (Q : PY) (F : Finset ℂ)
    (h : ∀ u ∉ F, ∀ v ∉ F, Polynomial.aevalAeval u v Q = 0) : Q = 0 := by
  set d := Q.natDegree
  have h1 : ∀ u ∉ F, ∀ j, (Q.coeff j).eval u = 0 := by
    intro u hu
    set p : Polynomial ℂ := ∑ j ∈ Finset.range (d + 1),
      Polynomial.C ((Q.coeff j).eval u) * Polynomial.X ^ j
    have hp : p = 0 := by
      refine Polynomial.eq_zero_of_infinite_isRoot p
        (Set.Infinite.mono (s := (↑F)ᶜ) (fun v hv => ?_) F.finite_toSet.infinite_compl)
      have := h u hu v hv
      rw [aevalAeval_eq_sum] at this
      simpa [p, Polynomial.eval_finsetSum, Polynomial.coe_aeval_eq_eval] using this
    intro j
    by_cases hj : j ≤ d
    · have := congrArg (fun p => Polynomial.coeff p j) hp
      simpa [p, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow,
        Finset.mem_range, Nat.lt_succ_iff.2 hj] using this
    · rw [Q.coeff_eq_zero_of_natDegree_lt (by omega), Polynomial.eval_zero]
  ext j : 1
  rw [Polynomial.coeff_zero]
  exact Polynomial.eq_zero_of_infinite_isRoot _
    (Set.Infinite.mono (fun u hu => h1 u hu j) F.finite_toSet.infinite_compl)

theorem aeval_eq_aevalAeval (φ : ℂ⟦X⟧) (Q : PY) :
    Polynomial.aeval φ Q = Polynomial.aevalAeval X φ Q := by
  have h := congrArg (fun f => f Q)
    (eq_aevalAeval ((Polynomial.aeval φ).restrictScalars ℂ : PY →ₐ[ℂ] ℂ⟦X⟧))
  simp only [AlgHom.coe_restrictScalars', Polynomial.aeval_C, Polynomial.aeval_X] at h
  rw [h, PS.algebraMap_poly, Algebra.algebraMap_self, Polynomial.map_id, Polynomial.coe_X]

/-- Substituting `φ` (with `φ(0) = 0`) into an algebraic relation. -/
theorem subst_relation {φ C : ℂ⟦X⟧} (hφ : constantCoeff φ = 0) {Q : PY}
    (hQ : Polynomial.aevalAeval X C Q = 0) : Polynomial.aevalAeval φ (subst φ C) Q = 0 := by
  have hs : HasSubst φ := HasSubst.of_constantCoeff_zero' hφ
  have h := congrArg (substAlgHom hs) hQ
  rw [map_zero, ← AlgHom.comp_apply,
    eq_aevalAeval ((substAlgHom hs).comp (Polynomial.aevalAeval X C))] at h
  simpa only [AlgHom.comp_apply, Polynomial.aevalAeval_X, Polynomial.aevalAeval_Y, substAlgHom_X,
    coe_substAlgHom] using h

variable {G : ℂ⟦X⟧}

/-- The Cauchy transform `Σ M_m s^{-m-1}`, i.e. `t G(t)` with `t = s⁻¹`. -/
theorem cauchy_transcendental (hG : ¬ IsAlgebraic (Polynomial ℂ) G) :
    ¬ IsAlgebraic (Polynomial ℂ) (X * G) := fun h => hG (PS.alg_of_X_mul h)

/-- The Boolean cumulant series `η = 1 - 1/G`. -/
theorem boolean_transcendental (hG0 : constantCoeff G = 1) (hG : ¬ IsAlgebraic (Polynomial ℂ) G) :
    ¬ IsAlgebraic (Polynomial ℂ) (1 - G⁻¹) := by
  intro h
  have h1 : IsAlgebraic (Polynomial ℂ) G⁻¹ := by
    have := isAlgebraic_one.sub h; rwa [sub_sub_cancel] at this
  have hne : G⁻¹ ≠ 0 := fun h0 => by
    have := congrArg constantCoeff h0
    simp [hG0] at this
  refine hG (PS.alg_of_mul hne h1 ?_)
  rw [PowerSeries.inv_mul_cancel _ (by simp [hG0])]
  exact isAlgebraic_one

/-- The free cumulant series `C` (`G(t) = C(t G(t))`). -/
theorem cumulant_transcendental (hG : ¬ IsAlgebraic (Polynomial ℂ) G) {C : ℂ⟦X⟧}
    (hC : subst (X * G) C = G) : ¬ IsAlgebraic (Polynomial ℂ) C := by
  rintro ⟨Q, hQ, hQC⟩
  rw [aeval_eq_aevalAeval] at hQC
  have h1 := subst_relation (φ := X * G) (by simp) hQC
  rw [hC] at h1
  apply hG
  refine ⟨Polynomial.aevalAeval (cX * cY) cY Q, fun h0 => hQ ?_, ?_⟩
  · refine eq_zero_of_aevalAeval Q {0} fun u _ v hv => ?_
    have hv : v ≠ 0 := by simpa using hv
    have := congrArg (Polynomial.aevalAeval (u / v) v) h0
    have e : Polynomial.aevalAeval (u / v) v (cX * cY) = u := by
      rw [map_mul, Polynomial.aevalAeval_X, Polynomial.aevalAeval_Y, div_mul_cancel₀ _ hv]
    rw [map_zero, ← AlgHom.comp_apply, aevalAeval_comp, e, Polynomial.aevalAeval_Y] at this
    exact this
  · rw [aeval_eq_aevalAeval, ← AlgHom.comp_apply, aevalAeval_comp]
    have e : Polynomial.aevalAeval X G (cX * cY) = X * G := by
      rw [map_mul, Polynomial.aevalAeval_X, Polynomial.aevalAeval_Y]
    rw [e, Polynomial.aevalAeval_Y]
    exact h1

/-- Voiculescu's `R`-transform (`C(w) = 1 + w R(w)`). -/
theorem R_transcendental (hG : ¬ IsAlgebraic (Polynomial ℂ) G) {R : ℂ⟦X⟧}
    (hR : subst (X * G) (1 + X * R) = G) : ¬ IsAlgebraic (Polynomial ℂ) R := fun h =>
  cumulant_transcendental hG hR (isAlgebraic_one.add ((PS.alg_X ℂ).mul h))

/-- Voiculescu's `S`-transform, characterised by `(G - 1) S(G - 1) = t G`. -/
theorem S_transcendental (hG0 : constantCoeff G = 1) (hG : ¬ IsAlgebraic (Polynomial ℂ) G)
    {S : ℂ⟦X⟧} (hS : (G - 1) * subst (G - 1) S = X * G) : ¬ IsAlgebraic (Polynomial ℂ) S := by
  rintro ⟨Q, hQ, hQS⟩
  rw [aeval_eq_aevalAeval] at hQS
  have hψ : constantCoeff (G - 1) = 0 := by simp [hG0]
  have h1 := subst_relation hψ hQS
  set s : ℂ⟦X⟧ := subst (G - 1) S
  set d := Q.natDegree
  set B : PY := ∑ j ∈ Finset.range (d + 1),
    Polynomial.aeval (cY - 1) (Q.coeff j) * (cY - 1) ^ (d - j) * (cX * cY) ^ j
  have hB : ∀ {A : Type} [CommRing A] [Algebra ℂ A] (x y : A), Polynomial.aevalAeval x y B =
      ∑ j ∈ Finset.range (d + 1),
        Polynomial.aeval (y - 1) (Q.coeff j) * (y - 1) ^ (d - j) * (x * y) ^ j := by
    intro A _ _ x y
    simp only [B, map_sum, map_mul, map_pow]
    simp only [← Polynomial.aeval_algHom_apply, map_sub, map_one, Polynomial.aevalAeval_X,
      Polynomial.aevalAeval_Y]
  have hsplit : ∀ {A : Type} [CommRing A] (u : A) (w : ℕ → A),
      ∑ j ∈ Finset.range (d + 1), w j * u ^ (d - j) * u ^ j =
        u ^ d * ∑ j ∈ Finset.range (d + 1), w j := by
    intro A _ u w
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [mul_assoc, ← pow_add, Nat.sub_add_cancel (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))]
    ring
  apply hG
  refine ⟨B, fun h0 => hQ ?_, ?_⟩
  · refine eq_zero_of_aevalAeval Q {0, -1} fun u hu v _ => ?_
    have hu0 : u ≠ 0 := fun h => hu (by simp [h])
    have hu1 : u + 1 ≠ 0 := fun h => hu (by simp [eq_neg_of_add_eq_zero_left h])
    have := congrArg (Polynomial.aevalAeval (v * u / (u + 1)) (u + 1)) h0
    rw [map_zero, hB, div_mul_cancel₀ _ hu1, add_sub_cancel_right] at this
    have h2 : ∑ j ∈ Finset.range (d + 1), Polynomial.aeval u (Q.coeff j) * u ^ (d - j) *
        (v * u) ^ j = u ^ d * ∑ j ∈ Finset.range (d + 1), Polynomial.aeval u (Q.coeff j) * v ^ j := by
      rw [← hsplit]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [h2] at this
    rw [aevalAeval_eq_sum]
    exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ hu0)
  · rw [aeval_eq_aevalAeval, hB, ← hS]
    have h2 : ∑ j ∈ Finset.range (d + 1), Polynomial.aeval (G - 1) (Q.coeff j) * (G - 1) ^ (d - j) *
        ((G - 1) * s) ^ j = (G - 1) ^ d *
          ∑ j ∈ Finset.range (d + 1), Polynomial.aeval (G - 1) (Q.coeff j) * s ^ j := by
      rw [← hsplit]
      exact Finset.sum_congr rfl fun j _ => by rw [mul_pow]; ring
    rw [h2, ← aevalAeval_eq_sum, h1, mul_zero]

/-! ## Existence of the transforms -/

theorem exists_cumulant (hG0 : constantCoeff G = 1) : ∃ C : ℂ⟦X⟧, subst (X * G) C = G := by
  have hP : constantCoeff (X * G) = 0 := by simp
  have hu : IsUnit (coeff 1 (X * G)) := by
    rw [coeff_succ_X_mul, coeff_zero_eq_constantCoeff, hG0]; exact isUnit_one
  set φ := substInvOfIsUnit (X * G) hu
  refine ⟨subst φ G, ?_⟩
  rw [subst_comp_subst_apply (HasSubst.substInvOfIsUnit _ hu) (HasSubst.of_constantCoeff_zero' hP),
    subst_substInvOfIsUnit_left _ hP hu, X_subst]

theorem exists_R (hG0 : constantCoeff G = 1) : ∃ R : ℂ⟦X⟧, subst (X * G) (1 + X * R) = G := by
  obtain ⟨C, hC⟩ := exists_cumulant hG0
  have h0 : constantCoeff C = 1 := by
    have := congrArg constantCoeff hC
    rw [hG0, ← coeff_zero_eq_constantCoeff, coeff_subst' (HasSubst.of_constantCoeff_zero'
      (by simp)), finsum_eq_single _ 0] at this
    · simpa using this
    · intro n hn; simp [zero_pow hn]
  obtain ⟨R, hR⟩ : X ∣ C - 1 := by rw [X_dvd_iff]; simp [h0]
  exact ⟨R, by rw [← hR, add_sub_cancel, hC]⟩

theorem exists_S (hG0 : constantCoeff G = 1) (hG1 : coeff 1 G ≠ 0) :
    ∃ S : ℂ⟦X⟧, (G - 1) * subst (G - 1) S = X * G := by
  have hP : constantCoeff (G - 1) = 0 := by simp [hG0]
  have hu : IsUnit (coeff 1 (G - 1)) := by simpa using hG1
  have hs : HasSubst (G - 1) := HasSubst.of_constantCoeff_zero' hP
  set χ := substInvOfIsUnit (G - 1) hu
  have hχ : subst (G - 1) χ = X := subst_substInvOfIsUnit_left _ hP hu
  obtain ⟨χ', hχ'⟩ : X ∣ χ := by rw [X_dvd_iff]; simp [χ]
  refine ⟨(1 + X) * χ', ?_⟩
  rw [hχ', ← coe_substAlgHom hs, map_mul, substAlgHom_X] at hχ
  rw [← coe_substAlgHom hs, map_mul, map_add, map_one, substAlgHom_X]
  linear_combination (1 + (G - 1)) * hχ

/-! ## Proposition 3 (3) -/

/-- All of the transforms of `G` are transcendental over `ℂ(t)`. -/
def TransformsTranscendental (G : ℂ⟦X⟧) : Prop :=
  ¬ IsAlgebraic (Polynomial ℂ) G ∧
  ¬ IsAlgebraic (Polynomial ℂ) (X * G) ∧
  ¬ IsAlgebraic (Polynomial ℂ) (1 - G⁻¹) ∧
  (∀ C : ℂ⟦X⟧, subst (X * G) C = G → ¬ IsAlgebraic (Polynomial ℂ) C) ∧
  (∀ R : ℂ⟦X⟧, subst (X * G) (1 + X * R) = G → ¬ IsAlgebraic (Polynomial ℂ) R) ∧
  (∀ S : ℂ⟦X⟧, (G - 1) * subst (G - 1) S = X * G → ¬ IsAlgebraic (Polynomial ℂ) S)

theorem transformsTranscendental (hG0 : constantCoeff G = 1)
    (hG : ¬ IsAlgebraic (Polynomial ℂ) G) : TransformsTranscendental G :=
  ⟨hG, cauchy_transcendental hG, boolean_transcendental hG0 hG,
    fun _ => cumulant_transcendental hG, fun _ => R_transcendental hG,
    fun _ => S_transcendental hG0 hG⟩

/-- The normalised moment series `G = Σ (M_m / M_0) t^m`. -/
def normSeries (a : ℕ → ℂ) : ℂ⟦X⟧ := C (a 0)⁻¹ * mk a

theorem normSeries_transcendental {a : ℕ → ℂ} (ha0 : a 0 ≠ 0)
    (ha : ¬ IsAlgebraic (Polynomial ℂ) (mk a)) :
    constantCoeff (normSeries a) = 1 ∧ TransformsTranscendental (normSeries a) := by
  have h0 : constantCoeff (normSeries a) = 1 := by simp [normSeries, inv_mul_cancel₀ ha0]
  refine ⟨h0, transformsTranscendental h0 fun h => ha ?_⟩
  have h1 : mk a = C (a 0) * normSeries a := by
    rw [normSeries, ← mul_assoc, ← map_mul, mul_inv_cancel₀ ha0, map_one, one_mul]
  rw [h1]
  have := PS.alg_C ℂ (a 0)
  rw [Algebra.algebraMap_self, RingHom.id_apply] at this
  exact this.mul h

/-- **Proposition 3 (3)** for polynomial pairs on polytopes. -/
theorem prop3_3 {n : ℕ} {A : Set (Fin n → ℝ)} (hA : IsPolytopeUnion A)
    (f h : MvPolynomial (Fin n) ℂ) (hf : ∀ c, f ≠ MvPolynomial.C c) (h0 : ∫ x in A, evR h x ≠ 0) :
    TransformsTranscendental (normSeries fun m => ∫ x in A, evR f x ^ m * evR h x) :=
  (normSeries_transcendental (by simpa using h0)
    (alg_ii_polytope hA f h hf ⟨0, by simpa using h0⟩)).2

/-- **Proposition 3 (3)** for matrix ensembles (Theorem 1.11 (ii)). -/
theorem prop3_3_matrix {n k : ℕ} {A : Set (Fin n → ℝ)} (hA : IsPolytopeUnion A)
    {h : MvPolynomial (Fin n) ℂ} (hh : ∫ x in A, evR h x ≠ 0)
    (F : Matrix (Fin k) (Fin k) (MvPolynomial (Fin n) ℂ))
    (hF : ¬ ∃ χ : Polynomial ℂ, F.charpoly = χ.map MvPolynomial.C)
    (h0 : matMoment A F h 0 ≠ 0) :
    TransformsTranscendental (normSeries (matMoment A F h)) :=
  (normSeries_transcendental h0 (theorem_matrix_ii hA hh F hF)).2

end SemialgMoments.Transforms
