module

public import SemialgMoments.New.HodgeLevel
public import OAIVendor.NumberTheory.Transcendence.Proofs.CommonPeriodFields
public import OAI.NumberTheory.Transcendence.Proofs.CurvePeriodFoundations
public import OAIVendor.NumberTheory.Transcendence.Curves.Integrals.LiStep
public import OAIVendor.NumberTheory.Transcendence.MixedTate.Hoffman.KZPath
public import OAIVendor.NumberTheory.Transcendence.MixedTate.Hoffman.Series
public import OAIVendor.NumberTheory.Transcendence.MixedTate.MT.API

/-!
# Levels of multiple zeta values

Hodge profiles, along the Hodge cocharacter, of

* every multiple zeta value: `ζ(s)` is exhibited by `ζ(s)·t^{wt s}` (`exhibits_mzv`);
* polylogarithms at roots of unity: `Li_{d+1}(ξ)` by `Li_{d+1}(ξ)·t^{d+1}` (`exhibits_pathLi`);

and, with `HodgeLevel`, the lower bounds

* `π^j ∏ ζ(s_i) ∉ 𝒮_q` (hence `∉ 𝒦_q`) for `q < j + Σ wt(s_i)`
  (`pi_pow_mul_prod_mzv_not_mem_saSpan`);
* `ℓ(π^j ∏ ζ(s_i)) ≥ j + Σ wt(s_i)` (`le_ell_pi_pow_mul_prod_mzv`); in particular
  `ζ(3) ∉ 𝒮_2` and `ℓ(ζ(3)) ≥ 3`.

The path matrices of `ℙ¹ ∖ {0, ξ⁻¹, ∞}` come from the OpenAI library through the modules
vendored in `vendor/` (see `vendor/VENDORED.md`). Unconditional; standard axioms only.
-/

set_option linter.unusedSectionVars false

@[expose] public section

noncomputable section

namespace SemialgMoments.MZV

open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.KZ
open OAI.NumberTheory.Transcendence.KZ.Degree
open OAI.NumberTheory.Transcendence.MumfordTate
open OAI.NumberTheory.Transcendence.Groups
open OAI.NumberTheory.Transcendence.MixedTate
open OAI.NumberTheory.Transcendence.Curves
open OAI.NumberTheory.Transcendence.Curves.Tangent
open SemialgMoments.ArithVar (ell)

instance instFreeLine : FreeLine := FreeLine.assembled

/-! ## Generic row lemma -/

/-- Reading a `true` variable at a torsor point. -/
theorem read_true {n : Type} [DecidableEq n] [Fintype n] (X : HSys n) (g : GL n ℂ) (i j : n) :
    Degree.read X g (MvPolynomial.X (true, i, j)) = ((g * X.P⁻¹)⁻¹ : GL n ℂ).val i j := by
  rw [Degree.read, MvPolynomial.aeval_X]; rfl

section Row

variable (ξ : ℂˣ) (N : ℕ)

theorem geo_li (hq : ∀ i, liPole ξ i ∈ qbar) : HGeometric (liMatrix ξ N).toSys := by
  have h := MTPaths.assembled (p := liPole ξ) (x := ((0 : ℂ), (1 : ℂˣ)))
    (y := ((1 : ℂ), (-1 : ℂˣ))) hq (by simp [Endpoint.Over]) (by simp [Endpoint.Over]) N
  exact MTGeo.assembled _ _ _ _ h

theorem torus_inv_li (t : ℂˣ) :
    ((liMatrix ξ N).toSys.T (t, 1) * (liMatrix ξ N).toSys.P⁻¹)⁻¹
      = gradeUnit (liMatrix ξ N).deg t * (liMatrix ξ N).P := by
  rw [TMatrix.toSys_T, TMatrix.toSys_P]
  simp only [mul_one, mul_inv_rev, inv_inv, mul_assoc, map_inv]
  group

/-- **Row lemma.** For `ξ` a root of unity with algebraic poles, a word `w` of length `L ≤ N`
and `e ∈ ℚ̄`, the number `e · straight(w)` is exhibited by `(e · straight(w)) · t^L`. -/
theorem exhibits_row (hq : ∀ i, liPole ξ i ∈ qbar) (hξ : IsOfFinOrder ξ)
    (w : Word Bool N) (e : qbar) :
    Exhibits HGeometric ((e : ℂ) * straight (liPole ξ) w.val)
      (Polynomial.C ((e : ℂ) * straight (liPole ξ) w.val) * Polynomial.X ^ w.val.length) := by
  obtain ⟨c, hc⟩ := (TMatrix.mem_bet_iff_sum _ _).mp (liMatrix_straight hξ N)
  have hrow : ∑ j, (c j : ℂ) * (liMatrix ξ N).P.val w j = straight (liPole ξ) w.val := by
    have h := congrFun hc w
    rw [Finset.sum_apply] at h
    rw [← h]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [Matrix.col, Rat.smul_def]
  let p : Poly (Word Bool N) :=
    ∑ j, MvPolynomial.C (e * algebraMap ℚ qbar (c j)) * MvPolynomial.X (true, w, j)
  refine ⟨.of (Word Bool N), (liMatrix ξ N).toSys, geo_li ξ N hq, p, ?_, ?_⟩
  · simp only [p, map_sum, map_mul, MvPolynomial.algHom_C, read_true]
    simp only [one_mul, inv_inv, TMatrix.toSys_P]
    rw [← hrow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [IntermediateField.algebraMap_apply, eq_ratCast, map_ratCast]
    ring
  · intro t
    simp only [p, map_sum, map_mul, MvPolynomial.algHom_C, read_true, torus_inv_li]
    have : ∀ j, (gradeUnit (liMatrix ξ N).deg t * (liMatrix ξ N).P).val w j
        = (t : ℂ) ^ w.val.length * (liMatrix ξ N).P.val w j := by
      intro j
      rw [Units.val_mul, gradeUnit_val, Matrix.diagonal_mul]
      rfl
    simp only [this]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    rw [← hrow, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [IntermediateField.algebraMap_apply, eq_ratCast, map_ratCast]
    ring

end Row

/-! ## Multiple zeta values -/

theorem liPole_one_alg : ∀ i, liPole (1 : ℂˣ) i ∈ qbar := fun i => by cases i <;> simp [liPole]

/-- **Every multiple zeta value `ζ(s)` is exhibited by `ζ(s)·t^{wt s}`.** -/
theorem exhibits_mzv {s : List ℕ} (hs : Hoffman.Admissible s) :
    Exhibits HGeometric (Hoffman.mzv s : ℂ)
      (Polynomial.C (Hoffman.mzv s : ℂ) * Polynomial.X ^ s.sum) := by
  have hlen : (Hoffman.code s).length = s.sum := Hoffman.code_length hs.1
  let w : Word Bool s.sum := ⟨Hoffman.code s, by simp [hlen]⟩
  have hA : straight (liPole (1 : ℂˣ)) (Hoffman.code s)
      = (-1) ^ s.length * (Hoffman.mzv s : ℂ) := by
    have h := Hoffman.Realization.assembled _ Hoffman.associator_kz s hs
    simpa [Hoffman.associator] using h
  have h := exhibits_row 1 s.sum liPole_one_alg IsOfFinOrder.one w ((-1) ^ s.length)
  have e : (((-1 : qbar) ^ s.length : qbar) : ℂ) * straight (liPole (1 : ℂˣ)) w.val
      = (Hoffman.mzv s : ℂ) := by
    change _ * straight _ (Hoffman.code s) = _
    rw [hA, ← mul_assoc]
    push_cast
    rw [← mul_pow]; simp
  rw [e] at h
  simpa [w, hlen] using h

/-! ## Polylogarithms at roots of unity -/

/-- **`Li_{d+1}(ξ)` at a root of unity is exhibited by `Li_{d+1}(ξ)·t^{d+1}`.** -/
theorem exhibits_pathLi (ξ : ℂˣ) (hq : ∀ i, liPole ξ i ∈ qbar) (hξ : IsOfFinOrder ξ) (d : ℕ) :
    Exhibits HGeometric (pathLi d ξ) (Polynomial.C (pathLi d ξ) * Polynomial.X ^ (d + 1)) := by
  let w : Word Bool (d + 1) := ⟨List.replicate d false ++ [true], by simp⟩
  have h := exhibits_row ξ (d + 1) hq hξ w (-1)
  have e : (((-1 : qbar)) : ℂ) * straight (liPole ξ) w.val = pathLi d ξ := by
    simp [pathLi, w]
  rw [e] at h
  simpa [w] using h

/-! ## Consequences -/

theorem mzv_ne_zero {s : List ℕ} (hs : Hoffman.Admissible s) : (Hoffman.mzv s : ℂ) ≠ 0 := by
  exact_mod_cast hs.mzv_pos.ne'

/-- Products of multiple zeta values: profile `(∏ ζ(s_i)) · t^{Σ wt s_i}`. -/
theorem exhibits_prod_mzv :
    ∀ L : List (List ℕ), (∀ s ∈ L, Hoffman.Admissible s) →
      Exhibits HGeometric ((L.map fun s => (Hoffman.mzv s : ℂ)).prod)
        (Polynomial.C ((L.map fun s => (Hoffman.mzv s : ℂ)).prod) *
          Polynomial.X ^ (L.map List.sum).sum)
  | [], _ => by simpa using (exhibits_one (geo := HGeometric))
  | s :: L, h => by
      simpa using Exhibits.mul_monomial (exhibits_mzv (h s (by simp)))
        (exhibits_prod_mzv L fun t ht => h t (by simp [ht]))

theorem exhibits_pi_pow : ∀ j : ℕ,
    Exhibits HGeometric ((Real.pi : ℂ) ^ j) (Polynomial.C ((Real.pi : ℂ) ^ j) * Polynomial.X ^ j)
  | 0 => by simpa using (exhibits_one (geo := HGeometric))
  | j + 1 => by
      simpa [pow_succ] using Exhibits.mul_monomial (exhibits_pi_pow j) exhibitsPi_monomial

theorem exhibits_pi_pow_mul_prod_mzv (j : ℕ) (L : List (List ℕ))
    (hL : ∀ s ∈ L, Hoffman.Admissible s) :
    Exhibits HGeometric ((Real.pi : ℂ) ^ j * (L.map fun s => (Hoffman.mzv s : ℂ)).prod)
      (Polynomial.C ((Real.pi : ℂ) ^ j * (L.map fun s => (Hoffman.mzv s : ℂ)).prod) *
        Polynomial.X ^ (j + (L.map List.sum).sum)) :=
  Exhibits.mul_monomial (exhibits_pi_pow j) (exhibits_prod_mzv L hL)

theorem pi_pow_mul_prod_mzv_ne_zero (j : ℕ) (L : List (List ℕ))
    (hL : ∀ s ∈ L, Hoffman.Admissible s) :
    (Real.pi : ℂ) ^ j * (L.map fun s => (Hoffman.mzv s : ℂ)).prod ≠ 0 := by
  refine mul_ne_zero (pow_ne_zero _ (by exact_mod_cast Real.pi_ne_zero)) ?_
  refine List.prod_ne_zero fun h0 => ?_
  obtain ⟨s, hs, e⟩ := List.mem_map.mp h0
  exact mzv_ne_zero (hL s hs) e

/-- **`π^j ∏ ζ(s_i)` is not a ℚ̄-combination of absolutely convergent integrals of semialgebraic
functions in fewer than `j + Σ wt(s_i)` variables.** -/
theorem pi_pow_mul_prod_mzv_not_mem_saSpan (j : ℕ) (L : List (List ℕ))
    (hL : ∀ s ∈ L, Hoffman.Admissible s) {q : ℕ} (hq : q < j + (L.map List.sum).sum) :
    (Real.pi : ℂ) ^ j * (L.map fun s => (Hoffman.mzv s : ℂ)).prod ∉ saSpan q :=
  not_mem_saSpan_of_exhibits_monomial (pi_pow_mul_prod_mzv_ne_zero j L hL)
    (exhibits_pi_pow_mul_prod_mzv j L hL) hq

/-- The same for `𝒦_q` (rational integrands). -/
theorem pi_pow_mul_prod_mzv_not_mem_kzSpan (j : ℕ) (L : List (List ℕ))
    (hL : ∀ s ∈ L, Hoffman.Admissible s) {q : ℕ} (hq : q < j + (L.map List.sum).sum) :
    (Real.pi : ℂ) ^ j * (L.map fun s => (Hoffman.mzv s : ℂ)).prod ∉ kzSpan q :=
  not_mem_kzSpan_of_exhibits_monomial (pi_pow_mul_prod_mzv_ne_zero j L hL)
    (exhibits_pi_pow_mul_prod_mzv j L hL) hq

/-- **`ℓ(π^j ∏ ζ(s_i)) ≥ j + Σ wt(s_i)`.** -/
theorem le_ell_pi_pow_mul_prod_mzv (j : ℕ) (L : List (List ℕ))
    (hL : ∀ s ∈ L, Hoffman.Admissible s) :
    ((j + (L.map List.sum).sum : ℕ) : ℕ∞) ≤
      ell ((Real.pi : ℂ) ^ j * (L.map fun s => (Hoffman.mzv s : ℂ)).prod) :=
  le_ell_of_exhibits_monomial (pi_pow_mul_prod_mzv_ne_zero j L hL)
    (exhibits_pi_pow_mul_prod_mzv j L hL)

/-- A single multiple zeta value of weight `w` is not in `𝒮_q` for `q < w`. -/
theorem mzv_not_mem_saSpan {s : List ℕ} (hs : Hoffman.Admissible s) {q : ℕ} (hq : q < s.sum) :
    (Hoffman.mzv s : ℂ) ∉ saSpan q :=
  not_mem_saSpan_of_exhibits_monomial (mzv_ne_zero hs) (exhibits_mzv hs) hq

theorem le_ell_mzv {s : List ℕ} (hs : Hoffman.Admissible s) :
    (s.sum : ℕ∞) ≤ ell (Hoffman.mzv s : ℂ) :=
  le_ell_of_exhibits_monomial (mzv_ne_zero hs) (exhibits_mzv hs)

theorem zeta_eq_mzv {k : ℕ} (hk : 2 ≤ k) : riemannZeta k = (Hoffman.mzv [k] : ℂ) :=
  (Hoffman.mzv_singleton hk).symm

/-- **`ζ(k) ∉ 𝒮_{k-1}`**, and `(ζ(3))^k`-type statements follow from the product form. -/
theorem riemannZeta_not_mem_saSpan {k : ℕ} (hk : 2 ≤ k) {q : ℕ} (hq : q < k) :
    riemannZeta k ∉ saSpan q := by
  rw [zeta_eq_mzv hk]
  exact mzv_not_mem_saSpan ⟨by simp; omega, by simp; omega⟩ (by simpa using hq)

/-- **`ζ(3)` is not a ℚ̄-combination of semialgebraic integrals in two variables.** -/
theorem zeta_three_not_mem_saSpan_two : riemannZeta 3 ∉ saSpan 2 :=
  riemannZeta_not_mem_saSpan (by norm_num) (by norm_num)

theorem le_ell_zeta_three : (3 : ℕ∞) ≤ ell (riemannZeta 3) := by
  have := le_ell_mzv (s := [3]) ⟨by simp, by simp⟩
  rwa [← zeta_eq_mzv (by norm_num)] at this

/-- **`ζ(3)^k ∉ 𝒮_{3k-1}`** for `k ≥ 1`. -/
theorem zeta_three_pow_not_mem_saSpan (k : ℕ) (hk : 1 ≤ k) :
    riemannZeta 3 ^ k ∉ saSpan (3 * k - 1) := by
  have h := pi_pow_mul_prod_mzv_not_mem_saSpan 0 (List.replicate k [3])
    (fun s hs => by rw [List.eq_of_mem_replicate hs]; exact ⟨by simp, by simp⟩)
    (q := 3 * k - 1) (by simp; omega)
  have e : riemannZeta 3 = (Hoffman.mzv [3] : ℂ) := by
    simpa using zeta_eq_mzv (k := 3) (by norm_num)
  rw [e]
  simpa [List.map_replicate, List.prod_replicate] using h

example : (Hoffman.mzv [5] : ℂ) ∉ saSpan 4 :=
  mzv_not_mem_saSpan ⟨by simp, by simp⟩ (by simp)

end SemialgMoments.MZV

end
