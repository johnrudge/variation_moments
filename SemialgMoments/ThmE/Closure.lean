module

public import SemialgMoments.ThmE.RatExpand
public import Mathlib.Algebra.MvPolynomial.Monad
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-!
# Theorem E: Lemma closure (2), the group structure on `A(B)`

Points are functions `Sig n → B`, with `Sig n = (n × n) ⊕ Unit`: a matrix and one extra coordinate
`d`, which stands for `det⁻¹`. `H` is the image of a subgroup of `GL n ℚ` under
`g ↦ (g, det g⁻¹)`. For every commutative `ℚ`-algebra `B`, the `B`-points of the zero set of the
vanishing ideal of `H` are closed under the product and under the polynomial inverse
`(g, d) ↦ (d • adj g, det g)`, and `x · x⁻¹ = 1` there.
-/

@[expose] public section
noncomputable section

namespace SemialgMoments.ThmE

open MvPolynomial Matrix
open scoped Classical
set_option linter.unusedSectionVars false

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Coordinates: a matrix entry or the extra coordinate. -/
abbrev Sig (n : Type*) := (n × n) ⊕ Unit

section Pts
variable {B : Type*}

def mat (x : Sig n → B) : Matrix n n B := fun i j => x (Sum.inl (i, j))
def dco (x : Sig n → B) : B := x (Sum.inr ())
def ofPair (g : Matrix n n B) (d : B) : Sig n → B
  | Sum.inl ij => g ij.1 ij.2
  | Sum.inr _ => d

@[simp] theorem mat_ofPair (g : Matrix n n B) (d : B) : mat (ofPair g d) = g := rfl
@[simp] theorem dco_ofPair (g : Matrix n n B) (d : B) : dco (ofPair g d) = d := rfl
theorem ofPair_mat_dco (x : Sig n → B) : ofPair (mat x) (dco x) = x := by
  funext s; rcases s with ⟨i, j⟩ | ⟨⟩ <;> rfl

variable [CommRing B]

def mulPt (x y : Sig n → B) : Sig n → B := ofPair (mat x * mat y) (dco x * dco y)
def invPt (x : Sig n → B) : Sig n → B := ofPair (dco x • adjugate (mat x)) (det (mat x))
def onePt : Sig n → B := ofPair 1 1

theorem mat_comp {B' : Type*} [CommRing B'] (φ : B →+* B') (x : Sig n → B) :
    mat (φ ∘ x) = φ.mapMatrix (mat x) := rfl
theorem dco_comp {B' : Type*} [CommRing B'] (φ : B →+* B') (x : Sig n → B) :
    dco (φ ∘ x) = φ (dco x) := rfl
theorem comp_ofPair {B' : Type*} [CommRing B'] (φ : B →+* B') (g : Matrix n n B) (d : B) :
    φ ∘ ofPair g d = ofPair (φ.mapMatrix g) (φ d) := by
  funext s; rcases s with ⟨i, j⟩ | ⟨⟩ <;> rfl

theorem comp_mulPt {B' : Type*} [CommRing B'] (φ : B →+* B') (x y : Sig n → B) :
    φ ∘ mulPt x y = mulPt (φ ∘ x) (φ ∘ y) := by
  simp [mulPt, comp_ofPair, mat_comp, dco_comp, map_mul]

theorem comp_invPt {B' : Type*} [CommRing B'] (φ : B →+* B') (x : Sig n → B) :
    φ ∘ invPt x = invPt (φ ∘ x) := by
  simp only [invPt, comp_ofPair, mat_comp, dco_comp]
  congr 1
  · rw [← RingHom.map_adjugate]; ext i j; simp [RingHom.mapMatrix_apply]
  · rw [RingHom.map_det]

theorem comp_onePt {B' : Type*} [CommRing B'] (φ : B →+* B') :
    φ ∘ (onePt : Sig n → B) = onePt := by
  simp [onePt, comp_ofPair, map_one]

theorem mulPt_assoc (x y z : Sig n → B) : mulPt (mulPt x y) z = mulPt x (mulPt y z) := by
  simp [mulPt, Matrix.mul_assoc, mul_assoc]

theorem mulPt_onePt (x : Sig n → B) : mulPt x onePt = x := by
  simp [mulPt, onePt, ofPair_mat_dco]

theorem onePt_mulPt (x : Sig n → B) : mulPt onePt x = x := by
  simp [mulPt, onePt, ofPair_mat_dco]

end Pts

/-- The image of `G` in `Sig n → ℚ`. -/
def Hset (G : Subgroup (GL n ℚ)) : Set (Sig n → ℚ) :=
  {x | ∃ g ∈ G, x = ofPair (g : Matrix n n ℚ) (det (g : Matrix n n ℚ))⁻¹}

variable (G : Subgroup (GL n ℚ))

theorem det_ne_zero_GL (g : GL n ℚ) : det (g : Matrix n n ℚ) ≠ 0 :=
  (Matrix.isUnit_iff_isUnit_det _).1 (Units.isUnit g) |>.ne_zero

theorem mulPt_mem_Hset {x y : Sig n → ℚ} (hx : x ∈ Hset G) (hy : y ∈ Hset G) :
    mulPt x y ∈ Hset G := by
  obtain ⟨g, hg, rfl⟩ := hx; obtain ⟨g', hg', rfl⟩ := hy
  refine ⟨g * g', G.mul_mem hg hg', ?_⟩
  simp [mulPt, Units.val_mul, det_mul, mul_inv, mul_comm]

theorem invPt_mem_Hset {x : Sig n → ℚ} (hx : x ∈ Hset G) : invPt x ∈ Hset G := by
  obtain ⟨g, hg, rfl⟩ := hx
  refine ⟨g⁻¹, G.inv_mem hg, ?_⟩
  have hd := det_ne_zero_GL g
  simp only [invPt, mat_ofPair, dco_ofPair]
  have hinv : ((g⁻¹ : GL n ℚ) : Matrix n n ℚ) = (det (g : Matrix n n ℚ))⁻¹ • adjugate g := by
    rw [Matrix.coe_units_inv, Matrix.inv_def, Ring.inverse_eq_inv']
  have hdet : det ((g⁻¹ : GL n ℚ) : Matrix n n ℚ) = (det (g : Matrix n n ℚ))⁻¹ := by
    rw [Matrix.coe_units_inv, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
  rw [hdet, hinv, inv_inv]

theorem mulPt_invPt_of_mem {x : Sig n → ℚ} (hx : x ∈ Hset G) : mulPt x (invPt x) = onePt := by
  obtain ⟨g, -, rfl⟩ := hx
  have hd := det_ne_zero_GL g
  simp only [mulPt, invPt, onePt, mat_ofPair, dco_ofPair]
  congr 1
  · rw [Matrix.mul_smul, Matrix.mul_adjugate, smul_smul, inv_mul_cancel₀ hd, one_smul]
  · exact inv_mul_cancel₀ hd

theorem onePt_mem_Hset : (onePt : Sig n → ℚ) ∈ Hset G :=
  ⟨1, G.one_mem, by simp [onePt]⟩

theorem invPt_mulPt_of_mem {x : Sig n → ℚ} (hx : x ∈ Hset G) : mulPt (invPt x) x = onePt := by
  obtain ⟨g, -, rfl⟩ := hx
  have hd := det_ne_zero_GL g
  simp only [mulPt, invPt, onePt, mat_ofPair, dco_ofPair]
  congr 1
  · rw [Matrix.smul_mul, Matrix.adjugate_mul, smul_smul, inv_mul_cancel₀ hd, one_smul]
  · exact mul_inv_cancel₀ hd

section Apts
variable {B : Type*} [CommRing B] [Algebra ℚ B]

theorem eval_eq_aeval_rat (h : Sig n → ℚ) (Q : MvPolynomial (Sig n) ℚ) :
    eval h Q = aeval h Q := by rw [aeval_def, Algebra.algebraMap_self]; rfl

theorem Apts_of_poly (F : Sig n → MvPolynomial (Sig n) ℚ)
    (hF : ∀ h ∈ Hset G, (fun s => eval h (F s)) ∈ Hset G) {x : Sig n → B}
    (hx : x ∈ Apts (Hset G) B) : (fun s => aeval x (F s)) ∈ Apts (Hset G) B := by
  intro Q hQ
  rw [← aeval_bind₁]
  apply hx
  intro h hh
  rw [eval_eq_aeval_rat, aeval_bind₁]
  have e : (fun s => aeval h (F s)) = fun s => eval h (F s) := by
    funext s; rw [eval_eq_aeval_rat]
  rw [e, ← eval_eq_aeval_rat]
  exact hQ _ (hF h hh)

theorem eval_eq_aeval_self (z : Sig n → B) (p : MvPolynomial (Sig n) B) :
    eval z p = aeval z p := by rw [aeval_def, Algebra.algebraMap_self]; rfl

theorem eq_on_Apts (F₁ F₂ : Sig n → MvPolynomial (Sig n) ℚ)
    (hF : ∀ h ∈ Hset G, ∀ s, eval h (F₁ s) = eval h (F₂ s)) {x : Sig n → B}
    (hx : x ∈ Apts (Hset G) B) (s : Sig n) : aeval x (F₁ s) = aeval x (F₂ s) := by
  have := hx (F₁ s - F₂ s) (fun h hh => by rw [map_sub, hF h hh s, sub_self])
  rwa [map_sub, sub_eq_zero] at this

/-- Evaluation of a point of polynomials. -/
theorem aeval_comp_mulPt {R : Type*} [CommRing R] [Algebra R B] (x : Sig n → B)
    (F₁ F₂ : Sig n → MvPolynomial (Sig n) R) :
    (fun s => aeval x (mulPt F₁ F₂ s)) = mulPt (fun s => aeval x (F₁ s)) (fun s => aeval x (F₂ s)) :=
  comp_mulPt (MvPolynomial.aeval (R := R) x).toRingHom F₁ F₂

theorem aeval_comp_invPt {R : Type*} [CommRing R] [Algebra R B] (x : Sig n → B)
    (F : Sig n → MvPolynomial (Sig n) R) :
    (fun s => aeval x (invPt F s)) = invPt (fun s => aeval x (F s)) :=
  comp_invPt (MvPolynomial.aeval (R := R) x).toRingHom F

theorem aeval_comp_onePt {R : Type*} [CommRing R] [Algebra R B] (x : Sig n → B) :
    (fun s => aeval x ((onePt : Sig n → MvPolynomial (Sig n) R) s)) = onePt :=
  comp_onePt (MvPolynomial.aeval (R := R) x).toRingHom 

theorem lmul_mem {h : Sig n → ℚ} (hh : h ∈ Hset G) {x : Sig n → B}
    (hx : x ∈ Apts (Hset G) B) : mulPt (ratPt h) x ∈ Apts (Hset G) B := by
  have := Apts_of_poly G (mulPt (fun s => C (h s)) X) (fun h' hh' => by
    have e := aeval_comp_mulPt (B := ℚ) h' (fun s => C (h s)) X
    simp only [← eval_eq_aeval_rat] at e
    rw [e]; simpa using mulPt_mem_Hset G hh hh') hx
  rw [aeval_comp_mulPt] at this
  have e1 : (fun s => aeval x (C (h s) : MvPolynomial (Sig n) ℚ)) = ratPt h := by
    funext s; simp [ratPt]
  have e2 : (fun s => aeval x (X s : MvPolynomial (Sig n) ℚ)) = x := by funext s; simp
  rwa [e1, e2] at this

theorem invPt_mem {x : Sig n → B} (hx : x ∈ Apts (Hset G) B) :
    invPt x ∈ Apts (Hset G) B := by
  have := Apts_of_poly G (invPt X) (fun h hh => by
    have e := aeval_comp_invPt (B := ℚ) h (X : Sig n → MvPolynomial (Sig n) ℚ)
    simp only [← eval_eq_aeval_rat] at e
    rw [e]; simpa using invPt_mem_Hset G hh) hx
  rw [aeval_comp_invPt] at this
  have e2 : (fun s => aeval x (X s : MvPolynomial (Sig n) ℚ)) = x := by funext s; simp
  rwa [e2] at this

theorem mulPt_invPt {x : Sig n → B} (hx : x ∈ Apts (Hset G) B) : mulPt x (invPt x) = onePt := by
  have := fun s => eq_on_Apts G (mulPt (X : Sig n → MvPolynomial (Sig n) ℚ) (invPt X)) onePt (fun h hh s => by
    have e := congrFun (aeval_comp_mulPt (R := ℚ) (B := ℚ) h X (invPt X)) s
    have e1 := aeval_comp_invPt (B := ℚ) h (X : Sig n → MvPolynomial (Sig n) ℚ)
    have e2 := congrFun (aeval_comp_onePt (R := ℚ) (B := ℚ) h) s
    simp only [← eval_eq_aeval_rat] at e e1 e2
    rw [e, e2, e1]; simpa using congrFun (mulPt_invPt_of_mem G hh) s) hx s
  funext s
  have e := congrFun (aeval_comp_mulPt (R := ℚ) x X (invPt X)) s
  rw [aeval_comp_invPt] at e
  have e2 := congrFun (aeval_comp_onePt (R := ℚ) x) s
  simp only [aeval_X] at e
  rw [← e2, ← this s, e]

theorem invPt_mulPt {x : Sig n → B} (hx : x ∈ Apts (Hset G) B) : mulPt (invPt x) x = onePt := by
  have := fun s => eq_on_Apts G (mulPt (invPt (X : Sig n → MvPolynomial (Sig n) ℚ)) X) onePt (fun h hh s => by
    have e := congrFun (aeval_comp_mulPt (R := ℚ) (B := ℚ) h (invPt X) X) s
    have e1 := aeval_comp_invPt (B := ℚ) h (X : Sig n → MvPolynomial (Sig n) ℚ)
    have e2 := congrFun (aeval_comp_onePt (R := ℚ) (B := ℚ) h) s
    simp only [← eval_eq_aeval_rat] at e e1 e2
    rw [e, e2, e1]; simpa using congrFun (invPt_mulPt_of_mem G hh) s) hx s
  funext s
  have e := congrFun (aeval_comp_mulPt (R := ℚ) x (invPt X) X) s
  rw [aeval_comp_invPt] at e
  have e2 := congrFun (aeval_comp_onePt (R := ℚ) x) s
  simp only [aeval_X] at e
  rw [← e2, ← this s, e]

/-- **Lemma closure (2).** `A(B)` is closed under the product. -/
theorem mulPt_mem {x y : Sig n → B} (hy : y ∈ Apts (Hset G) B) (hx : x ∈ Apts (Hset G) B) :
    mulPt y x ∈ Apts (Hset G) B := by
  intro Q hQ
  set P : MvPolynomial (Sig n) B :=
    bind₁ (mulPt X (fun s => C (x s))) (map (algebraMap ℚ B) Q) with hP
  have key : ∀ z : Sig n → B, eval z P = aeval (mulPt z x) Q := by
    intro z
    rw [hP, eval_eq_aeval_self, aeval_bind₁, aeval_comp_mulPt]
    simp only [aeval_X, aeval_C, Algebra.algebraMap_self, RingHom.id_apply]
    rw [← eval_eq_aeval_self, eval_map, aeval_def]
  rw [← key]
  refine vanish_of_vanish_H P (fun h hh => ?_) y hy
  rw [key]; exact lmul_mem G hh hx Q hQ

theorem algHom_mem {B' : Type*} [CommRing B'] [Algebra ℚ B'] (ψ : B →ₐ[ℚ] B')
    {x : Sig n → B} (hx : x ∈ Apts (Hset G) B) : ψ ∘ x ∈ Apts (Hset G) B' := by
  intro Q hQ
  rw [show (⇑ψ ∘ x) = fun i => ψ (x i) from rfl, ← comp_aeval_apply, hx Q hQ, map_zero]

end Apts

end SemialgMoments.ThmE
