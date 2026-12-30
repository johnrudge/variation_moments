module

public import SemialgMoments.ThmE.Tangent
public import SemialgMoments.ThmE.DerivExt
public import SemialgMoments.ThmE.Orbit
public import Mathlib.Algebra.Algebra.Hom.Rat
public import Mathlib.RingTheory.TotallySplit

/-!
# Theorem E: Lemma ranklemma (rank of an orbit)

The abstract algebraic core of Lemma ranklemma. A group `Γ` acts on a field `F` of characteristic
zero, with fixed field inside a subfield `K`, and through `ρ : Γ →* GL n ℚ` on rational matrices.
Linear forms `ℓ_a(g) = ∑ Y a p q · g p q` with coefficients in `F` are equivariant,
`ℓ_a(ρ γ · g) = γ • ℓ_a(g)`, and the values `ℓ_a(1)` are algebraically independent over `K`. Then
there are rational tangent vectors `ξ_1, …, ξ_r` at `1` of the Zariski closure of the image of
`Γ` (with the determinant coordinate) such that `det [ℓ_a(ξ_b)] ≠ 0`.
-/

@[expose] public section
noncomputable section

namespace SemialgMoments.ThmE

open MvPolynomial Matrix TrivSqZeroExt
open scoped Classical
set_option linter.unusedSectionVars false

variable {n : Type*} [Fintype n] [DecidableEq n]
variable {F : Type*} [Field F] [CharZero F]

/-- A linear form with coefficients in `F` on `L`-points. -/
def lin {L : Type*} [CommRing L] [Algebra F L] (Y : n → n → F) (v : Sig n → L) : L :=
  ∑ p, ∑ q, algebraMap F L (Y p q) * v (Sum.inl (p, q))

/-- The same form on rational matrices, with values in `F`. -/
def linQ (Y : n → n → F) (g : Matrix n n ℚ) : F :=
  ∑ p, ∑ q, Y p q * algebraMap ℚ F (g p q)

theorem lin_ratPt (Y : n → n → F) (x : Sig n → ℚ) :
    lin Y (ratPt x : Sig n → F) = linQ Y (mat x) := by
  simp [lin, linQ, ratPt, mat]

theorem lin_algHom {A L : Type*} [CommRing A] [Algebra F A] [CommRing L] [Algebra F L]
    (φ : A →ₐ[F] L) (Y : n → n → F) (v : Sig n → A) : φ (lin Y v) = lin Y (φ ∘ v) := by
  simp [lin, map_sum, map_mul, AlgHom.commutes]

theorem lin_mulPt_add {L : Type*} [CommRing L] [Algebra F L] (Y : n → n → F)
    (x v w : Sig n → L) : lin Y (mulPt x (v + w)) = lin Y (mulPt x v) + lin Y (mulPt x w) := by
  simp only [lin, mulPt, ofPair, mat, Matrix.mul_apply, Pi.add_apply, mul_add,
    Finset.sum_add_distrib]

theorem lin_mulPt_smul {L : Type*} [CommRing L] [Algebra F L] (Y : n → n → F)
    (x v : Sig n → L) (c : L) : lin Y (mulPt x (c • v)) = c * lin Y (mulPt x v) := by
  simp only [lin, mulPt, ofPair, mat, Matrix.mul_apply, Pi.smul_apply, smul_eq_mul,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    ?_
  refine Finset.sum_congr rfl fun _ _ => ?_
  ring

theorem lin_mulPt_sum {L : Type*} [CommRing L] [Algebra F L] (Y : n → n → F)
    (x : Sig n → L) {κ : Type*} (S : Finset κ) (e : κ → L) (v : κ → Sig n → L) :
    lin Y (mulPt x (∑ α ∈ S, e α • v α)) = ∑ α ∈ S, e α * lin Y (mulPt x (v α)) := by
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    simp [lin, mulPt, ofPair, mat, Matrix.mul_apply]
  | insert a S ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, lin_mulPt_add, lin_mulPt_smul, ih]

/-- The derivation `D` as a ring map into the dual numbers. -/
def derivHom {L : Type*} [Field L] [Algebra F L] (D : Derivation F L L) :
    L →+* TrivSqZeroExt L L where
  toFun x := inl x + inr (D x)
  map_one' := by ext <;> simp
  map_mul' x y := by
    ext
    · simp
    · simp [snd_mul, Derivation.leibniz, smul_eq_mul]; ring
  map_zero' := by ext <;> simp
  map_add' x y := by ext <;> simp

/-- The polynomial `v ↦ det [ℓ_a(v ξ_j)]` and its values. -/
theorem aeval_detPoly {B : Type*} [CommRing B] [Algebra F B] [Algebra ℚ B]
    {r : ℕ} (Y : Fin r → n → n → F) (ξ : Fin r → Sig n → ℚ) (v : Sig n → B) :
    aeval v (Matrix.of fun j a =>
        lin (Y a) (mulPt (X : Sig n → MvPolynomial (Sig n) F) (ratPt (ξ j)))).det
      = (Matrix.of fun j a => lin (Y a) (mulPt v (ratPt (ξ j)))).det := by
  rw [AlgHom.map_det]; congr 1; ext j a
  simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, of_apply]
  rw [lin_algHom]; congr 1
  have h1 : (⇑(aeval v) ∘ mulPt (X : Sig n → MvPolynomial (Sig n) F) (ratPt (ξ j)))
      = mulPt (⇑(aeval v) ∘ X) (⇑(aeval v) ∘ ratPt (ξ j)) :=
    comp_mulPt (aeval v : MvPolynomial (Sig n) F →ₐ[F] B).toRingHom _ _
  rw [h1]; congr 1
  · funext s; simp
  · funext s
    simp only [Function.comp_apply, ratPt]
    exact RingHom.map_rat_algebraMap (aeval v : MvPolynomial (Sig n) F →ₐ[F] B).toRingHom _

variable {Γ : Type*} [Group Γ] [MulSemiringAction Γ F]
variable (ρ : Γ →* GL n ℚ) {r : ℕ} (Y : Fin r → n → n → F)

/-- Steps 3–5 of Lemma ranklemma, at a point `x̄` of `A(L)` whose image under the forms is
algebraically independent over `F`. -/
theorem rank_of_generic
    (hY : ∀ (γ : Γ) (g : Matrix n n ℚ) a,
      linQ (Y a) ((ρ γ : Matrix n n ℚ) * g) = γ • linQ (Y a) g)
    {L : Type*} [Field L] [Algebra F L] [Algebra ℚ L] [IsScalarTower ℚ F L]
    {x : Sig n → L} (hx : x ∈ Apts (Hset ρ.range) L)
    (hind : AlgebraicIndependent F fun a => lin (Y a) x) :
    ∃ ξ : Fin r → Sig n → ℚ, (∀ j, ξ j ∈ Tset ρ.range (onePt : Sig n → ℚ)) ∧
      (Matrix.of fun j a => linQ (Y a) (mat (ξ j))).det ≠ 0 := by
  set G := ρ.range
  -- Step 3: derivations and tangent vectors
  obtain ⟨D, hD⟩ := exists_derivations_dual hind
  set u : Fin r → Sig n → L := fun j s => D j (x s) with hu
  have hut : ∀ j, u j ∈ Tset G x := by
    intro j
    have := algHom_mem G (derivHom (D j)).toRatAlgHom hx
    exact this
  have hlu : ∀ j a, lin (Y a) (u j) = if a = j then 1 else 0 := by
    intro j a
    rw [← hD a j]
    simp only [lin, hu]
    rw [map_sum]; refine Finset.sum_congr rfl fun p _ => ?_
    rw [map_sum]; refine Finset.sum_congr rfl fun q _ => ?_
    rw [Derivation.leibniz, Derivation.map_algebraMap, smul_zero, add_zero, smul_eq_mul]
  -- Step 4: translate to the identity and expand in a rational basis
  have hβ := fun j => tangent_at G hx (hut j)
  choose β hβT hβu using hβ
  set b := Module.Free.chooseBasis ℚ L
  set c : Fin r → _ → Sig n → ℚ := fun j α s => b.repr (β j s) α with hc
  set S : Fin r → Finset _ := fun j =>
    Finset.univ.biUnion (fun s => (b.repr (β j s)).support) with hS
  have hexp := fun j => tangent_one_expand G b (hβT j)
  -- Step 5a: some choice of basis indices gives a nonzero determinant over `L`
  have hM : (Matrix.of fun j a => lin (Y a) (u j)).det = 1 := by
    have : (Matrix.of fun j a => lin (Y a) (u j)) = 1 := by
      ext j a; rw [of_apply, hlu, one_apply]
      by_cases h : a = j
      · rw [ite_eq_left h, ite_eq_left h.symm]
      · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]
    rw [this, det_one]
  have hrow : ∀ j, (fun a => lin (Y a) (u j)) =
      ∑ α ∈ S j, b α • fun a => lin (Y a) (mulPt x (ratPt (c j α))) := by
    intro j; funext a
    rw [hβu j, (hexp j).2, lin_mulPt_sum, Finset.sum_apply]
    rfl
  obtain ⟨k, -, hk⟩ : ∃ k ∈ Fintype.piFinset S,
      (Matrix.of fun j a => lin (Y a) (mulPt x (ratPt (c j (k j))))).det ≠ 0 := by
    by_contra hcon
    push Not at hcon
    apply one_ne_zero (α := L)
    rw [← hM]
    change detRowAlternating (fun j a => lin (Y a) (u j)) = 0
    rw [show (fun j a => lin (Y a) (u j)) = fun j =>
      ∑ α ∈ S j, b α • fun a => lin (Y a) (mulPt x (ratPt (c j α))) from funext hrow]
    have key := MultilinearMap.map_sum_finset
      (detRowAlternating : AlternatingMap L (Fin r → L) L (Fin r)).toMultilinearMap
      (fun j α => b α • fun a => lin (Y a) (mulPt x (ratPt (c j α)))) S
    simp only [AlternatingMap.coe_multilinearMap] at key
    rw [key]
    refine Finset.sum_eq_zero fun k hk => ?_
    rw [AlternatingMap.map_smul_univ]
    have := hcon k hk
    rw [show detRowAlternating (fun j a => lin (Y a) (mulPt x (ratPt (c j (k j)))))
      = (Matrix.of fun j a => lin (Y a) (mulPt x (ratPt (c j (k j))))).det from rfl, this,
      smul_zero]
  refine ⟨fun j => c j (k j), fun j => (hexp j).1 _, fun hdet => ?_⟩
  -- Step 5b: the polynomial `m(v) = det [ℓ_a(v ξ_j)]` vanishes on `H`, hence at `x`
  set ξ : Fin r → Sig n → ℚ := fun j => c j (k j) with hξ
  set m := (Matrix.of fun j a =>
    lin (Y a) (mulPt (X : Sig n → MvPolynomial (Sig n) F) (ratPt (ξ j)))).det with hm
  have hvan : ∀ h ∈ Hset G, eval (ratPt h) m = 0 := by
    rintro h ⟨g, ⟨γ, rfl⟩, rfl⟩
    have he : eval (ratPt (ofPair ((ρ γ : GL n ℚ) : Matrix n n ℚ)
        (det ((ρ γ : GL n ℚ) : Matrix n n ℚ))⁻¹) : Sig n → F) m
        = aeval (ratPt (ofPair ((ρ γ : GL n ℚ) : Matrix n n ℚ)
        (det ((ρ γ : GL n ℚ) : Matrix n n ℚ))⁻¹) : Sig n → F) m := by
      rw [aeval_def, Algebra.algebraMap_self]; rfl
    rw [he, hm, aeval_detPoly]
    have hent : (Matrix.of fun j a => lin (Y a) (mulPt (ratPt (ofPair
        ((ρ γ : GL n ℚ) : Matrix n n ℚ) (det ((ρ γ : GL n ℚ) : Matrix n n ℚ))⁻¹) : Sig n → F)
        (ratPt (ξ j))))
        = (MulSemiringAction.toRingHom Γ F γ).mapMatrix
          (Matrix.of fun j a => linQ (Y a) (mat (ξ j))) := by
      ext j a
      have hr : ∀ z : Sig n → ℚ, (ratPt z : Sig n → F) = ⇑(algebraMap ℚ F) ∘ z := fun _ => rfl
      rw [of_apply, hr, hr, ← comp_mulPt, ← hr, lin_ratPt]
      simp only [mulPt, mat_ofPair, hY, RingHom.mapMatrix_apply, Matrix.map_apply, of_apply]
      rfl
    rw [hent, ← RingHom.map_det, hdet, map_zero]
  apply hk
  have := vanish_of_vanish_H_alg (L := L) m hvan x hx
  rw [hm, aeval_detPoly] at this
  exact this

theorem eval_eq_aeval_F {σ : Type*} (z : σ → F) (P : MvPolynomial σ F) :
    eval z P = aeval z P := by
  rw [aeval_def, Algebra.algebraMap_self]; rfl

/-- **Lemma ranklemma** (algebraic core). If the forms `ℓ_a` are equivariant and the values
`ℓ_a(1)` are algebraically independent over `K`, then some `r` rational tangent vectors at `1`
of the Zariski closure of the image of `Γ` have `det [ℓ_a(ξ_j)] ≠ 0`. -/
theorem rank_lemma (K : Subfield F) (hK : ∀ x : F, (∀ γ : Γ, γ • x = x) → x ∈ K)
    (hY : ∀ (γ : Γ) (g : Matrix n n ℚ) a,
      linQ (Y a) ((ρ γ : Matrix n n ℚ) * g) = γ • linQ (Y a) g)
    (hw : AlgebraicIndependent K fun a => linQ (Y a) 1) :
    ∃ ξ : Fin r → Sig n → ℚ, (∀ j, ξ j ∈ Tset ρ.range (onePt : Sig n → ℚ)) ∧
      (Matrix.of fun j a => linQ (Y a) (mat (ξ j))).det ≠ 0 := by
  set G := ρ.range
  let A := MvPolynomial (Sig n) F
  let J : Ideal A := Ideal.span (map (algebraMap ℚ F) '' vanI (Hset G))
  let Λ : Fin r → A := fun a => lin (Y a) (X : Sig n → A)
  -- elements of `J` vanish on `H`
  have hJ : ∀ P ∈ J, ∀ h ∈ Hset G, eval (ratPt h) P = 0 := by
    intro P hP h hh
    have hle : J ≤ RingHom.ker (eval (ratPt h : Sig n → F)) := by
      refine Ideal.span_le.2 ?_
      rintro _ ⟨Q, hQ, rfl⟩
      rw [SetLike.mem_coe, RingHom.mem_ker, eval_map, ← aeval_def, aeval_ratPt, hQ h hh,
        map_zero]
    exact hle hP
  have horb : ∀ (γ : Γ) a, lin (Y a) (ratPt (ofPair ((ρ γ : GL n ℚ) : Matrix n n ℚ)
      (det ((ρ γ : GL n ℚ) : Matrix n n ℚ))⁻¹) : Sig n → F) = γ • linQ (Y a) 1 := by
    intro γ a; rw [lin_ratPt, mat_ofPair, ← hY, mul_one]
  have hevΛ : ∀ (Q : MvPolynomial (Fin r) F) (z : Sig n → F),
      eval z (aeval Λ Q) = eval (fun a => lin (Y a) z) Q := by
    intro Q z
    rw [eval_eq_aeval_F, eval_eq_aeval_F, comp_aeval_apply]
    congr 2; funext a
    rw [lin_algHom]; congr 1; funext s; simp
  -- Step 2: a minimal prime on which the forms stay independent
  obtain ⟨p, hpmin, hp⟩ : ∃ p ∈ J.minimalPrimes,
      ∀ Q : MvPolynomial (Fin r) F, aeval Λ Q ∈ p → Q = 0 := by
    by_contra hcon
    simp only [not_exists, not_and, not_forall] at hcon
    choose Qf hQf hQf0 using hcon
    have hfin := Ideal.finite_minimalPrimes_of_isNoetherianRing (R := A) J
    set Q := ∏ q ∈ hfin.toFinset.attach, Qf q.1 (hfin.mem_toFinset.1 q.2) with hQ
    have hQ0 : Q ≠ 0 := Finset.prod_ne_zero_iff.2 fun q _ => hQf0 _ _
    have hrad : aeval Λ Q ∈ J.radical := by
      rw [← Ideal.sInf_minimalPrimes, Submodule.mem_sInf]
      intro q hq
      have hmem : (⟨q, hfin.mem_toFinset.2 hq⟩ : hfin.toFinset) ∈ hfin.toFinset.attach :=
        Finset.mem_attach _ _
      rw [hQ, ← Finset.mul_prod_erase _ _ hmem, map_mul]
      exact Ideal.mul_mem_right _ _ (hQf q hq)
    obtain ⟨k, hk⟩ := hrad
    apply hQ0
    refine eq_zero_of_vanish_orbit K hK hw Q fun γ => ?_
    have h1 := hJ _ hk _ ⟨ρ γ, ⟨γ, rfl⟩, rfl⟩
    rw [map_pow, hevΛ] at h1
    simp only [horb] at h1
    by_contra hne
    exact pow_ne_zero k hne h1
  -- Step 3: the generic point of the component `p`
  have := hpmin.1.1
  let D := A ⧸ p
  let L := FractionRing D
  have : IsScalarTower ℚ F L := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  let x : Sig n → L := fun s => algebraMap D L (Ideal.Quotient.mk p (X s))
  have hxP : ∀ P : A, aeval x P = algebraMap D L (Ideal.Quotient.mk p P) := by
    intro P
    have : (aeval x : A →ₐ[F] L) =
        (IsScalarTower.toAlgHom F D L).comp (Ideal.Quotient.mkₐ F p) := by
      apply MvPolynomial.algHom_ext; intro s; simp [x]; rfl
    rw [this]; rfl
  have hx : x ∈ Apts (Hset G) L := by
    intro Q hQ
    rw [← aeval_map_algebraMap F x Q, hxP,
      Ideal.Quotient.eq_zero_iff_mem.2 (hpmin.1.2 (Ideal.subset_span ⟨Q, hQ, rfl⟩)), map_zero]
  have hind : AlgebraicIndependent F fun a => lin (Y a) x := by
    rw [algebraicIndependent_iff]
    intro Q hQ
    apply hp Q
    have h1 : aeval (fun a => lin (Y a) x) Q = algebraMap D L (Ideal.Quotient.mk p (aeval Λ Q)) := by
      rw [← hxP, comp_aeval_apply]
      congr 2; funext a
      rw [lin_algHom]; congr 1; funext s; simp
    rw [h1] at hQ
    have h2 := (IsFractionRing.injective D L) (hQ.trans (map_zero _).symm)
    exact Ideal.Quotient.eq_zero_iff_mem.1 h2
  exact rank_of_generic ρ Y hY hx hind

theorem dual_eq_sum (f : Matrix n n ℚ →ₗ[ℚ] ℚ) (M : Matrix n n ℚ) :
    f M = ∑ p, ∑ q, f (Matrix.single p q 1) * M p q := by
  conv_lhs => rw [Matrix.matrix_eq_sum_single M]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  rw [show Matrix.single p q (M p q) = M p q • Matrix.single p q 1 by
    rw [Matrix.smul_single, smul_eq_mul, mul_one], map_smul, smul_eq_mul, mul_comm]

/-- **Lemma liealg.** The matrix part of a rational tangent vector at `1` lies in the rational
span of the elements `ρ γ - 1`. -/
theorem liealg {ξ : Sig n → ℚ} (hξ : ξ ∈ Tset ρ.range (onePt : Sig n → ℚ)) :
    mat ξ ∈ Submodule.span ℚ (Set.range fun γ : Γ => (ρ γ : Matrix n n ℚ) - 1) := by
  by_contra hnot
  obtain ⟨f, hfξ, hfle⟩ := Submodule.exists_le_ker_of_notMem hnot
  -- the polynomial `(g, d) ↦ f(g - 1)` vanishes on `H`
  set P : MvPolynomial (Sig n) ℚ := ∑ p, ∑ q,
    C (f (Matrix.single p q 1)) * (X (Sum.inl (p, q)) - C ((1 : Matrix n n ℚ) p q)) with hP
  have hPv : P ∈ vanI (Hset ρ.range) := by
    rintro _ ⟨g, ⟨γ, rfl⟩, rfl⟩
    have h1 : eval (ofPair ((ρ γ : GL n ℚ) : Matrix n n ℚ)
        (det ((ρ γ : GL n ℚ) : Matrix n n ℚ))⁻¹) P = f ((ρ γ : Matrix n n ℚ) - 1) := by
      rw [dual_eq_sum f]
      simp [hP, ofPair, Matrix.sub_apply]
    rw [h1]
    exact hfle (Submodule.subset_span ⟨γ, rfl⟩)
  have h2 := hξ P hPv
  apply hfξ
  have h3 := congrArg TrivSqZeroExt.snd h2
  rw [dual_eq_sum f]
  simpa [hP, dualPt, onePt, ofPair, snd_sum, snd_mul, algebraMap_eq_inl', mat, mul_comm] using h3

/-- The forms `ℓ_a` together, as a `ℚ`-linear map. -/
def linMap : Matrix n n ℚ →ₗ[ℚ] (Fin r → F) where
  toFun M a := linQ (Y a) M
  map_add' M N := by
    funext a; simp [linQ, mul_add, Finset.sum_add_distrib]
  map_smul' c M := by
    funext a
    simp only [linQ, Matrix.smul_apply, smul_eq_mul, map_mul, Pi.smul_apply, RingHom.id_apply,
      Algebra.smul_def]
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ => ?_
    ring

/-- **Lemma ranklemma, group form.** If the forms are equivariant and their values at `1` are
algebraically independent over `K`, then there are `r` vectors in the rational span of the
differences `γ • w - w`, `w = (ℓ_a(1))_a`, with nonzero determinant. -/
theorem rank_lemma_orbit (K : Subfield F) (hK : ∀ x : F, (∀ γ : Γ, γ • x = x) → x ∈ K)
    (hY : ∀ (γ : Γ) (g : Matrix n n ℚ) a,
      linQ (Y a) ((ρ γ : Matrix n n ℚ) * g) = γ • linQ (Y a) g)
    (hw : AlgebraicIndependent K fun a => linQ (Y a) 1) :
    ∃ v : Fin r → Fin r → F,
      (∀ j, v j ∈ Submodule.span ℚ
        (Set.range fun γ : Γ => fun a => γ • linQ (Y a) 1 - linQ (Y a) 1)) ∧
      (Matrix.of v).det ≠ 0 := by
  obtain ⟨ξ, hξ, hdet⟩ := rank_lemma ρ Y K hK hY hw
  refine ⟨fun j a => linQ (Y a) (mat (ξ j)), fun j => ?_, hdet⟩
  have h1 := Submodule.mem_map_of_mem (f := linMap Y) (liealg ρ (hξ j))
  rw [LinearMap.map_span, ← Set.range_comp] at h1
  have hset : (⇑(linMap Y) ∘ fun γ : Γ => (ρ γ : Matrix n n ℚ) - 1)
      = fun γ a => γ • linQ (Y a) 1 - linQ (Y a) 1 := by
    funext γ a
    change linQ (Y a) ((ρ γ : Matrix n n ℚ) - 1) = _
    rw [← hY γ 1 a, mul_one]
    simp [linQ, Matrix.sub_apply, mul_sub, Finset.sum_sub_distrib]
  rw [hset] at h1
  exact h1

end SemialgMoments.ThmE
