module

public import SemialgMoments.ThmE.RankLemma

/-!
# Theorem E: the rank lemma for a tuple with finitely generated orbits

Let `Γ` act on a field `F` of characteristic zero. If the `ℚ`-span of the orbit of each entry
of a tuple `y` is finite dimensional (Lemma lattice), the action on the span `V` of the orbit of
`y` is a rational representation `ρ`, and `g ↦ g y` gives equivariant linear forms with
`y(1) = y`. The rank lemma then yields rational combinations `q_j` of group elements such that

* `det [∑_γ q_j(γ) (γ y_{J a} - y_{J a})] ≠ 0` (Lemma ranklemma), and
* `∑_i ∂_i P(y) ∑_γ q_j(γ) (γ y_i - y_i) = 0` for every `P` over `F` vanishing on the orbit of
  `y` (Lemmas liealg and vanish).
-/

@[expose] public section
noncomputable section

namespace SemialgMoments.ThmE

open MvPolynomial Matrix TrivSqZeroExt
open scoped Classical
set_option linter.unusedSectionVars false

/-- Taylor formula at a dual point, for polynomials with coefficients in any commutative ring. -/
theorem aeval_dualPt_gen {σ R B : Type*} [Fintype σ] [CommRing R] [CommRing B] [Algebra R B]
    (Q : MvPolynomial σ R) (c v : σ → B) :
    aeval (fun s => (inl (c s) + inr (v s) : TrivSqZeroExt B B)) Q
      = inl (aeval c Q) + inr (∑ s, aeval c (pderiv s Q) * v s) := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp [pderiv_C, algebraMap_eq_inl']
  | add p q hp hq =>
    simp only [map_add, hp, hq, add_mul, Finset.sum_add_distrib, inl_add, inr_add]
    abel
  | mul_X p i hp =>
    simp only [map_mul, hp, aeval_X]
    ext
    · simp
    · simp only [snd_mul, fst_add, fst_inl, fst_inr, snd_add, snd_inl, snd_inr, add_zero,
        zero_add, smul_eq_mul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
      simp only [Derivation.leibniz, pderiv_X, smul_eq_mul, map_add, map_mul, aeval_X, add_mul,
        Finset.sum_add_distrib, Pi.single_apply]
      simp [Finset.sum_mul, Finset.mul_sum, mul_comm, mul_left_comm, mul_assoc]

variable {F : Type*} [Field F] [CharZero F]
variable (Γ : Type*) [Group Γ] [MulSemiringAction Γ F]
variable {ι : Type*} [Fintype ι] (y : ι → F)

/-- The orbit map `γ ↦ γ • y`. -/
def orb (γ : Γ) : ι → F := fun i => γ • y i

/-- The `ℚ`-span of the orbit of `y`. -/
def orbSpan : Submodule ℚ (ι → F) := Submodule.span ℚ (Set.range (orb Γ y))

theorem smul_rat {Γ : Type*} [Group Γ] [MulSemiringAction Γ F] (γ : Γ) (q : ℚ) (a : F) : γ • (q • a) = q • (γ • a) := by
  rw [Algebra.smul_def, Algebra.smul_def, smul_mul']
  congr 1
  exact RingHom.map_rat_algebraMap (MulSemiringAction.toRingHom Γ F γ) q

/-- The action of `γ` on tuples, as a `ℚ`-linear map. -/
def actTuple (γ : Γ) : (ι → F) →ₗ[ℚ] (ι → F) where
  toFun v i := γ • v i
  map_add' v w := by funext i; simp [smul_add]
  map_smul' q v := by funext i; simp [smul_rat]

theorem actTuple_mem (γ : Γ) {v : ι → F} (hv : v ∈ orbSpan Γ y) :
    actTuple Γ γ v ∈ orbSpan Γ y := by
  have h := Submodule.apply_mem_span_image_of_mem_span (actTuple Γ (ι := ι) (F := F) γ) hv
  refine Submodule.span_mono ?_ h
  rintro _ ⟨_, ⟨δ, rfl⟩, rfl⟩
  exact ⟨γ * δ, by funext i; simp [actTuple, orb, mul_smul]⟩

/-- The action on the orbit span. -/
def actEnd : Γ →* Module.End ℚ (orbSpan Γ y) where
  toFun γ :=
    { toFun := fun v => ⟨actTuple Γ γ v, actTuple_mem Γ y γ v.2⟩
      map_add' := fun v w => by ext1; simp
      map_smul' := fun q v => by ext1; simp }
  map_one' := by ext v i; simp [actTuple]
  map_mul' γ δ := by ext v i; simp [actTuple, mul_smul]

theorem y_mem : y ∈ orbSpan Γ y :=
  Submodule.subset_span ⟨1, by funext i; simp [orb]⟩

variable [FiniteDimensional ℚ (orbSpan Γ y)]

/-- A basis of the orbit span. -/
def bV : Module.Basis (Fin (Module.finrank ℚ (orbSpan Γ y))) ℚ (orbSpan Γ y) :=
  Module.finBasis ℚ _

/-- The representation on the orbit span, in the basis `bV`. -/
def repr : Γ →* GL (Fin (Module.finrank ℚ (orbSpan Γ y))) ℚ :=
  (Units.map (Matrix.toLinAlgEquiv (bV Γ y)).symm.toRingEquiv.toMonoidHom).comp
    (actEnd Γ y).toHomUnits

theorem toLin_repr (γ : Γ) :
    Matrix.toLinAlgEquiv (bV Γ y) (repr Γ y γ : Matrix _ _ ℚ) = actEnd Γ y γ := by
  simp [repr]

/-- The equivariant forms `g ↦ (g y)_i`. -/
def formY (i : ι) : Fin (Module.finrank ℚ (orbSpan Γ y)) →
    Fin (Module.finrank ℚ (orbSpan Γ y)) → F :=
  fun p q => algebraMap ℚ F ((bV Γ y).repr ⟨y, y_mem Γ y⟩ q) * ((bV Γ y p : orbSpan Γ y) : ι → F) i

theorem linQ_formY (i : ι) (g : Matrix _ _ ℚ) :
    linQ (formY Γ y i) g =
      ((Matrix.toLinAlgEquiv (bV Γ y) g ⟨y, y_mem Γ y⟩ : orbSpan Γ y) : ι → F) i := by
  rw [Matrix.toLinAlgEquiv_apply]
  simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
    Matrix.mulVec, dotProduct, linQ, formY]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Algebra.smul_def, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [map_mul]; ring

theorem formY_equivariant (γ : Γ) (g : Matrix _ _ ℚ) (i : ι) :
    linQ (formY Γ y i) ((repr Γ y γ : Matrix _ _ ℚ) * g) = γ • linQ (formY Γ y i) g := by
  rw [linQ_formY, linQ_formY, map_mul, toLin_repr Γ]
  rfl

theorem formY_one (i : ι) : linQ (formY Γ y i) 1 = y i := by
  rw [linQ_formY, map_one]; rfl

end SemialgMoments.ThmE

namespace SemialgMoments.ThmE

open MvPolynomial Matrix TrivSqZeroExt
open scoped Classical

variable {F : Type*} [Field F] [CharZero F]
variable {Γ : Type*} [Group Γ] [MulSemiringAction Γ F]
variable {ι : Type*} [Fintype ι]

theorem finiteDimensional_orbSpan (y : ι → F)
    (h : ∀ i, FiniteDimensional ℚ (Submodule.span ℚ (Set.range fun γ : Γ => γ • y i))) :
    FiniteDimensional ℚ (orbSpan Γ y) := by
  set W := fun i => Submodule.span ℚ (Set.range fun γ : Γ => γ • y i)
  have hmem : ∀ v ∈ orbSpan Γ y, ∀ i, v i ∈ W i := by
    intro v hv i
    have h1 := Submodule.apply_mem_span_image_of_mem_span
      (LinearMap.proj (R := ℚ) (φ := fun _ : ι => F) i) hv
    refine Submodule.span_mono ?_ h1
    rintro _ ⟨_, ⟨γ, rfl⟩, rfl⟩
    exact ⟨γ, rfl⟩
  let Φ : orbSpan Γ y →ₗ[ℚ] (∀ i, W i) :=
    { toFun := fun v i => ⟨(v : ι → F) i, hmem v v.2 i⟩
      map_add' := fun v w => by funext i; ext1; simp
      map_smul' := fun q v => by funext i; ext1; simp }
  have hinj : Function.Injective Φ := by
    intro v w hvw
    ext1; funext i
    exact congrArg Subtype.val (congrFun hvw i)
  exact Module.Finite.of_injective Φ hinj

/-- A ring map from rational to `F`-valued dual numbers. -/
def dualMap : TrivSqZeroExt ℚ ℚ →+* TrivSqZeroExt F F where
  toFun x := inl (algebraMap ℚ F x.fst) + inr (algebraMap ℚ F x.snd)
  map_one' := by ext <;> simp
  map_mul' x y := by ext <;> simp [snd_mul, mul_comm, add_comm]
  map_zero' := by ext <;> simp
  map_add' x y := by ext <;> simp [add_comm, add_left_comm]

/-- **Lemmas ranklemma, liealg and vanish**, for a tuple whose orbits span finite dimensional
rational spaces. -/
theorem rank_q (K : Subfield F) (hK : ∀ x : F, (∀ γ : Γ, γ • x = x) → x ∈ K) (y : ι → F)
    (hfin : ∀ i, FiniteDimensional ℚ (Submodule.span ℚ (Set.range fun γ : Γ => γ • y i)))
    {r : ℕ} (J : Fin r → ι) (hw : AlgebraicIndependent K (y ∘ J)) :
    ∃ q : Fin r → (Γ →₀ ℚ),
      (Matrix.of fun j a => (q j).sum fun γ c => (c : F) * (γ • y (J a) - y (J a))).det ≠ 0 ∧
      ∀ j, ∀ P : MvPolynomial ι F, (∀ γ : Γ, aeval (fun i => γ • y i) P = 0) →
        ∑ i, aeval y (pderiv i P) * ((q j).sum fun γ c => (c : F) * (γ • y i - y i)) = 0 := by
  have := finiteDimensional_orbSpan y hfin
  set ρ := repr Γ y
  set Y := formY Γ y
  have hY : ∀ (γ : Γ) (g : Matrix _ _ ℚ) a,
      linQ ((Y ∘ J) a) ((ρ γ : Matrix _ _ ℚ) * g) = γ • linQ ((Y ∘ J) a) g :=
    fun γ g a => formY_equivariant Γ y γ g (J a)
  have hw' : AlgebraicIndependent K fun a => linQ ((Y ∘ J) a) 1 := by
    convert hw using 1; funext a; exact formY_one Γ y (J a)
  obtain ⟨ξ, hξ, hdet⟩ := rank_lemma ρ (Y ∘ J) K hK hY hw'
  have hq : ∀ j, ∃ q : Γ →₀ ℚ, (q.sum fun γ c => c • ((ρ γ : Matrix _ _ ℚ) - 1)) = mat (ξ j) :=
    fun j => Finsupp.mem_span_range_iff_exists_finsupp.1 (liealg ρ (hξ j))
  choose q hq using hq
  -- the values of the forms on `ξ j`
  have hval : ∀ j i, linQ (Y i) (mat (ξ j)) =
      (q j).sum fun γ c => (c : F) * (γ • y i - y i) := by
    intro j i
    rw [← hq j]
    have hlin : ∀ (c : ℚ) (g : Matrix _ _ ℚ), linQ (Y i) (c • g) = (c : F) * linQ (Y i) g := by
      intro c g
      simp only [linQ, Matrix.smul_apply, smul_eq_mul, map_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
      rw [eq_ratCast]; ring
    have hadd : ∀ g h : Matrix _ _ ℚ, linQ (Y i) (g + h) = linQ (Y i) g + linQ (Y i) h := by
      intro g h; simp [linQ, mul_add, Finset.sum_add_distrib]
    have hzero : linQ (Y i) 0 = 0 := by simp [linQ]
    have hsub : ∀ γ : Γ, linQ (Y i) ((ρ γ : Matrix _ _ ℚ) - 1) = γ • y i - y i := by
      intro γ
      have h1 := hadd ((ρ γ : Matrix _ _ ℚ) - 1) 1
      rw [sub_add_cancel] at h1
      have h2 : linQ (Y i) ((ρ γ : Matrix _ _ ℚ)) = γ • y i := by
        have := formY_equivariant Γ y γ 1 i
        rwa [mul_one, formY_one] at this
      rw [h2, formY_one] at h1
      rw [h1]; ring
    simp only [Finsupp.sum]
    induction (q j).support using Finset.induction_on with
    | empty => simp [hzero]
    | insert γ s hγ ih => rw [Finset.sum_insert hγ, Finset.sum_insert hγ, hadd, ih, hlin, hsub]
  refine ⟨q, ?_, fun j P hP => ?_⟩
  · have hM : (Matrix.of fun j a => (q j).sum fun γ c => (c : F) * (γ • y (J a) - y (J a))) =
        Matrix.of fun j a => linQ ((Y ∘ J) a) (mat (ξ j)) := by
      ext j a; exact (hval j (J a)).symm
    rw [hM]; exact hdet
  · -- Lemma vanish: the polynomial `v ↦ P(y(v))` vanishes on `H`
    set A := MvPolynomial (Sig _) F
    set Pv : A := aeval (fun i => lin (Y i) (X : Sig _ → A)) P
    have hPv : ∀ z : Sig (Fin (Module.finrank ℚ (orbSpan Γ y))) → F,
        eval z Pv = aeval (fun i => lin (Y i) z) P := by
      intro z
      rw [eval_eq_aeval_F, comp_aeval_apply]
      congr 2; funext i
      rw [lin_algHom]; congr 1; funext s; simp
    have hvan : ∀ h ∈ Hset ρ.range, eval (ratPt h) Pv = 0 := by
      rintro _ ⟨g, ⟨γ, rfl⟩, rfl⟩
      rw [hPv]
      have hfun : (fun i => lin (Y i) (ratPt (ofPair
          (ρ γ : Matrix (Fin (Module.finrank ℚ (orbSpan Γ y))) (Fin (Module.finrank ℚ (orbSpan Γ y))) ℚ)
          (det (ρ γ : Matrix (Fin (Module.finrank ℚ (orbSpan Γ y)))
            (Fin (Module.finrank ℚ (orbSpan Γ y))) ℚ))⁻¹) : Sig _ → F)) = fun i => γ • y i := by
        funext i
        rw [lin_ratPt, mat_ofPair]
        have := formY_equivariant Γ y γ 1 i
        rwa [mul_one, formY_one] at this
      rw [hfun]; exact hP γ
    -- the dual point `1 + ε ξ_j`
    set z : Sig _ → TrivSqZeroExt F F :=
      fun s => inl ((onePt : Sig _ → F) s) + inr ((ratPt (ξ j) : Sig _ → F) s)
    have hz : z ∈ Apts (Hset ρ.range) (TrivSqZeroExt F F) := by
      have h1 := algHom_mem ρ.range (dualMap (F := F)).toRatAlgHom (hξ j)
      convert h1 using 1
      funext s
      simp only [Function.comp_apply, RingHom.toRatAlgHom_apply, dualMap, RingHom.coe_mk,
        MonoidHom.coe_mk, OneHom.coe_mk, dualPt, fst_add, fst_inl, fst_inr, add_zero, snd_add,
        snd_inl, snd_inr, zero_add, z, ratPt]
      congr 2
      have := congrFun (comp_onePt (n := Fin (Module.finrank ℚ (orbSpan Γ y)))
        (algebraMap ℚ F)) s
      exact this.symm
    have h0 := vanish_of_vanish_H_alg (L := TrivSqZeroExt F F) Pv hvan z hz
    have hz' : (fun i => lin (Y i) z) =
        fun i => (inl (y i) + inr (linQ (Y i) (mat (ξ j))) : TrivSqZeroExt F F) := by
      funext i
      simp only [lin, z, mul_add, Finset.sum_add_distrib, algebraMap_eq_inl', ← inl_mul,
        inl_mul_inr, smul_eq_mul]
      congr 1
      · rw [← formY_one Γ y i]
        simp only [← inl_sum]
        congr 1
        simp [linQ, onePt, ofPair, Matrix.one_apply]
        rfl
      · simp only [← inr_sum]
        try congr 1
        try simp [linQ, ratPt, mat, mul_comm]
    have h1 : aeval z Pv = aeval (fun i => lin (Y i) z) P := by
      rw [comp_aeval_apply]
      congr 2; funext i
      rw [lin_algHom]; congr 1; funext s; simp
    rw [h1, hz', aeval_dualPt_gen] at h0
    have h2 := congrArg TrivSqZeroExt.snd h0
    simp only [snd_add, snd_inl, snd_inr, zero_add, snd_zero] at h2
    rw [← h2]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hval]

end SemialgMoments.ThmE
