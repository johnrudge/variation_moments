module

public import SemialgMoments.New.PathCertificate
public import SemialgMoments.New.AnalyticPath
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.RingTheory.PowerSeries.Basic

/-!
# The middle of the analytic path argument (survey, Proposition 7.6)

This file formalises the body of the survey's proof, for an abstract one-parameter family of
*moment tables*.  A moment table is a function `μ : (Fin 2 →₀ ℕ) → ℂ`, read as
`μ s = ∫ x^{s 0} y^{s 1}`; it determines the functional `momFun μ` on plane polynomials and, for a
polynomial `f`, the moment series `momSeries μ f = Σ_m momFun μ (f^m) t^m`.

The steps, in the survey's order:

* a relation with degree bounds `a, b` for a series `G` (`HasRel a b G`) is a linear dependence of
  the columns of Taylor coefficients of `t^i G^j`, `i ≤ a`, `j ≤ b`, and such a dependence exists
  iff all maximal minors vanish (`hasRel_iff_minors`);
* for `f = Σ_i v_i x^{e i}` each minor is a polynomial in `v` whose coefficients are polynomials
  in the moments (`minor`, `spec_minor`), homogeneous in `v` (`minor_isHomogeneous`);
* if at one table `μ₁` every nonconstant polynomial has a transcendental series, the minors at
  `μ₁` have no common zero `v ≠ 0`, and the Nullstellensatz certificate of
  `exists_path_certificate` is a polynomial `D` in the moments, nonzero at `μ₁`, such that at any
  table where `D ≠ 0` no `v ≠ 0` admits a relation with these bounds (`exists_certificate`);
* along a path of tables that is analytic on a preconnected `U` with limit `μ u₁`, `D` is
  analytic and not identically zero, so its zeros in `U` are countable; the union over the
  bounds is countable (`analytic_path_abstract`).
-/

@[expose] public section
noncomputable section

namespace SemialgMoments.Path

open MvPolynomial Filter Topology

/-! ### Linear algebra: dependence of columns versus vanishing of maximal minors -/

/-- If every maximal minor of a matrix with finitely many columns (and arbitrarily many rows)
vanishes, the columns are linearly dependent. -/
theorem dep_of_minors {κ ι K : Type*} [Fintype κ] [DecidableEq κ] [Field K] (col : κ → ι → K)
    (h : ∀ ρ : κ → ι, (Matrix.of fun r k => col k (ρ r)).det = 0) :
    ∃ c : κ → K, c ≠ 0 ∧ ∀ n, ∑ k, col k n * c k = 0 := by
  classical
  set row : ι → (κ → K) := fun n k => col k n with hrow
  by_cases htop : Submodule.span K (Set.range row) = ⊤
  · exfalso
    obtain ⟨b, hb, hspan, hli⟩ := exists_linearIndependent K (Set.range row)
    have hsp : ⊤ ≤ Submodule.span K (Set.range (Subtype.val : b → κ → K)) := by
      rw [Subtype.range_coe, hspan, htop]
    let B := Module.Basis.mk hli hsp
    let eq : κ ≃ b := (Pi.basisFun K κ).indexEquiv B
    have hch : ∀ k : κ, ∃ n, row n = (eq k).1 := fun k => hb (eq k).2
    choose ρ hρ using hch
    have hli2 : LinearIndependent K (fun r => row (ρ r)) := by
      have : (fun r => row (ρ r)) = (Subtype.val : b → κ → K) ∘ eq := by
        funext r; exact hρ r
      rw [this]
      exact hli.comp _ eq.injective
    have hu : IsUnit (Matrix.of fun r k => col k (ρ r)) :=
      Matrix.linearIndependent_rows_iff_isUnit.1 hli2
    exact ((Matrix.isUnit_iff_isUnit_det _).1 hu).ne_zero (h ρ)
  · obtain ⟨f, hf, hmap⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top (lt_top_iff_ne_top.2 htop)
      inferInstance
    refine ⟨fun k => f (Pi.single k 1), ?_, fun n => ?_⟩
    · intro hc
      apply hf
      ext k
      simpa using congrFun hc k
    · have h0 : f (row n) = 0 := by
        have : f (row n) ∈ (Submodule.span K (Set.range row)).map f :=
          ⟨row n, Submodule.subset_span ⟨n, rfl⟩, rfl⟩
        rw [hmap, Submodule.mem_bot] at this
        exact this
      rw [LinearMap.pi_apply_eq_sum_univ] at h0
      rw [← h0]
      refine Finset.sum_congr rfl fun k _ => ?_
      have e : (fun j => if k = j then (1 : K) else 0) = Pi.single k 1 := by
        funext j; simp [Pi.single_apply, eq_comm]
      rw [e, smul_eq_mul]

/-- A linear dependence of the columns kills every maximal minor. -/
theorem minors_of_dep {κ ι K : Type*} [Fintype κ] [DecidableEq κ] [Field K] (col : κ → ι → K)
    {c : κ → K} (hc : c ≠ 0) (h : ∀ n, ∑ k, col k n * c k = 0) (ρ : κ → ι) :
    (Matrix.of fun r k => col k (ρ r)).det = 0 :=
  Matrix.exists_mulVec_eq_zero_iff.1 ⟨c, hc, by
    funext r
    simpa [Matrix.mulVec, dotProduct] using h (ρ r)⟩

/-! ### Relations with degree bounds -/

/-- `G` satisfies a nontrivial relation `Σ_{i ≤ a, j ≤ b} c_{ij} t^i G^j = 0`. -/
def HasRel (a b : ℕ) (G : PowerSeries ℂ) : Prop :=
  ∃ c : Fin (a + 1) × Fin (b + 1) → ℂ, c ≠ 0 ∧
    ∑ k, c k • ((PowerSeries.X : PowerSeries ℂ) ^ (k.1 : ℕ) * G ^ (k.2 : ℕ)) = 0

/-- The column of Taylor coefficients of `t^i G^j`. -/
def relCol (a b : ℕ) (G : PowerSeries ℂ) (k : Fin (a + 1) × Fin (b + 1)) (n : ℕ) : ℂ :=
  PowerSeries.coeff n ((PowerSeries.X : PowerSeries ℂ) ^ (k.1 : ℕ) * G ^ (k.2 : ℕ))

/-- **A relation is a linear dependence of the columns of Taylor coefficients of `t^i G^j`; it
exists iff all maximal minors vanish.** -/
theorem hasRel_iff_minors (a b : ℕ) (G : PowerSeries ℂ) :
    HasRel a b G ↔ ∀ ρ : Fin (a + 1) × Fin (b + 1) → ℕ,
      (Matrix.of fun r k => relCol a b G k (ρ r)).det = 0 := by
  constructor
  · rintro ⟨c, hc, hrel⟩ ρ
    refine minors_of_dep (relCol a b G) hc (fun n => ?_) ρ
    have := congrArg (PowerSeries.coeff n) hrel
    simpa [map_sum, relCol, mul_comm] using this
  · intro h
    obtain ⟨c, hc, hdep⟩ := dep_of_minors (relCol a b G) h
    refine ⟨c, hc, ?_⟩
    ext n
    simpa [map_sum, relCol, mul_comm] using hdep n

theorem monomial_smul (i : ℕ) (a : ℂ) (H : PowerSeries ℂ) :
    (Polynomial.monomial i a : Polynomial ℂ) • H = a • ((PowerSeries.X : PowerSeries ℂ) ^ i * H) := by
  have h : PowerSeries.monomial i a = a • (PowerSeries.X : PowerSeries ℂ) ^ i := by
    rw [PowerSeries.X_pow_eq, ← map_smul, smul_eq_mul, mul_one]
  rw [Algebra.smul_def, PowerSeries.algebraMap_apply' (A := ℂ), Polynomial.coe_monomial,
    Algebra.algebraMap_self, PowerSeries.map_id, id_eq, h, smul_mul_assoc]

/-- A relation with degree bounds makes the series algebraic over `ℂ[t]`. -/
theorem HasRel.isAlgebraic {a b : ℕ} {G : PowerSeries ℂ} (h : HasRel a b G) :
    IsAlgebraic (Polynomial ℂ) G := by
  classical
  obtain ⟨c, hc, hrel⟩ := h
  refine ⟨∑ k, Polynomial.C (Polynomial.monomial (k.1 : ℕ) (c k)) * Polynomial.X ^ (k.2 : ℕ),
    ?_, ?_⟩
  · obtain ⟨k₀, hk₀⟩ : ∃ k₀, c k₀ ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact hc (funext hcon)
    intro hzero
    have h1 := congrArg (fun P : Polynomial (Polynomial ℂ) => (P.coeff (k₀.2 : ℕ)).coeff (k₀.1 : ℕ))
      hzero
    simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_zero]
      at h1
    rw [Finset.sum_eq_single k₀] at h1
    · simp at h1
      exact hk₀ h1
    · intro k _ hk
      by_cases h2 : (k₀.2 : ℕ) = (k.2 : ℕ)
      · rw [ite_eq_left h2, Polynomial.coeff_monomial, ite_eq_right]
        intro h1'
        exact hk (Prod.ext (Fin.ext h1') (Fin.ext h2.symm))
      · rw [ite_eq_right h2, Polynomial.coeff_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [← hrel, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, ← Algebra.smul_def,
      monomial_smul]

/-- Conversely an algebraic series satisfies a relation with some degree bounds. -/
theorem exists_hasRel_of_isAlgebraic {G : PowerSeries ℂ} (h : IsAlgebraic (Polynomial ℂ) G) :
    ∃ a b, HasRel a b G := by
  classical
  obtain ⟨P, hP, hPG⟩ := h
  set a := P.support.sup fun j => (P.coeff j).natDegree with ha
  refine ⟨a, P.natDegree, fun k => (P.coeff (k.2 : ℕ)).coeff (k.1 : ℕ), ?_, ?_⟩
  · obtain ⟨j, hj⟩ : ∃ j, P.coeff j ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact hP (Polynomial.ext fun j => by rw [hcon j, Polynomial.coeff_zero])
    obtain ⟨i, hi⟩ : ∃ i, (P.coeff j).coeff i ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact hj (Polynomial.ext fun i => by rw [hcon i, Polynomial.coeff_zero])
    have hjle : j ≤ P.natDegree := Polynomial.le_natDegree_of_ne_zero hj
    have hile : i ≤ a := (Polynomial.le_natDegree_of_ne_zero hi).trans
      (Finset.le_sup (f := fun j => (P.coeff j).natDegree) (Polynomial.mem_support_iff.2 hj))
    intro hzero
    exact hi (congrFun hzero (⟨i, by omega⟩, ⟨j, by omega⟩))
  · rw [← hPG, Polynomial.aeval_eq_sum_range, Fintype.sum_prod_type, Finset.sum_comm,
      ← Fin.sum_univ_eq_sum_range (fun j => P.coeff j • G ^ j) (P.natDegree + 1)]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hdeg : (P.coeff (j : ℕ)).natDegree < a + 1 := by
      by_cases hj : P.coeff (j : ℕ) = 0
      · rw [hj]; simp
      · exact Nat.lt_succ_of_le
          (Finset.le_sup (f := fun j => (P.coeff j).natDegree) (Polynomial.mem_support_iff.2 hj))
    conv_rhs => rw [Polynomial.as_sum_range' (P.coeff (j : ℕ)) (a + 1) hdeg]
    rw [Finset.sum_smul, ← Fin.sum_univ_eq_sum_range
      (fun i => Polynomial.monomial i ((P.coeff (j : ℕ)).coeff i) • G ^ (j : ℕ)) (a + 1)]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact (monomial_smul _ _ _).symm

/-! ### Moment tables and the generic polynomial -/

/-- The ring of polynomials in the mixed moments: one indeterminate for each monomial
`x^{s 0} y^{s 1}`. -/
abbrev MomRing : Type := MvPolynomial (Fin 2 →₀ ℕ) ℂ

/-- The functional on plane polynomials determined by a moment table. -/
def momFun (μ : (Fin 2 →₀ ℕ) → ℂ) (h : MvPolynomial (Fin 2) ℂ) : ℂ :=
  ∑ s ∈ h.support, AddMonoidAlgebra.coeff h s * μ s

/-- The moment series `Σ_m μ(f^m) t^m` of a plane polynomial `f` for the table `μ`. -/
def momSeries (μ : (Fin 2 →₀ ℕ) → ℂ) (f : MvPolynomial (Fin 2) ℂ) : PowerSeries ℂ :=
  PowerSeries.mk fun m => momFun μ (f ^ m)

variable {l : ℕ}

/-- The plane polynomial `Σ_i v_i x^{e i}` with exponents `e` and coefficient vector `v`. -/
def polyOf (e : Fin l → (Fin 2 →₀ ℕ)) (v : Fin l → ℂ) : MvPolynomial (Fin 2) ℂ :=
  ∑ i, monomial (e i) (v i)

/-- The generic polynomial `Σ_i V_i x^{e i}` whose coefficients are indeterminates. -/
def genPoly (e : Fin l → (Fin 2 →₀ ℕ)) : MvPolynomial (Fin 2) (MvPolynomial (Fin l) MomRing) :=
  ∑ i, monomial (e i) (X i)

/-- The `m`-th moment of the generic polynomial: a polynomial in the coefficient vector whose
coefficients are polynomials in the moments. -/
def genMom (e : Fin l → (Fin 2 →₀ ℕ)) (m : ℕ) : MvPolynomial (Fin l) MomRing :=
  ∑ s ∈ (genPoly e ^ m).support, C (X s) * AddMonoidAlgebra.coeff (genPoly e ^ m) s

/-- The generic moment series. -/
def genSeries (e : Fin l → (Fin 2 →₀ ℕ)) : PowerSeries (MvPolynomial (Fin l) MomRing) :=
  PowerSeries.mk (genMom e)

/-- Specialisation at a moment table `μ` and a coefficient vector `v`. -/
def spec (μ : (Fin 2 →₀ ℕ) → ℂ) (v : Fin l → ℂ) : MvPolynomial (Fin l) MomRing →+* ℂ :=
  (eval v).comp (map ((aeval μ : MomRing →ₐ[ℂ] ℂ) : MomRing →+* ℂ))

theorem spec_apply (μ : (Fin 2 →₀ ℕ) → ℂ) (v : Fin l → ℂ) (p : MvPolynomial (Fin l) MomRing) :
    spec μ v p = eval v (map ((aeval μ : MomRing →ₐ[ℂ] ℂ) : MomRing →+* ℂ) p) := rfl

theorem spec_genMom (e : Fin l → (Fin 2 →₀ ℕ)) (μ : (Fin 2 →₀ ℕ) → ℂ) (v : Fin l → ℂ) (m : ℕ) :
    spec μ v (genMom e m) = momFun μ (polyOf e v ^ m) := by
  have hmap : map (spec μ v) (genPoly e) = polyOf e v := by
    simp [genPoly, polyOf, map_sum, map_monomial, spec]
  have hmapm : map (spec μ v) (genPoly e ^ m) = polyOf e v ^ m := by rw [map_pow, hmap]
  rw [genMom, map_sum, momFun, ← hmapm]
  symm
  rw [Finset.sum_subset (support_map_subset (spec μ v) (genPoly e ^ m)) (fun s _ hs => by
    rw [notMem_support_iff.1 hs, zero_mul])]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [map_mul, coeff_map, mul_comm]
  congr 1
  simp [spec]

theorem map_spec_genSeries (e : Fin l → (Fin 2 →₀ ℕ)) (μ : (Fin 2 →₀ ℕ) → ℂ) (v : Fin l → ℂ) :
    PowerSeries.map (spec μ v) (genSeries e) = momSeries μ (polyOf e v) := by
  ext m
  rw [PowerSeries.coeff_map, genSeries, momSeries, PowerSeries.coeff_mk, PowerSeries.coeff_mk,
    spec_genMom]

/-! ### Homogeneity in the coefficient vector -/

theorem coeff_genPoly_pow_isHomogeneous (e : Fin l → (Fin 2 →₀ ℕ)) (m : ℕ) (s : Fin 2 →₀ ℕ) :
    (AddMonoidAlgebra.coeff (genPoly e ^ m) s).IsHomogeneous m := by
  classical
  induction m generalizing s with
  | zero =>
    rw [pow_zero, coeff_one]
    split_ifs
    · exact isHomogeneous_one _ _
    · exact isHomogeneous_zero _ _ _
  | succ m ih =>
    rw [pow_succ, coeff_mul]
    refine IsHomogeneous.sum _ _ _ fun x _ => ?_
    refine (ih x.1).mul ?_
    rw [genPoly, coeff_sum]
    refine IsHomogeneous.sum _ _ _ fun i _ => ?_
    rw [coeff_monomial]
    split_ifs
    · exact isHomogeneous_X _ _
    · exact isHomogeneous_zero _ _ _

theorem genMom_isHomogeneous (e : Fin l → (Fin 2 →₀ ℕ)) (m : ℕ) :
    (genMom e m).IsHomogeneous m := by
  rw [genMom]
  refine IsHomogeneous.sum _ _ _ fun s _ => ?_
  have := (isHomogeneous_C (Fin l) (X s : MomRing)).mul (coeff_genPoly_pow_isHomogeneous e m s)
  rwa [zero_add] at this

theorem coeff_pow_isHomogeneous {σ S : Type*} [CommSemiring S]
    (g : PowerSeries (MvPolynomial σ S)) (hg : ∀ n, (PowerSeries.coeff n g).IsHomogeneous n)
    (j n : ℕ) : (PowerSeries.coeff n (g ^ j)).IsHomogeneous n := by
  classical
  induction j generalizing n with
  | zero =>
    rw [pow_zero, PowerSeries.coeff_one]
    split_ifs with h
    · rw [h]; exact isHomogeneous_one _ _
    · exact isHomogeneous_zero _ _ _
  | succ j ih =>
    rw [pow_succ, PowerSeries.coeff_mul]
    refine IsHomogeneous.sum _ _ _ fun x hx => ?_
    have := (ih x.1).mul (hg x.2)
    rwa [Finset.HasAntidiagonal.mem_antidiagonal.1 hx] at this

/-! ### The minors -/

/-- The maximal minor, with rows `ρ`, of the matrix of Taylor coefficients of `t^i 𝒢^j`
(`i ≤ a`, `j ≤ b`) for the generic moment series `𝒢`. -/
def minor (e : Fin l → (Fin 2 →₀ ℕ)) (a b : ℕ) (ρ : Fin (a + 1) × Fin (b + 1) → ℕ) :
    MvPolynomial (Fin l) MomRing :=
  (Matrix.of fun (r k : Fin (a + 1) × Fin (b + 1)) =>
    PowerSeries.coeff (ρ r) ((PowerSeries.X : PowerSeries (MvPolynomial (Fin l) MomRing)) ^ (k.1 : ℕ)
      * genSeries e ^ (k.2 : ℕ))).det

/-- Specialising a generic minor gives the minor of the specialised series. -/
theorem spec_minor (e : Fin l → (Fin 2 →₀ ℕ)) (a b : ℕ) (ρ : Fin (a + 1) × Fin (b + 1) → ℕ)
    (μ : (Fin 2 →₀ ℕ) → ℂ) (v : Fin l → ℂ) :
    spec μ v (minor e a b ρ)
      = (Matrix.of fun r k => relCol a b (momSeries μ (polyOf e v)) k (ρ r)).det := by
  rw [minor, RingHom.map_det]
  congr 1
  ext r k
  rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Matrix.of_apply, relCol,
    ← PowerSeries.coeff_map, map_mul, map_pow, map_pow, PowerSeries.map_X, map_spec_genSeries]

/-- **Each minor is homogeneous in the coefficient vector**, "since row `m` of column `(i,j)`
has degree `m - i` when nonzero". -/
theorem minor_isHomogeneous (e : Fin l → (Fin 2 →₀ ℕ)) (a b : ℕ)
    (ρ : Fin (a + 1) × Fin (b + 1) → ℕ) :
    (minor e a b ρ).IsHomogeneous ((∑ r, ρ r) - ∑ k : Fin (a + 1) × Fin (b + 1), (k.1 : ℕ)) := by
  classical
  rw [minor, Matrix.det_apply']
  refine IsHomogeneous.sum _ _ _ fun σ _ => ?_
  have hsign : ((((Equiv.Perm.sign σ : ℤˣ) : ℤ) : MvPolynomial (Fin l) MomRing)).IsHomogeneous 0 := by
    rw [← map_intCast (C : MomRing →+* MvPolynomial (Fin l) MomRing)]
    exact isHomogeneous_C _ _
  have hentry : ∀ (n i j : ℕ), i ≤ n →
      (PowerSeries.coeff n ((PowerSeries.X : PowerSeries (MvPolynomial (Fin l) MomRing)) ^ i
        * genSeries e ^ j)).IsHomogeneous (n - i) := by
    intro n i j hin
    rw [PowerSeries.coeff_X_pow_mul', ite_eq_left hin]
    refine coeff_pow_isHomogeneous _ (fun n => ?_) j _
    rw [genSeries, PowerSeries.coeff_mk]
    exact genMom_isHomogeneous e n
  have hterm : (∏ k : Fin (a + 1) × Fin (b + 1),
      (Matrix.of fun (r k : Fin (a + 1) × Fin (b + 1)) =>
        PowerSeries.coeff (ρ r)
          ((PowerSeries.X : PowerSeries (MvPolynomial (Fin l) MomRing)) ^ (k.1 : ℕ)
            * genSeries e ^ (k.2 : ℕ))) (σ k) k).IsHomogeneous
      ((∑ r, ρ r) - ∑ k : Fin (a + 1) × Fin (b + 1), (k.1 : ℕ)) := by
    by_cases hle : ∀ k : Fin (a + 1) × Fin (b + 1), (k.1 : ℕ) ≤ ρ (σ k)
    · have h1 := IsHomogeneous.prod Finset.univ
        (fun k : Fin (a + 1) × Fin (b + 1) =>
          (Matrix.of fun (r k : Fin (a + 1) × Fin (b + 1)) =>
            PowerSeries.coeff (ρ r)
              ((PowerSeries.X : PowerSeries (MvPolynomial (Fin l) MomRing)) ^ (k.1 : ℕ)
                * genSeries e ^ (k.2 : ℕ))) (σ k) k)
        (fun k => ρ (σ k) - (k.1 : ℕ))
        (fun k _ => by rw [Matrix.of_apply]; exact hentry _ _ _ (hle k))
      rwa [Finset.sum_tsub_distrib _ (fun k _ => hle k), Equiv.sum_comp σ ρ] at h1
    · push Not at hle
      obtain ⟨k, hk⟩ := hle
      rw [Finset.prod_eq_zero (Finset.mem_univ k)]
      · exact isHomogeneous_zero _ _ _
      · rw [Matrix.of_apply, PowerSeries.coeff_X_pow_mul', ite_eq_right (not_le.2 hk)]
  have := hsign.mul hterm
  rwa [zero_add] at this

/-! ### The certificate for fixed exponents and degree bounds -/

theorem totalDegree_polyOf_pos {e : Fin l → (Fin 2 →₀ ℕ)} (he : Function.Injective e)
    (he0 : ∀ i, e i ≠ 0) {v : Fin l → ℂ} (hv : v ≠ 0) : 0 < (polyOf e v).totalDegree := by
  classical
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra h
    push Not at h
    exact hv (funext h)
  have hcoef : AddMonoidAlgebra.coeff (polyOf e v) (e i) = v i := by
    rw [polyOf, coeff_sum, Finset.sum_eq_single i]
    · rw [coeff_monomial, ite_eq_left rfl]
    · intro j _ hj
      rw [coeff_monomial, ite_eq_right (fun h => hj (he h))]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hmem : e i ∈ (polyOf e v).support := mem_support_iff.2 (by rw [hcoef]; exact hi)
  have hle := le_totalDegree hmem
  have hne : ((e i).sum fun _ n => n) ≠ 0 := by
    intro h0
    apply he0 i
    ext j
    by_contra hj
    rw [Finsupp.sum] at h0
    exact hj ((Finset.sum_eq_zero_iff.1 h0) j (Finsupp.mem_support_iff.2 hj))
  omega

/-- **The certificate for fixed bounds.**  Fix the exponents `e` of the polynomial and the bounds
`a, b` of a relation.  If at the table `μ₁` every nonconstant polynomial has a transcendental
series, there is a polynomial `D` in the moments, nonzero at `μ₁`, such that at every table `μ`
with `D(μ) ≠ 0` no polynomial `Σ_i v_i x^{e i}` with `v ≠ 0` has a relation with bounds `a, b`. -/
theorem exists_certificate {e : Fin l → (Fin 2 →₀ ℕ)} (he : Function.Injective e)
    (he0 : ∀ i, e i ≠ 0) (a b : ℕ) (μ₁ : (Fin 2 →₀ ℕ) → ℂ)
    (h₁ : ∀ f : MvPolynomial (Fin 2) ℂ, 0 < f.totalDegree →
      ¬ IsAlgebraic (Polynomial ℂ) (momSeries μ₁ f)) :
    ∃ D : MomRing, eval μ₁ D ≠ 0 ∧ ∀ μ : (Fin 2 →₀ ℕ) → ℂ, eval μ D ≠ 0 →
      ∀ v : Fin l → ℂ, v ≠ 0 → ¬ HasRel a b (momSeries μ (polyOf e v)) := by
  have hno : ∀ v : Fin l → ℂ, (∀ ρ, eval v
      (map ((aeval μ₁ : MomRing →ₐ[ℂ] ℂ) : MomRing →+* ℂ) (minor e a b ρ)) = 0) → v = 0 := by
    intro v hv
    by_contra hv0
    have hrel : HasRel a b (momSeries μ₁ (polyOf e v)) :=
      (hasRel_iff_minors a b _).2 fun ρ => by
        rw [← spec_minor, spec_apply]; exact hv ρ
    exact h₁ _ (totalDegree_polyOf_pos he he0 hv0) hrel.isAlgebraic
  obtain ⟨D, hD1, hD⟩ := exists_path_certificate (minor e a b) _ (minor_isHomogeneous e a b)
    (aeval μ₁ : MomRing →ₐ[ℂ] ℂ) hno
  refine ⟨D, hD1, fun μ hμ v hv hrel =>
    hv (hD (aeval μ : MomRing →ₐ[ℂ] ℂ) hμ v fun ρ => ?_)⟩
  rw [← spec_apply, spec_minor]
  exact (hasRel_iff_minors a b _).1 hrel ρ

/-! ### Analytic dependence on the parameter -/

/-- A polynomial in the moments is analytic along an analytic path of moment tables. -/
theorem analyticOnNhd_eval {U : Set ℝ} (μ : ℝ → (Fin 2 →₀ ℕ) → ℂ)
    (han : ∀ s, AnalyticOnNhd ℝ (fun u => μ u s) U) (D : MomRing) :
    AnalyticOnNhd ℝ (fun u => eval (μ u) D) U := by
  induction D using MvPolynomial.induction_on with
  | C a => simp only [eval_C]; exact analyticOnNhd_const
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p s hp => simp only [map_mul, eval_X]; exact hp.mul (han s)

/-- A polynomial in the moments has the expected limit along a convergent path of tables. -/
theorem tendsto_eval {F : Filter ℝ} (μ : ℝ → (Fin 2 →₀ ℕ) → ℂ) (μ₁ : (Fin 2 →₀ ℕ) → ℂ)
    (hlim : ∀ s, Tendsto (fun u => μ u s) F (𝓝 (μ₁ s))) (D : MomRing) :
    Tendsto (fun u => eval (μ u) D) F (𝓝 (eval μ₁ D)) := by
  induction D using MvPolynomial.induction_on with
  | C a => simp only [eval_C]; exact tendsto_const_nhds
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p s hp => simp only [map_mul, eval_X]; exact hp.mul (hlim s)

/-- Zeros of a vector-valued real-analytic function, not identically zero on a preconnected set,
are countable.  (`countable_zeros_of_analytic` with values in a normed space.) -/
theorem countable_zeros_of_analytic' {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set ℝ} (hconn : IsPreconnected U)
    {D : ℝ → E} (hD : AnalyticOnNhd ℝ D U) {u₀ : ℝ} (hu₀ : u₀ ∈ U) (hne : D u₀ ≠ 0) :
    {u ∈ U | D u = 0}.Countable := by
  set Z := {u ∈ U | D u = 0} with hZdef
  have key : ∀ x ∈ Z, 𝓝[Z ∩ Set.Ioi x] x = ⊥ := by
    intro x hx
    rcases (hD x hx.1).eventually_eq_zero_or_eventually_ne_zero with h | h
    · exact absurd (hD.eqOn_zero_of_preconnected_of_eventuallyEq_zero hconn hx.1 h hu₀) hne
    · have hsub : Z ∩ Set.Ioi x ⊆ {x}ᶜ := fun z hz => ne_of_gt hz.2
      have h1 : {z | D z ≠ 0} ∈ 𝓝[Z ∩ Set.Ioi x] x := nhdsWithin_mono x hsub h
      have h2 : Z ∩ Set.Ioi x ∈ 𝓝[Z ∩ Set.Ioi x] x := self_mem_nhdsWithin
      rw [← Filter.empty_mem_iff_bot]
      refine Filter.mem_of_superset (Filter.inter_mem h1 h2) ?_
      rintro z ⟨hz1, hzZ, -⟩
      exact absurd hzZ.2 hz1
  have hcnt : {x ∈ Z | 𝓝[Z ∩ Set.Ioi x] x = ⊥}.Countable :=
    countable_setOfPred_isolated_right_within
  refine hcnt.mono ?_
  intro x hx
  exact Set.mem_sep hx (key x hx)

/-! ### The analytic path argument -/

/-- **The analytic path argument, for an abstract path of moment tables.**

Let `u ↦ μ u` be a path of moment tables, each moment analytic on a preconnected set `U` of
parameters and converging, as `u → u₁` within `U`, to the corresponding moment of the table
`μ u₁`.  Suppose that at `u₁` every nonconstant polynomial has a transcendental moment series.
Then outside a countable set of `u ∈ U`, every nonzero polynomial without constant term has a
transcendental moment series for the table `μ u`.

(The restriction to polynomials without constant term is the survey's "remove the constant term
of `f` first"; it is lifted in `SemialgMoments.New.PathFamily` for honest domains, where the
shift is a translation of the transform `H`.) -/
theorem analytic_path_abstract {U : Set ℝ} (hconn : IsPreconnected U) {u₁ : ℝ}
    (hu₁ : (𝓝[U] u₁).NeBot) (μ : ℝ → (Fin 2 →₀ ℕ) → ℂ)
    (han : ∀ s, AnalyticOnNhd ℝ (fun u => μ u s) U)
    (hlim : ∀ s, Tendsto (fun u => μ u s) (𝓝[U] u₁) (𝓝 (μ u₁ s)))
    (h₁ : ∀ f : MvPolynomial (Fin 2) ℂ, 0 < f.totalDegree →
      ¬ IsAlgebraic (Polynomial ℂ) (momSeries (μ u₁) f)) :
    ∃ E : Set ℝ, E.Countable ∧ ∀ u ∈ U, u ∉ E → ∀ f : MvPolynomial (Fin 2) ℂ, f ≠ 0 →
      AddMonoidAlgebra.coeff f 0 = 0 → ¬ IsAlgebraic (Polynomial ℂ) (momSeries (μ u) f) := by
  classical
  let K := Σ l : ℕ, {e : Fin l → (Fin 2 →₀ ℕ) // Function.Injective e ∧ ∀ i, e i ≠ 0} × ℕ × ℕ
  have key : ∀ k : K, ∃ Ek : Set ℝ, Ek.Countable ∧ ∀ u ∈ U, u ∉ Ek → ∀ v : Fin k.1 → ℂ, v ≠ 0 →
      ¬ HasRel k.2.2.1 k.2.2.2 (momSeries (μ u) (polyOf k.2.1.1 v)) := by
    rintro ⟨l, ⟨e, he, he0⟩, a, b⟩
    obtain ⟨D, hD1, hD⟩ := exists_certificate he he0 a b (μ u₁) h₁
    have hDan := analyticOnNhd_eval μ han D
    have hDlim := tendsto_eval μ (μ u₁) hlim D
    obtain ⟨u₀, hu₀U, hu₀⟩ : ∃ u₀ ∈ U, eval (μ u₀) D ≠ 0 := by
      have h1 : ∀ᶠ u in 𝓝[U] u₁, eval (μ u) D ≠ 0 := hDlim.eventually_ne hD1
      have h2 : ∀ᶠ u in 𝓝[U] u₁, u ∈ U := self_mem_nhdsWithin
      obtain ⟨u₀, h⟩ := (h2.and h1).exists
      exact ⟨u₀, h.1, h.2⟩
    exact ⟨{u ∈ U | eval (μ u) D = 0}, countable_zeros_of_analytic' hconn hDan hu₀U hu₀,
      fun u hu hnot v hv => hD (μ u) (fun h0 => hnot ⟨hu, h0⟩) v hv⟩
  choose Ek hEk using key
  refine ⟨⋃ k, Ek k, Set.countable_iUnion fun k => (hEk k).1, fun u hu hnot f hf hf0 halg => ?_⟩
  obtain ⟨a, b, hrel⟩ := exists_hasRel_of_isAlgebraic halg
  set e : Fin f.support.card → (Fin 2 →₀ ℕ) := fun j => (f.support.equivFin.symm j).1 with he_def
  set v : Fin f.support.card → ℂ := fun j => AddMonoidAlgebra.coeff f (e j) with hv_def
  have he : Function.Injective e := fun i j h =>
    f.support.equivFin.symm.injective (Subtype.ext h)
  have he0 : ∀ i, e i ≠ 0 := fun i h => by
    have := (f.support.equivFin.symm i).2
    rw [mem_support_iff] at this
    apply this
    change AddMonoidAlgebra.coeff f (e i) = 0
    rw [h]; exact hf0
  have hpoly : polyOf e v = f := by
    rw [polyOf]
    conv_rhs => rw [← support_sum_monomial_coeff f]
    rw [← Finset.sum_coe_sort f.support (fun s => monomial s (AddMonoidAlgebra.coeff f s))]
    exact Equiv.sum_comp f.support.equivFin.symm
      (fun s : f.support => monomial s.1 (AddMonoidAlgebra.coeff f s.1))
  have hv : v ≠ 0 := by
    intro hv0
    apply hf
    rw [← hpoly, polyOf]
    simp [hv0]
  have := (hEk ⟨_, ⟨e, he, he0⟩, a, b⟩).2 u hu (fun h => hnot (Set.mem_iUnion.2 ⟨_, h⟩)) v hv
  rw [hpoly] at this
  exact this hrel

end SemialgMoments.Path

end
end
