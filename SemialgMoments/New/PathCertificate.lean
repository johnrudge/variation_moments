module

public import SemialgMoments.New.ProjDim
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.LinearAlgebra.Matrix.Nondegenerate
public import Mathlib.Algebra.Order.Antidiag.Finsupp

/-!
# The Nullstellensatz certificate of the analytic path argument (survey, Proposition 7.6)

The survey's proof of Proposition 7.6 contains the following purely algebraic step.

> On the limiting square there is no common projective zero.  The homogeneous Nullstellensatz
> supplies a finite certificate.  For some degree, monomial multiples of finitely many minors
> span all forms of that degree.  A determinant certifying this is nonzero at the limit.

`exists_path_certificate` is that step, with no analysis in it.  The "minors" are an arbitrary
family `P i` of homogeneous polynomials in `l` variables with coefficients in a `ℂ`-algebra `R`
(in the application `R` is the polynomial ring whose indeterminates are the mixed moments, and
a parameter value is a point `φ : R →ₐ[ℂ] ℂ`).  If at one point `φ₁` the specialised family has
no common zero other than the origin, there is a single element `D : R` with `φ₁ D ≠ 0` such
that at every point `φ` with `φ D ≠ 0` the specialised family still has no common zero other
than the origin.
-/

@[expose] public section
noncomputable section

namespace SemialgMoments

open MvPolynomial

/-- The degree-`k` part of `c * p`, for `p` homogeneous of degree `d`. -/
theorem homogeneousComponent_mul_of_isHomogeneous {σ R : Type*} [CommSemiring R]
    (c : MvPolynomial σ R) {p : MvPolynomial σ R} {d : ℕ} (hp : p.IsHomogeneous d) (k : ℕ) :
    homogeneousComponent k (c * p)
      = if d ≤ k then homogeneousComponent (k - d) c * p else 0 := by
  classical
  let _ := MvPolynomial.gradedAlgebra (σ := σ) (R := R)
  have h := DirectSum.coe_decompose_mul_of_right_mem (homogeneousSubmodule σ R) (a := c) k
    ((mem_homogeneousSubmodule _ _).2 hp)
  have e : ∀ (q : MvPolynomial σ R) (n : ℕ),
      (DirectSum.decompose (homogeneousSubmodule σ R) q n : MvPolynomial σ R)
        = homogeneousComponent n q := fun q n => decomposition.decompose'_apply q n
  rw [e, e] at h
  exact h

variable {l : ℕ}

/-- A monomial of degree `k` lies in the `k`-th power of the maximal ideal at the origin. -/
theorem monomial_mem_ker_pow (s : Fin l →₀ ℕ) :
    (monomial s (1 : ℂ)) ∈ (RingHom.ker (eval (0 : Fin l → ℂ))) ^ s.degree := by
  induction s using Finsupp.induction with
  | zero => simp
  | single_add a b f _ _ ih =>
    rw [monomial_single_add, map_add, Finsupp.degree_single, pow_add]
    refine Ideal.mul_mem_mul (Ideal.pow_mem_pow ?_ b) ih
    simp [RingHom.mem_ker]

/-- **The certificate.**  See the module docstring. -/
theorem exists_path_certificate {R : Type*} [CommRing R] [Algebra ℂ R] {κ : Type*}
    (P : κ → MvPolynomial (Fin l) R) (deg : κ → ℕ) (hP : ∀ i, (P i).IsHomogeneous (deg i))
    (φ₁ : R →ₐ[ℂ] ℂ)
    (hno : ∀ v : Fin l → ℂ, (∀ i, eval v (map (φ₁ : R →+* ℂ) (P i)) = 0) → v = 0) :
    ∃ D : R, φ₁ D ≠ 0 ∧ ∀ φ : R →ₐ[ℂ] ℂ, φ D ≠ 0 →
      ∀ v : Fin l → ℂ, (∀ i, eval v (map (φ : R →+* ℂ) (P i)) = 0) → v = 0 := by
  classical
  by_cases h0 : ∃ i, eval (0 : Fin l → ℂ) (map (φ₁ : R →+* ℂ) (P i)) ≠ 0
  · -- a minor that is a nonzero constant at the limit
    obtain ⟨i, hi⟩ := h0
    refine ⟨(P i).coeff 0, ?_, fun φ hφ v hv => ?_⟩
    · have : eval (0 : Fin l → ℂ) (map (φ₁ : R →+* ℂ) (P i)) = φ₁ ((P i).coeff 0) := by
        simp [constantCoeff_eq, coeff_map]
      rwa [this] at hi
    · exfalso
      have hc : (P i).coeff 0 ≠ 0 := fun h => hφ (by rw [h, map_zero])
      have hd : deg i = 0 := by
        have := hP i hc
        simpa using this.symm
      have htd : (P i).totalDegree = 0 := by
        have := (hP i).totalDegree_le
        omega
      have hC := totalDegree_eq_zero_iff_eq_C.1 htd
      have := hv i
      rw [hC, map_C, eval_C] at this
      exact hφ this
  · push Not at h0
    -- finitely many generators
    set g : κ → MvPolynomial (Fin l) ℂ := fun i => map (φ₁ : R →+* ℂ) (P i) with hg
    have hgh : ∀ i, (g i).IsHomogeneous (deg i) := fun i => (hP i).map _
    obtain ⟨s', hs', hspan⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (Set.range g)).1
      (IsNoetherian.noetherian (Ideal.span (Set.range g)))
    have hidx : ∀ j : Fin s'.card, ∃ i, g i = (s'.equivFin.symm j).1 := fun j =>
      hs' (s'.equivFin.symm j).2
    choose idx hidxs using hidx
    set F : Fin s'.card → MvPolynomial (Fin l) ℂ := fun j => g (idx j) with hF
    have hrange : Set.range F = (s' : Set (MvPolynomial (Fin l) ℂ)) := by
      ext x
      constructor
      · rintro ⟨j, rfl⟩
        rw [hF]; simp only; rw [hidxs j]; exact (s'.equivFin.symm j).2
      · intro hx
        refine ⟨s'.equivFin ⟨x, hx⟩, ?_⟩
        rw [hF]; simp only; rw [hidxs]; simp
    have hspanF : Ideal.span (Set.range F) = Ideal.span (Set.range g) := by
      rw [hrange]; exact hspan.symm
    have hF0 : ∀ j, eval (0 : Fin l → ℂ) (F j) = 0 := fun j => h0 (idx j)
    have hnoF : ∀ v : Fin l → ℂ, (∀ j, eval v (F j) = 0) → v = 0 := by
      intro v hv
      refine hno v fun i => ?_
      have hmem : g i ∈ Ideal.span (Set.range F) := by
        rw [hspanF]; exact Ideal.subset_span ⟨i, rfl⟩
      obtain ⟨c, hc⟩ := (Ideal.mem_span_range_iff_exists_fun).1 hmem
      change eval v (g i) = 0
      rw [← hc, map_sum]
      exact Finset.sum_eq_zero fun j _ => by rw [map_mul, hv j, mul_zero]
    obtain ⟨k, hk⟩ := exists_pow_ker_le_span l F hF0 hnoF
    -- the monomials of degree `k`
    set T : Finset (Fin l →₀ ℕ) := Finset.univ.finsuppAntidiag k with hT
    have hTmem : ∀ s : Fin l →₀ ℕ, s ∈ T ↔ s.degree = k := by
      intro s
      rw [hT, Finset.mem_finsuppAntidiag, Finsupp.degree_eq_sum]
      simp
    have hmon : ∀ s : T, ∃ c : Fin s'.card → MvPolynomial (Fin l) ℂ,
        ∑ j, c j * F j = monomial s.1 1 := by
      intro s
      refine (Ideal.mem_span_range_iff_exists_fun).1 (hk ?_)
      have := monomial_mem_ker_pow s.1
      rwa [(hTmem s.1).1 s.2] at this
    choose c hc using hmon
    set c' : T → Fin s'.card → MvPolynomial (Fin l) ℂ := fun s j =>
      if deg (idx j) ≤ k then homogeneousComponent (k - deg (idx j)) (c s j) else 0 with hc'
    have hc'F : ∀ s : T, ∑ j, c' s j * F j = monomial s.1 1 := by
      intro s
      have h1 := congrArg (homogeneousComponent k) (hc s)
      rw [map_sum, homogeneousComponent_eq_self
        (isHomogeneous_monomial _ ((hTmem s.1).1 s.2))] at h1
      rw [← h1]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [homogeneousComponent_mul_of_isHomogeneous _ (hgh (idx j)), hc']
      simp only
      split_ifs <;> simp [hF]
    set Q : T → MvPolynomial (Fin l) R := fun s =>
      ∑ j, map (algebraMap ℂ R) (c' s j) * P (idx j) with hQ
    have hQh : ∀ s, (Q s).IsHomogeneous k := by
      intro s
      refine IsHomogeneous.sum _ _ _ fun j _ => ?_
      by_cases hd : deg (idx j) ≤ k
      · have h1 : (c' s j).IsHomogeneous (k - deg (idx j)) := by
          rw [hc']; simp only; rw [ite_eq_left hd]; exact homogeneousComponent_isHomogeneous _ _
        have := (h1.map (algebraMap ℂ R)).mul (hP (idx j))
        rwa [Nat.sub_add_cancel hd] at this
      · have h1 : c' s j = 0 := by rw [hc']; simp only; rw [ite_eq_right hd]
        rw [h1, map_zero, zero_mul]
        exact isHomogeneous_zero _ _ _
    have hQmap : ∀ (φ : R →ₐ[ℂ] ℂ) (s : T), map (φ : R →+* ℂ) (Q s)
        = ∑ j, c' s j * map (φ : R →+* ℂ) (P (idx j)) := by
      intro φ s
      rw [hQ]; simp only
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul, map_map, AlgHom.comp_algebraMap, Algebra.algebraMap_self, MvPolynomial.map_id]
    set M : Matrix T T R := fun s s' => (Q s').coeff s.1 with hM
    refine ⟨M.det, ?_, fun φ hφ v hv => ?_⟩
    · have h1 : (φ₁ : R →+* ℂ).mapMatrix M = 1 := by
        ext s s'
        rw [RingHom.mapMatrix_apply, Matrix.map_apply, hM]
        simp only
        rw [← coeff_map, hQmap φ₁ s', hc'F s', coeff_monomial, Matrix.one_apply]
        rcases eq_or_ne s s' with rfl | h
        · simp
        · simp [h, h.symm]
      have h2 : φ₁ M.det = ((φ₁ : R →+* ℂ).mapMatrix M).det := RingHom.map_det _ _
      rw [h2, h1, Matrix.det_one]
      exact one_ne_zero
    · have hdet : ((φ : R →+* ℂ).mapMatrix M).det ≠ 0 := by
        rw [← RingHom.map_det]; exact hφ
      set w : T → ℂ := fun s => ∏ i, v i ^ s.1 i with hw
      have hw0 : Matrix.vecMul w ((φ : R →+* ℂ).mapMatrix M) = 0 := by
        ext s'
        have hev : eval v (map (φ : R →+* ℂ) (Q s')) = 0 := by
          rw [hQmap φ s', map_sum]
          exact Finset.sum_eq_zero fun j _ => by rw [map_mul, hv (idx j), mul_zero]
        have hsupp : (map (φ : R →+* ℂ) (Q s')).support ⊆ T := by
          intro s hs
          rw [hTmem]
          have := ((hQh s').map (φ : R →+* ℂ)) (mem_support_iff.1 hs)
          rw [Finsupp.degree_eq_weight_one]; exact this
        rw [eval_eq', Finset.sum_subset hsupp (fun s _ hs => by
          rw [notMem_support_iff.1 hs, zero_mul]), ← Finset.sum_coe_sort] at hev
        rw [Matrix.vecMul, dotProduct, Pi.zero_apply, ← hev]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [RingHom.mapMatrix_apply, Matrix.map_apply, hM, hw]
        simp only
        rw [coeff_map, mul_comm]
      have hwz := Matrix.eq_zero_of_vecMul_eq_zero hdet hw0
      funext i
      have hmem : Finsupp.single i k ∈ T := by rw [hTmem, Finsupp.degree_single]
      have := congrFun hwz ⟨_, hmem⟩
      rw [hw] at this
      simp only [Pi.zero_apply] at this
      rw [Finset.prod_eq_single i (fun j _ hj => by simp [hj.symm])
        (by simp)] at this
      rw [Finsupp.single_eq_same] at this
      exact IsNilpotent.eq_zero ⟨k, this⟩

end SemialgMoments

end
end
