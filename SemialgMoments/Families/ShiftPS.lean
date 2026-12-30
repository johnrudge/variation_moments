module

public import SemialgMoments.Families.PSFlat
public import Mathlib.RingTheory.MvPowerSeries.Inverse
public import Mathlib.RingTheory.TensorProduct.MvPolynomial
public import Mathlib.RingTheory.RingHom.Flat
public import Mathlib.RingTheory.Ideal.UFD
public import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-!
# The shifted embedding `k[X] → ℂ⟦Z⟧`, `X ↦ a + Z`

* `ShiftPS.maximalIdeal_eq`: the maximal ideal of `F⟦Z⟧` (char 0, finitely many variables) is
  `(Z₁, …, Z_p)`.
-/

@[expose] public section

open MvPowerSeries

namespace ShiftPS

variable {σ F : Type*} [Fintype σ] [Field F] [CharZero F]

/-- Power series with zero constant term lie in `(Z_i)` (Euler's trick). -/
theorem mem_span_X (f : MvPowerSeries σ F) (hf : constantCoeff f = 0) :
    f ∈ Ideal.span (Set.range (X : σ → MvPowerSeries σ F)) := by
  classical
  let D : (σ →₀ ℕ) → F := fun m => ∑ j, (m j : F)
  let g : σ → MvPowerSeries σ F := fun i m =>
    coeff (m + Finsupp.single i 1) f * (((m i : F) + 1) / (D m + 1))
  have hcoeff : ∀ (i : σ) (n : σ →₀ ℕ), coeff n (X i * g i) = coeff n f * ((n i : F) / D n) := by
    intro i n
    rw [X_def, coeff_monomial_mul, one_mul]
    split_ifs with h
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + Finsupp.single i 1 :=
        ⟨n - Finsupp.single i 1, (tsub_add_cancel_of_le h).symm⟩
      rw [add_tsub_cancel_right]
      change coeff (m + Finsupp.single i 1) f * (((m i : F) + 1) / (D m + 1)) = _
      congr 2
      · simp
      · simp only [D, Finsupp.coe_add, Pi.add_apply, Nat.cast_add, Finset.sum_add_distrib,
          Finsupp.single_apply]
        simp
    · have : n i = 0 := by
        by_contra hne
        exact h (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hne))
      simp [this]
  have hsum : f = ∑ i, X i * g i := by
    ext n
    rw [map_sum]
    simp only [hcoeff, div_eq_mul_inv]
    rw [← Finset.mul_sum, ← Finset.sum_mul]
    by_cases hD : D n = 0
    · have hn : n = 0 := by
        have h0 : ((∑ j, n j : ℕ) : F) = 0 := by rw [Nat.cast_sum]; exact hD
        have h1 : ∑ j, n j = 0 := by exact_mod_cast h0
        ext j; exact (Finset.sum_eq_zero_iff.1 h1) j (Finset.mem_univ _)
      subst hn
      simp [hf]
    · change coeff n f = coeff n f * (D n * (D n)⁻¹)
      rw [mul_inv_cancel₀ hD, mul_one]
  rw [hsum]
  exact Ideal.sum_mem _ (fun i _ => Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨i, rfl⟩))

omit [CharZero F] in
theorem X_mem_maximalIdeal (i : σ) : X i ∈ IsLocalRing.maximalIdeal (MvPowerSeries σ F) := by
  intro hu
  have := (MvPowerSeries.isUnit_iff_constantCoeff).1 hu
  simp at this

theorem maximalIdeal_eq :
    IsLocalRing.maximalIdeal (MvPowerSeries σ F) = Ideal.span (Set.range X) := by
  apply le_antisymm
  · intro f hf
    apply mem_span_X
    by_contra h
    exact hf ((MvPowerSeries.isUnit_iff_constantCoeff).2 (isUnit_iff_ne_zero.2 h))
  · rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    intro hu
    have := (MvPowerSeries.isUnit_iff_constantCoeff).1 hu
    simp at this

section shift

variable {k : Type*} [Field k] [Algebra k F]

omit [Fintype σ] [CharZero F] in
/-- `MvPolynomial.map` along a field extension is flat. -/
theorem map_flat : (MvPolynomial.map (σ := σ) (algebraMap k F)).Flat := by
  letI := MvPolynomial.algebraMvPolynomial (σ := σ) (R := k) (S := F)
  rw [show MvPolynomial.map (σ := σ) (algebraMap k F) = algebraMap _ _ from rfl,
    RingHom.flat_algebraMap_iff]
  exact Module.Flat.isBaseChange (R := k) (S := MvPolynomial σ k) (M := F) _
    (Algebra.IsPushout.out (R := k) (S := MvPolynomial σ k) (R' := F) (S' := MvPolynomial σ F))

/-- Translation `X ↦ a + X` of `F[X]`. -/
noncomputable def transl (a : σ → F) : MvPolynomial σ F →ₐ[F] MvPolynomial σ F :=
  MvPolynomial.aeval (fun i => MvPolynomial.C (a i) + MvPolynomial.X i)

omit [Fintype σ] [CharZero F] in
theorem transl_comp (a b : σ → F) : (transl a).comp (transl b) = transl (a + b) := by
  apply MvPolynomial.algHom_ext
  intro i
  simp only [transl, AlgHom.comp_apply, MvPolynomial.aeval_X, map_add, MvPolynomial.aeval_C,
    Pi.add_apply]
  simp [MvPolynomial.algebraMap_eq]; ring

omit [Fintype σ] [CharZero F] in
theorem transl_zero : transl (0 : σ → F) = AlgHom.id F _ := by
  apply MvPolynomial.algHom_ext
  intro i; simp [transl]

omit [Fintype σ] [CharZero F] in
theorem transl_bijective (a : σ → F) : Function.Bijective (transl a) := by
  refine Function.bijective_iff_has_inverse.2 ⟨transl (-a), fun x => ?_, fun x => ?_⟩
  · change ((transl (-a)).comp (transl a)) x = x
    rw [transl_comp, neg_add_cancel, transl_zero]; rfl
  · change ((transl a).comp (transl (-a))) x = x
    rw [transl_comp, add_neg_cancel, transl_zero]; rfl

/-- The shifted embedding `k[X] → F⟦Z⟧`, `X ↦ a + Z`. -/
noncomputable def shift (a : σ → F) : MvPolynomial σ k →+* MvPowerSeries σ F :=
  (MvPolynomial.coeToMvPowerSeries.ringHom).comp
    ((transl a).toRingHom.comp (MvPolynomial.map (algebraMap k F)))

omit [Fintype σ] [CharZero F] in
theorem shift_X (a : σ → F) (i : σ) :
    shift (k := k) a (MvPolynomial.X i) = MvPowerSeries.C (a i) + MvPowerSeries.X i := by
  simp only [shift, transl, MvPolynomial.coeToMvPowerSeries.ringHom, RingHom.coe_comp,
    RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, Function.comp_apply, MvPolynomial.map_X,
    AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_X]
  exact (MvPolynomial.coe_add _ _).trans (by rw [MvPolynomial.coe_C, MvPolynomial.coe_X])

omit [Fintype σ] [CharZero F] in
theorem shift_C (a : σ → F) (c : k) :
    shift (k := k) a (MvPolynomial.C c) = MvPowerSeries.C (algebraMap k F c) := by
  simp only [shift, transl, MvPolynomial.coeToMvPowerSeries.ringHom, RingHom.coe_comp,
    RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, Function.comp_apply, MvPolynomial.map_C,
    AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_C]
  exact MvPolynomial.coe_C _

omit [Fintype σ] [CharZero F] in
theorem shift_injective (a : σ → F) : Function.Injective (shift (k := k) a) := by
  unfold shift
  rw [RingHom.coe_comp, RingHom.coe_comp]
  exact Function.Injective.comp (MvPolynomial.coe_injective σ F) (Function.Injective.comp
    (transl_bijective a).1 (MvPolynomial.map_injective _ (algebraMap k F).injective))

omit [CharZero F] in
theorem shift_flat (a : σ → F) : (shift (k := k) a).Flat := by
  refine RingHom.Flat.comp (RingHom.Flat.comp map_flat
    (RingHom.Flat.of_bijective (transl_bijective a))) ?_
  rw [show (MvPolynomial.coeToMvPowerSeries.ringHom : MvPolynomial σ F →+* MvPowerSeries σ F) =
    algebraMap _ _ from rfl, RingHom.flat_algebraMap_iff]
  exact PSFlat.flat

omit [Fintype σ] [CharZero F] in
theorem pderiv_shift (a : σ → F) (i : σ) (g : MvPolynomial σ k) :
    MvPowerSeries.pderiv i (shift a g) = shift a (MvPolynomial.pderiv i g) := by
  classical
  induction g using MvPolynomial.induction_on with
  | C c => simp [shift_C]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p j hp =>
    rw [map_mul, Derivation.leibniz, shift_X, smul_eq_mul, smul_eq_mul, map_add,
      MvPowerSeries.pderiv_C, zero_add, hp, Derivation.leibniz, MvPolynomial.pderiv_X,
      smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, shift_X, MvPowerSeries.pderiv_X]
    by_cases h : i = j
    · subst h; simp
    · simp [Ne.symm h]

end shift

section hyps

/-- Going-down for a flat map into a Noetherian ring bounds heights of contractions. -/
theorem height_comap_le_of_flat {R T : Type*} [CommRing R] [CommRing T] [IsNoetherianRing R]
    [IsNoetherianRing T]
    (φ : R →+* T) (hφ : φ.Flat) (Q : Ideal T) [Q.IsPrime] : (Q.comap φ).height ≤ Q.height := by
  letI := φ.toAlgebra
  haveI : Module.Flat R T := hφ
  set p := Q.comap (algebraMap R T)
  haveI : Q.LiesOver p := ⟨rfl⟩
  rw [Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown p Q]
  exact le_self_add

variable {k : Type*} [Field k] [Algebra k F] [CharZero k]

/-- `g` is a uniformiser at height-one primes (derivation argument). -/
theorem not_mul_mem_sq (a : σ → F) {Q : Ideal (MvPowerSeries σ F)} [Q.IsPrime]
    {g : MvPolynomial σ k} (hg : Q.comap (shift a) = Ideal.span {g})
    (hgu : ¬ IsUnit g) (hg0 : g ≠ 0) {s : MvPowerSeries σ F} (hs : s ∉ Q) :
    shift a g * s ∉ Q ^ 2 := by
  intro hmem
  have hgQ : shift a g ∈ Q := by
    have : g ∈ Q.comap (shift a) := by rw [hg]; exact Ideal.mem_span_singleton_self g
    exact this
  have hall : ∀ i, MvPolynomial.pderiv i g = 0 := by
    intro i
    have hD := PSFlat.deriv_sq_mem (k := F) (MvPowerSeries.pderiv i) Q hmem
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul] at hD
    have h2 : s * MvPowerSeries.pderiv i (shift a g) ∈ Q := by
      have := Q.sub_mem hD (Q.mul_mem_left (MvPowerSeries.pderiv i s) hgQ)
      convert this using 1; ring
    have h3 : shift a (MvPolynomial.pderiv i g) ∈ Q := by
      rw [← pderiv_shift]
      exact (Ideal.IsPrime.mem_or_mem ‹_› h2).resolve_left hs
    have h4 : MvPolynomial.pderiv i g ∈ Ideal.span {g} := by rw [← hg]; exact h3
    exact PSFlat.pderiv_eq_zero_of_dvd hg0 i (Ideal.mem_span_singleton.1 h4)
  apply hgu
  rw [PSFlat.eq_C_of_pderiv_eq_zero hall] at hg0 ⊢
  exact (MvPolynomial.C_ne_zero.1 hg0 |> isUnit_iff_ne_zero.2).map MvPolynomial.C

/-- KEY's unramifiedness hypothesis for the shifted embedding. -/
theorem hunr (a : σ → F) (Q : Ideal (MvPowerSeries σ F)) (hQ : Q.IsPrime) (h1 : Q.height = 1)
    (hne : Q.comap (shift (k := k) a) ≠ ⊥) :
    ∃ g ∈ Q.comap (shift (k := k) a), ∀ s, s ∉ Q → shift a g * s ∉ Q ^ 2 := by
  have hle := height_comap_le_of_flat _ (shift_flat (k := k) a) Q
  rw [h1] at hle
  set P := Q.comap (shift (k := k) a)
  have hne0 : P.height ≠ 0 := fun h => hne (Ideal.height_eq_zero_iff_eq_bot.1 h)
  have hP1 : P.height = 1 := by
    revert hle hne0; generalize P.height = n; intro hle hne0
    match n with
    | ⊤ => exact absurd hle (by decide)
    | (n : ℕ) =>
      have : n ≤ 1 := by exact_mod_cast hle
      interval_cases n <;> simp_all
  obtain ⟨g, hg'⟩ := (UniqueFactorizationMonoid.isPrincipal_of_height_eq_one hP1).principal
  have hg : P = Ideal.span {g} := hg'
  refine ⟨g, by rw [hg]; exact Ideal.mem_span_singleton_self g, fun s hs => ?_⟩
  refine not_mul_mem_sq a hg (fun hu => ?_) (fun h0 => ?_) hs
  · have hPt : P ≠ ⊤ := (Ideal.IsPrime.comap (shift (k := k) a)).ne_top
    exact hPt (by rw [hg]; exact Ideal.span_singleton_eq_top.2 hu)
  · exact hne (by rw [hg, h0, Ideal.span_singleton_eq_bot])

/-- `𝔪 = n·F⟦Z⟧` for `n = (X_i - a_i)` when `a` comes from `k`. -/
theorem maximalIdeal_eq_map (a : σ → k) :
    IsLocalRing.maximalIdeal (MvPowerSeries σ F) =
      (Ideal.span (Set.range fun i => MvPolynomial.X i - MvPolynomial.C (a i))).map
        (shift (k := k) (fun i => algebraMap k F (a i))) := by
  rw [maximalIdeal_eq, Ideal.map_span, ← Set.range_comp]
  congr 2
  ext i
  simp [shift_X, shift_C]

end hyps

end ShiftPS

end
