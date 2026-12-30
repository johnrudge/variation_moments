module

public import SemialgMoments.ThmE.Constants
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.Pi
public import SemialgMoments.ThmE.Concrete

/-!
# Taylor coefficients of polynomial families

Every Taylor coefficient of a polynomial family `𝒲(c)` is a polynomial over `ℚ` in the
parameters `c`. For moment series this uses `∫_{[0,1]^n} x^d = ∏ 1/(d_i+1)`; for diagonals it
uses the inverse of `Q` with `Q(0) = 1`, formed over the coefficient ring. `PF S F` says that
`F : (Param → ℂ) → ℂ⟦t⟧` has this property, with polynomials in the parameters of `S`.
-/

@[expose] public section
noncomputable section

namespace SemialgMoments.ThmE.Concrete

open MvPolynomial MeasureTheory
open scoped Classical PowerSeries
set_option linter.unusedSectionVars false

variable {Param : Type}

/-- Every coefficient is a polynomial over `ℚ` in the parameters of `S`. -/
def PF (S : Set Param) (F : (Param → ℂ) → ℂ⟦X⟧) : Prop :=
  ∀ m, ∃ p ∈ supported ℚ S, ∀ c, PowerSeries.coeff m (F c) = aeval c p

theorem PF.add {S : Set Param} {F G} (hF : PF S F) (hG : PF S G) : PF S (fun c => F c + G c) := by
  intro m
  obtain ⟨p, hp, h⟩ := hF m
  obtain ⟨q, hq, h'⟩ := hG m
  exact ⟨p + q, add_mem hp hq, fun c => by rw [map_add, h, h', map_add]⟩

theorem PF.mul {S : Set Param} {F G} (hF : PF S F) (hG : PF S G) : PF S (fun c => F c * G c) := by
  intro m
  choose p hp h using hF
  choose q hq h' using hG
  refine ⟨∑ x ∈ Finset.HasAntidiagonal.antidiagonal m, p x.1 * q x.2,
    sum_mem fun x _ => mul_mem (hp _) (hq _), fun c => ?_⟩
  rw [PowerSeries.coeff_mul, map_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [h, h', map_mul]

theorem PF.const {S : Set Param} (a : ℚ) : PF S (fun _ => PowerSeries.C (a : ℂ)) := by
  intro m
  refine ⟨if m = 0 then C a else 0, ?_, fun c => ?_⟩
  · split_ifs
    · exact (supported ℚ S).algebraMap_mem a
    · exact zero_mem _
  rw [PowerSeries.coeff_C]
  split_ifs <;> simp

theorem PF.X {S : Set Param} : PF S (fun _ => PowerSeries.X) := by
  intro m
  refine ⟨if m = 1 then 1 else 0, by split_ifs <;> simp [one_mem, zero_mem], fun c => ?_⟩
  rw [PowerSeries.coeff_X]
  split_ifs <;> simp

theorem PF.param {S : Set Param} {p : Param} (hp : p ∈ S) :
    PF S (fun c => PowerSeries.C (c p)) := by
  intro m
  refine ⟨if m = 0 then MvPolynomial.X p else 0, ?_, fun c => ?_⟩
  · split_ifs
    · exact MvPolynomial.X_mem_supported.2 hp
    · exact zero_mem _
  rw [PowerSeries.coeff_C]
  split_ifs <;> simp

theorem PF.deriv {S : Set Param} {F} (hF : PF S F) (e : ℕ) : PF S (fun c => dt e (F c)) := by
  induction e with
  | zero => simpa [dt] using hF
  | succ e ih =>
    intro m
    obtain ⟨p, hp, h⟩ := ih (m + 1)
    refine ⟨p * C ((m : ℚ) + 1), mul_mem hp ?_, fun c => ?_⟩
    · rw [← algebraMap_eq]; exact Subalgebra.algebraMap_mem _ _
    show PowerSeries.coeff m (dt (e + 1) (F c)) = _
    rw [show dt (e + 1) (F c) = PowerSeries.derivative (R := ℂ) (dt e (F c)) from
      Function.iterate_succ_apply' _ _ _, PowerSeries.coeff_derivative, h, map_mul, aeval_C]
    simp

theorem PF.mono {S T : Set Param} (hST : S ⊆ T) {F} (hF : PF S F) : PF T F := by
  intro m
  obtain ⟨p, hp, h⟩ := hF m
  exact ⟨p, supported_mono hST hp, h⟩

/-! ### Templates with coefficients in `S` -/

/-- All coefficients of a template involve only parameters of `S`. -/
def TS (S : Set Param) {n : ℕ} (f : Tmpl Param n) : Prop := ∀ d, f.coeff d ∈ supported ℚ S

theorem TS.mul {S : Set Param} {n : ℕ} {f g : Tmpl Param n} (hf : TS S f) (hg : TS S g) :
    TS S (f * g) := fun d => by
  rw [coeff_mul]; exact sum_mem fun x _ => mul_mem (hf _) (hg _)

theorem TS.one {S : Set Param} {n : ℕ} : TS S (1 : Tmpl Param n) := fun d => by
  rw [coeff_one]; split_ifs <;> simp [one_mem, zero_mem]

theorem TS.pow {S : Set Param} {n : ℕ} {f : Tmpl Param n} (hf : TS S f) (m : ℕ) :
    TS S (f ^ m) := by
  induction m with
  | zero => simpa using TS.one
  | succ m ih => rw [pow_succ]; exact ih.mul hf

/-! ### Moments -/

theorem integral_cube_monomial {n : ℕ} (d : Fin n →₀ ℕ) :
    ∫ x in Set.Icc (0 : Fin n → ℝ) 1, ∏ i, ((x i : ℂ)) ^ d i =
      ∏ i, ((1 : ℂ) / ((d i : ℂ) + 1)) := by
  rw [← Set.pi_univ_Icc, volume_pi, Measure.restrict_pi_pi]
  rw [integral_fintype_prod_eq_prod (f := fun i (y : ℝ) => (y : ℂ) ^ d i)]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [Pi.zero_apply, Pi.one_apply]
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  have : ∫ y in (0 : ℝ)..1, ((y : ℂ)) ^ d i = ((∫ y in (0 : ℝ)..1, y ^ d i : ℝ) : ℂ) := by
    simp_rw [← Complex.ofReal_pow]; exact intervalIntegral.integral_ofReal
  rw [this, integral_pow]
  push_cast
  simp

theorem PF.moment {S : Set Param} {n : ℕ} {f h : Tmpl Param n} (hf : TS S f) (hh : TS S h) :
    PF S (fun c => momentSeries n (f.ev c) (h.ev c)) := by
  intro m
  set g := f ^ m * h
  have hg : TS S g := (hf.pow m).mul hh
  refine ⟨∑ d ∈ g.support, g.coeff d * C (∏ i, (1 : ℚ) / ((d i : ℚ) + 1)),
    sum_mem fun d _ => mul_mem (hg d) (by rw [← algebraMap_eq]; exact Subalgebra.algebraMap_mem _ _),
    fun c => ?_⟩
  simp only [momentSeries, PowerSeries.coeff_mk, cubeMoment]
  have hpt : ∀ x : Fin n → ℝ, (eval (fun i => (x i : ℂ)) (f.ev c)) ^ m *
      eval (fun i => (x i : ℂ)) (h.ev c) =
      ∑ d ∈ g.support, aeval c (g.coeff d) * ∏ i, ((x i : ℂ)) ^ d i := by
    intro x
    rw [← map_pow, ← map_mul, Tmpl.ev, Tmpl.ev, ← map_pow, ← map_mul, eval_map, eval₂_eq']
    rfl
  simp_rw [hpt]
  rw [integral_finsetSum]
  · rw [map_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [integral_const_mul, integral_cube_monomial, map_mul, aeval_C]
    simp
  · intro d _
    refine ContinuousOn.integrableOn_compact isCompact_Icc (Continuous.continuousOn ?_)
    fun_prop

/-! ### Diagonals -/

theorem coe_map_mv {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) {n : ℕ}
    (f : MvPolynomial (Fin n) R) :
    ((MvPolynomial.map φ f : MvPolynomial (Fin n) S) : MvPowerSeries (Fin n) S) =
      MvPowerSeries.map φ (f : MvPowerSeries (Fin n) R) := by
  ext d
  rw [MvPolynomial.coeff_coe, MvPowerSeries.coeff_map, MvPolynomial.coeff_coe, coeff_map]

theorem invOfUnit_mem {S : Set Param} {n : ℕ} (Q : MvPowerSeries (Fin n) (MvPolynomial Param ℚ))
    (hQ : ∀ d, MvPowerSeries.coeff d Q ∈ supported ℚ S) :
    ∀ d, MvPowerSeries.coeff d (Q.invOfUnit 1) ∈ supported ℚ S := by
  intro d
  induction d using WellFoundedLT.induction with
  | _ d ih =>
    rw [MvPowerSeries.coeff_invOfUnit]
    split_ifs
    · simp [one_mem]
    · refine mul_mem (by simp [one_mem]) (sum_mem fun x hx => ?_)
      split_ifs with hlt
      · exact mul_mem (hQ _) (ih _ hlt)
      · exact zero_mem _

theorem PF.diag {S : Set Param} {n : ℕ} {P Q : Tmpl Param n} (hP : TS S P) (hQs : TS S Q)
    (hQ : MvPolynomial.constantCoeff Q = 1) :
    PF S (fun c => diagSeries n (P.ev c) (Q.ev c)) := by
  set Qi := (Q : MvPowerSeries (Fin n) (MvPolynomial Param ℚ)).invOfUnit 1
  have hc1 : MvPowerSeries.constantCoeff (Q : MvPowerSeries (Fin n) (MvPolynomial Param ℚ)) = 1 := by
    rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, MvPolynomial.coeff_coe,
      ← MvPolynomial.constantCoeff_eq, hQ]
  have hQi : (Q : MvPowerSeries (Fin n) (MvPolynomial Param ℚ)) * Qi = 1 :=
    MvPowerSeries.mul_invOfUnit _ _ (by rw [hc1]; rfl)
  intro m
  set d := Finsupp.equivFunOnFinite.symm fun _ : Fin n => m
  refine ⟨MvPowerSeries.coeff d ((P : MvPowerSeries (Fin n) _) * Qi), ?_, fun c => ?_⟩
  · rw [MvPowerSeries.coeff_mul]
    refine sum_mem fun x _ => mul_mem ?_ (invOfUnit_mem _ (fun e => ?_) _)
    · rw [MvPolynomial.coeff_coe]; exact hP _
    · rw [MvPolynomial.coeff_coe]; exact hQs _
  set φ : MvPolynomial Param ℚ →+* ℂ := (aeval c).toRingHom
  have hinv : ((Q.ev c : MvPolynomial (Fin n) ℂ) : MvPowerSeries (Fin n) ℂ)⁻¹ =
      MvPowerSeries.map φ Qi := by
    symm
    rw [MvPowerSeries.eq_inv_iff_mul_eq_one]
    · rw [Tmpl.ev, coe_map_mv, mul_comm, ← map_mul, hQi, map_one]
    · rw [Tmpl.ev, coe_map_mv, MvPowerSeries.constantCoeff_map]
      rw [hc1, map_one]; exact one_ne_zero
  simp only [diagSeries, PowerSeries.coeff_mk]
  rw [hinv, Tmpl.ev, coe_map_mv, ← map_mul, MvPowerSeries.coeff_map]
  rfl

/-! ### Polynomial families -/

theorem PF.congr {S : Set Param} {F G : (Param → ℂ) → ℂ⟦X⟧} (hFG : ∀ c, F c = G c) (hF : PF S F) :
    PF S G := by
  have : F = G := funext hFG
  exact this ▸ hF

theorem PF.zero {S : Set Param} : PF S (fun _ => 0) := fun m => ⟨0, zero_mem _, fun c => by simp⟩

theorem PF.one {S : Set Param} : PF S (fun _ => 1) := by
  intro m
  refine ⟨if m = 0 then 1 else 0, by split_ifs <;> simp [one_mem, zero_mem], fun c => ?_⟩
  rw [PowerSeries.coeff_one]
  split_ifs <;> simp

theorem PF.algMap {S : Set Param} (a : ℚ) : PF S (fun _ => algebraMap ℚ ℂ⟦X⟧ a) := by
  refine PF.congr (fun c => ?_) (PF.const (S := S) a)
  rw [IsScalarTower.algebraMap_apply ℚ ℂ ℂ⟦X⟧]
  rfl

theorem PF.sum {S : Set Param} {ι : Type*} (s : Finset ι) (F : ι → (Param → ℂ) → ℂ⟦X⟧)
    (h : ∀ i ∈ s, PF S (F i)) : PF S (fun c => ∑ i ∈ s, F i c) := by
  induction s using Finset.induction_on with
  | empty => simpa using PF.zero
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem PF.prod {S : Set Param} {ι : Type*} (s : Finset ι) (F : ι → (Param → ℂ) → ℂ⟦X⟧)
    (h : ∀ i ∈ s, PF S (F i)) : PF S (fun c => ∏ i ∈ s, F i c) := by
  induction s using Finset.induction_on with
  | empty => simpa using PF.one
  | insert i s hi ih =>
    simp_rw [Finset.prod_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).mul (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem PF.pow {S : Set Param} {F} (hF : PF S F) (k : ℕ) : PF S (fun c => F c ^ k) := by
  refine PF.congr (fun c => ?_) (PF.prod (Finset.range k) (fun _ => F) (fun _ _ => hF))
  simp

/-- The parameters in the coefficients of a template. -/
def paramsT {n : ℕ} (f : Tmpl Param n) : Finset Param := f.support.biUnion fun d => (f.coeff d).vars

theorem TS.paramsT {n : ℕ} (f : Tmpl Param n) : TS ↑(paramsT f) f := fun d => by
  rw [mem_supported]
  by_cases hd : d ∈ f.support
  · intro p hp
    simp only [Concrete.paramsT, Finset.coe_biUnion, Finset.mem_coe, Set.mem_iUnion]
    exact ⟨d, hd, hp⟩
  · rw [MvPolynomial.notMem_support_iff.1 hd, vars_0]; simp

theorem TS.mono {S T : Set Param} (hST : S ⊆ T) {n : ℕ} {f : Tmpl Param n} (hf : TS S f) :
    TS T f := fun d => supported_mono hST (hf d)

/-- The parameters of a variable. -/
def paramsV : Var Param → Finset Param
  | Sum.inl p => {p}
  | Sum.inr none => ∅
  | Sum.inr (some (Sum.inl s)) => paramsT s.f ∪ paramsT s.h
  | Sum.inr (some (Sum.inr s)) => paramsT s.P ∪ paramsT s.Q

theorem PF.varVal (v : Var Param) : PF ↑(paramsV v) (fun c => varVal c v) := by
  rcases v with p | _ | s | s
  · exact PF.param (by simp [paramsV])
  · exact PF.X
  · exact PF.deriv (PF.moment ((TS.paramsT _).mono (by simp [paramsV]))
      ((TS.paramsT _).mono (by simp [paramsV]))) s.e
  · exact PF.deriv (PF.diag ((TS.paramsT _).mono (by simp [paramsV]))
      ((TS.paramsT _).mono (by simp [paramsV])) s.hQ) s.e

/-- The parameters of a polynomial family. -/
def paramsF (W : Fam Param) : Finset Param := W.vars.biUnion paramsV

theorem PF.fval (W : Fam Param) : PF ↑(paramsF W) (fun c => Concrete.fval c W) := by
  refine PF.congr (fun c => (by rw [Concrete.fval, aeval_def, eval₂_eq] :
    (∑ d ∈ W.support, algebraMap ℚ ℂ⟦X⟧ (W.coeff d) *
      ∏ v ∈ d.support, Concrete.varVal c v ^ d v) = _))
    (PF.sum _ _ fun d hd => (PF.algMap _).mul (PF.prod _ _ fun v hv => ?_))
  refine (PF.pow (PF.varVal v) _).mono ?_
  intro p hp
  simp only [paramsF, Finset.coe_biUnion, Finset.mem_coe, Set.mem_iUnion]
  exact ⟨v, MvPolynomial.mem_vars_iff_mem_support v |>.2 ⟨d, hd, hv⟩, hp⟩

/-- Finitely many coefficients cut out the vanishing of a family (Hilbert's basis theorem). -/
theorem exists_finite_eqns {S : Finset Param} {F : (Param → ℂ) → ℂ⟦X⟧} (hF : PF ↑S F) :
    ∃ T : Finset (MvPolynomial Param ℚ), (∀ q ∈ T, q ∈ supported ℚ (S : Set Param) ∧
      ∀ c, F c = 0 → aeval c q = 0) ∧ ∀ c, (∀ q ∈ T, aeval c q = 0) → F c = 0 := by
  choose p hp h using hF
  set R' := supported ℚ (S : Set Param)
  have : IsNoetherianRing R' :=
    isNoetherianRing_of_ringEquiv _ (supportedEquivMvPolynomial (R := ℚ) (S : Set Param)).symm.toRingEquiv
  let f : ℕ →o Ideal R' := ⟨fun N => Ideal.span ((fun k => (⟨p k, hp k⟩ : R')) '' {k | k ≤ N}),
    fun N M hNM => Ideal.span_mono (Set.image_mono fun k hk => le_trans hk hNM)⟩
  obtain ⟨N, hN⟩ := monotone_stabilizes_iff_noetherian.2 (isNoetherianRing_iff.1 inferInstance) f
  refine ⟨(Finset.range (N + 1)).image p, fun q hq => ?_, fun c hc => ?_⟩
  · obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hq
    exact ⟨hp k, fun c hc => by rw [← h, hc, map_zero]⟩
  · ext m
    rw [h, map_zero]
    let φ : R' →+* ℂ := (aeval c).toRingHom.comp R'.val.toRingHom
    have hle : f N ≤ RingHom.ker φ := by
      refine Ideal.span_le.2 ?_
      rintro _ ⟨k, hk, rfl⟩
      exact hc _ (Finset.mem_image_of_mem _ (Finset.mem_range.2 (Nat.lt_succ_of_le hk)))
    have hm : (⟨p m, hp m⟩ : R') ∈ f N := by
      rw [hN (max N m) (le_max_left _ _)]
      exact Ideal.subset_span ⟨m, show m ≤ max N m from le_max_right _ _, rfl⟩
    exact hle hm

end SemialgMoments.ThmE.Concrete
