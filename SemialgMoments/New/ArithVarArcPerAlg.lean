module

public import SemialgMoments.New.ArithVarLerayDefs
public import Mathlib.RingTheory.Radical.Basic
public import Mathlib.FieldTheory.Perfect
public import Mathlib.FieldTheory.RatFunc.Basic
public import Mathlib.RingTheory.Localization.Integral

/-!
# Algebra for arc–period data: squarefree end-point polynomials and reflection

* `finite_compl_regular_of_bezout`: a Bézout relation `A p + B ∂_w p = D(z)` with `D ≠ 0` gives a
  cofinite regular locus;
* `exists_sqfree`: for `P₀ ≠ 0` in `ℚ̄[t][x]` there is `E ≠ 0` in `ℚ̄[t][x]`, separable over
  `ℚ̄(t)` (in the form of a Bézout relation), and `c ≠ 0` in `ℚ̄[t]` with `c E^n = P₀ A`; so
  every zero of `P₀` over a point `t` with `c(t) ≠ 0` is a zero of `E` (`bev_eq_zero_of_sqfree`),
  and `E(t, ·)` has simple roots for all but finitely many `t` (`finite_compl_regular_toC`);
* `reflW N P₀`: the reflection `t^N P₀(1/t, x)` in the inner variable (`bev_reflW`).
-/

@[expose] public section
noncomputable section

open Polynomial Problem26 Filter Topology Set

namespace SemialgMoments.ArithVar.ArcPer

open SemialgMoments.OneVar SemialgMoments.Monodromy SemialgMoments.ArithVar.Leray

/-- A Bézout relation between `p` and `∂p/∂w` over `ℂ[z]` gives a cofinite regular locus. -/
theorem finite_compl_regular_of_bezout {p A B : ℂ[X][X]} {D : ℂ[X]} (hD : D ≠ 0)
    (h : A * p + B * derivative p = C D) : (Regular p)ᶜ.Finite := by
  apply finite_compl_regular
  set ι := algebraMap ℂ[X] (RatFunc ℂ)
  have hD' : ι D ≠ 0 := fun h0 =>
    hD ((IsFractionRing.injective ℂ[X] (RatFunc ℂ)) (h0.trans (map_zero ι).symm))
  refine ⟨C (ι D)⁻¹ * A.map ι, C (ι D)⁻¹ * B.map ι, ?_⟩
  have h' := congrArg (Polynomial.map ι) h
  simp only [Polynomial.map_add, Polynomial.map_mul, map_C, ← derivative_map] at h'
  rw [mul_assoc, mul_assoc, ← mul_add, h', ← C_mul, inv_mul_cancel₀ hD', C_1]

/-- `bev` is multiplicative. -/
theorem bev_mul (p q : KZ.Qbar[X][X]) (z w : ℂ) : bev (p * q) z w = bev p z w * bev q z w := by
  simp [bev, eval₂_mul]

theorem bev_pow (p : KZ.Qbar[X][X]) (n : ℕ) (z w : ℂ) : bev (p ^ n) z w = bev p z w ^ n := by
  simp [bev, eval₂_pow]

theorem bev_C (c : KZ.Qbar[X]) (z w : ℂ) : bev (C c) z w = c.eval₂ (algebraMap KZ.Qbar ℂ) z := by
  simp [bev]

/-- **Squarefree reduction.** -/
theorem exists_sqfree (P₀ : KZ.Qbar[X][X]) (hP₀ : P₀ ≠ 0) :
    ∃ (E : KZ.Qbar[X][X]) (c : KZ.Qbar[X]), E ≠ 0 ∧ c ≠ 0 ∧
      (∃ (A B : KZ.Qbar[X][X]) (D : KZ.Qbar[X]), D ≠ 0 ∧ A * E + B * derivative E = C D) ∧
      ∃ (n : ℕ) (A : KZ.Qbar[X][X]), C c * E ^ n = P₀ * A := by
  classical
  set K := RatFunc KZ.Qbar
  set ι := algebraMap KZ.Qbar[X] K with hι
  have hinj : Function.Injective ι := IsFractionRing.injective KZ.Qbar[X] K
  have hinjm : Function.Injective (Polynomial.map ι) := Polynomial.map_injective _ hinj
  set PK := P₀.map ι
  have hPK : PK ≠ 0 := fun h0 => hP₀ (hinjm (h0.trans (Polynomial.map_zero ι).symm))
  set EK := UniqueFactorizationMonoid.radical PK
  have hEK0 : EK ≠ 0 := UniqueFactorizationMonoid.radical_ne_zero
  have hsep : EK.Separable :=
    PerfectField.separable_iff_squarefree.2 UniqueFactorizationMonoid.squarefree_radical
  obtain ⟨n, AK, hAK⟩ := UniqueFactorizationMonoid.exists_dvd_radical_self_pow hPK
  obtain ⟨b, hb, hEb⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors KZ.Qbar[X]) EK
  obtain ⟨b', hb', hAb⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors KZ.Qbar[X]) AK
  rw [← hι] at hEb hAb
  set E := IsLocalization.integerNormalization (nonZeroDivisors KZ.Qbar[X]) EK
  set A0 := IsLocalization.integerNormalization (nonZeroDivisors KZ.Qbar[X]) AK
  have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
  have hb'0 : b' ≠ 0 := nonZeroDivisors.ne_zero hb'
  have hιb : ι b ≠ 0 := fun h0 => hb0 (hinj (h0.trans (map_zero ι).symm))
  have hsmul : ∀ (c : KZ.Qbar[X]) (q : K[X]), c • q = C (ι c) * q := fun c q => by
    rw [Algebra.smul_def, Polynomial.algebraMap_apply]
  have hE0 : E ≠ 0 := fun h0 => hEK0 (IsFractionRing.integerNormalization_eq_zero_iff.1 h0)
  -- separability of the image of `E`
  have hsepE : (E.map ι).Separable := by
    rw [hEb, hsmul]
    refine ((separable_C _).2 (Ne.isUnit hιb)).mul hsep ?_
    exact ⟨C (ι b)⁻¹, 0, by rw [zero_mul, add_zero, ← C_mul, inv_mul_cancel₀ hιb, C_1]⟩
  -- Bézout relation over `ℚ̄[t]`
  have hbez : ∃ (A B : KZ.Qbar[X][X]) (D : KZ.Qbar[X]), D ≠ 0 ∧ A * E + B * derivative E = C D := by
    obtain ⟨a, a', hab⟩ := hsepE
    obtain ⟨da, hda, ha⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors KZ.Qbar[X]) a
    obtain ⟨db, hdb, hdb'⟩ :=
      IsLocalization.integerNormalization_spec (nonZeroDivisors KZ.Qbar[X]) a'
    rw [← hι] at ha hdb'
    refine ⟨C db * IsLocalization.integerNormalization (nonZeroDivisors KZ.Qbar[X]) a,
      C da * IsLocalization.integerNormalization (nonZeroDivisors KZ.Qbar[X]) a', da * db,
      mul_ne_zero (nonZeroDivisors.ne_zero hda) (nonZeroDivisors.ne_zero hdb), ?_⟩
    apply hinjm
    simp only [Polynomial.map_add, Polynomial.map_mul, map_C, ha, hdb', ← derivative_map]
    rw [hsmul, hsmul, map_mul, C_mul]
    linear_combination (C (ι da) * C (ι db)) * hab
  -- the divisibility relation
  refine ⟨E, b', hE0, hb'0, hbez, n, C (b ^ n) * A0, hinjm ?_⟩
  simp only [Polynomial.map_mul, Polynomial.map_pow, map_C, hEb, hAb, hsmul, map_pow]
  rw [mul_pow, hAK]
  change C (ι b') * (C (ι b) ^ n * (PK * AK)) = PK * _
  ring

/-- **Squarefree reduction, both directions**: in addition, `c₂ P₀ = E A₂`, so the zeros of `E`
over points with `c₂(t) ≠ 0` are zeros of `P₀`. -/
theorem exists_sqfree' (P₀ : KZ.Qbar[X][X]) (hP₀ : P₀ ≠ 0) :
    ∃ (E : KZ.Qbar[X][X]) (c c₂ : KZ.Qbar[X]), E ≠ 0 ∧ c ≠ 0 ∧ c₂ ≠ 0 ∧
      (∃ (A B : KZ.Qbar[X][X]) (D : KZ.Qbar[X]), D ≠ 0 ∧ A * E + B * derivative E = C D) ∧
      (∃ (n : ℕ) (A : KZ.Qbar[X][X]), C c * E ^ n = P₀ * A) ∧
      ∃ A₂ : KZ.Qbar[X][X], C c₂ * P₀ = E * A₂ := by
  classical
  set K := RatFunc KZ.Qbar
  set ι := algebraMap KZ.Qbar[X] K with hι
  have hinj : Function.Injective ι := IsFractionRing.injective KZ.Qbar[X] K
  have hinjm : Function.Injective (Polynomial.map ι) := Polynomial.map_injective _ hinj
  set PK := P₀.map ι
  have hPK : PK ≠ 0 := fun h0 => hP₀ (hinjm (h0.trans (Polynomial.map_zero ι).symm))
  set EK := UniqueFactorizationMonoid.radical PK
  have hEK0 : EK ≠ 0 := UniqueFactorizationMonoid.radical_ne_zero
  have hsep : EK.Separable :=
    PerfectField.separable_iff_squarefree.2 UniqueFactorizationMonoid.squarefree_radical
  obtain ⟨n, AK, hAK⟩ := UniqueFactorizationMonoid.exists_dvd_radical_self_pow hPK
  obtain ⟨BK, hBK⟩ := UniqueFactorizationMonoid.radical_dvd_self (a := PK)
  obtain ⟨b, hb, hEb⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors KZ.Qbar[X]) EK
  obtain ⟨b', hb', hAb⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors KZ.Qbar[X]) AK
  obtain ⟨b'', hb'', hBb⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors KZ.Qbar[X]) BK
  rw [← hι] at hEb hAb hBb
  set E := IsLocalization.integerNormalization (nonZeroDivisors KZ.Qbar[X]) EK
  set A0 := IsLocalization.integerNormalization (nonZeroDivisors KZ.Qbar[X]) AK
  set B0 := IsLocalization.integerNormalization (nonZeroDivisors KZ.Qbar[X]) BK
  have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
  have hb'0 : b' ≠ 0 := nonZeroDivisors.ne_zero hb'
  have hb''0 : b'' ≠ 0 := nonZeroDivisors.ne_zero hb''
  have hιb : ι b ≠ 0 := fun h0 => hb0 (hinj (h0.trans (map_zero ι).symm))
  have hsmul : ∀ (c : KZ.Qbar[X]) (q : K[X]), c • q = C (ι c) * q := fun c q => by
    rw [Algebra.smul_def, Polynomial.algebraMap_apply]
  have hE0 : E ≠ 0 := fun h0 => hEK0 (IsFractionRing.integerNormalization_eq_zero_iff.1 h0)
  have hsepE : (E.map ι).Separable := by
    rw [hEb, hsmul]
    refine ((separable_C _).2 (Ne.isUnit hιb)).mul hsep ?_
    exact ⟨C (ι b)⁻¹, 0, by rw [zero_mul, add_zero, ← C_mul, inv_mul_cancel₀ hιb, C_1]⟩
  have hbez : ∃ (A B : KZ.Qbar[X][X]) (D : KZ.Qbar[X]), D ≠ 0 ∧ A * E + B * derivative E = C D := by
    obtain ⟨a, a', hab⟩ := hsepE
    obtain ⟨da, hda, ha⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors KZ.Qbar[X]) a
    obtain ⟨db, hdb, hdb'⟩ :=
      IsLocalization.integerNormalization_spec (nonZeroDivisors KZ.Qbar[X]) a'
    rw [← hι] at ha hdb'
    refine ⟨C db * IsLocalization.integerNormalization (nonZeroDivisors KZ.Qbar[X]) a,
      C da * IsLocalization.integerNormalization (nonZeroDivisors KZ.Qbar[X]) a', da * db,
      mul_ne_zero (nonZeroDivisors.ne_zero hda) (nonZeroDivisors.ne_zero hdb), ?_⟩
    apply hinjm
    simp only [Polynomial.map_add, Polynomial.map_mul, map_C, ha, hdb', ← derivative_map]
    rw [hsmul, hsmul, map_mul, C_mul]
    linear_combination (C (ι da) * C (ι db)) * hab
  refine ⟨E, b', b * b'', hE0, hb'0, mul_ne_zero hb0 hb''0, hbez,
    ⟨n, C (b ^ n) * A0, hinjm ?_⟩, B0, hinjm ?_⟩
  · simp only [Polynomial.map_mul, Polynomial.map_pow, map_C, hEb, hAb, hsmul, map_pow]
    rw [mul_pow, hAK]
    change C (ι b') * (C (ι b) ^ n * (PK * AK)) = PK * _
    ring
  · simp only [Polynomial.map_mul, map_C, hEb, hBb, hsmul, map_mul]
    change C (ι b) * C (ι b'') * PK = _
    rw [hBK]
    ring

/-- Zeros of `P₀` over points `t` with `c(t) ≠ 0` are zeros of `E`. -/
theorem bev_eq_zero_of_rel {P₀ E A : KZ.Qbar[X][X]} {c : KZ.Qbar[X]} {n : ℕ}
    (h : C c * E ^ n = P₀ * A) {z w : ℂ} (hP : bev P₀ z w = 0)
    (hc : c.eval₂ (algebraMap KZ.Qbar ℂ) z ≠ 0) : bev E z w = 0 := by
  have h' := congrArg (fun q => bev q z w) h
  simp only [bev_mul, bev_pow, bev_C, hP, zero_mul] at h'
  have h := h'
  exact pow_eq_zero_iff'.1 ((mul_eq_zero.1 h).resolve_left hc) |>.1

/-- A Bézout relation over `ℚ̄[t]` gives a cofinite regular locus of the image in `ℂ[t][x]`. -/
theorem finite_compl_regular_toC {E A B : KZ.Qbar[X][X]} {D : KZ.Qbar[X]} (hD : D ≠ 0)
    (h : A * E + B * derivative E = C D) : (Regular (toC E))ᶜ.Finite := by
  refine finite_compl_regular_of_bezout (A := toC A) (B := toC B)
    (D := D.map (algebraMap KZ.Qbar ℂ))
    ((Polynomial.map_ne_zero_iff (algebraMap KZ.Qbar ℂ).injective).2 hD) ?_
  have h' := congrArg toC h
  simpa only [toC, Polynomial.map_add, Polynomial.map_mul, map_C, derivative_map,
    Polynomial.coe_mapRingHom] using h'

/-! ## Reflection in the inner variable -/

/-- `reflW N P₀ = t^N P₀(1/t, x)` (coefficientwise reflection in `t`). -/
def reflW (N : ℕ) (P₀ : KZ.Qbar[X][X]) : KZ.Qbar[X][X] :=
  ∑ j ∈ P₀.support, monomial j (reflect N (P₀.coeff j))

/-- A bound for the `t`-degrees of the coefficients. -/
def degT (P₀ : KZ.Qbar[X][X]) : ℕ := P₀.support.sup fun j => (P₀.coeff j).natDegree

theorem natDegree_coeff_le_degT (P₀ : KZ.Qbar[X][X]) (j : ℕ) :
    (P₀.coeff j).natDegree ≤ degT P₀ := by
  by_cases hj : j ∈ P₀.support
  · exact Finset.le_sup (f := fun j => (P₀.coeff j).natDegree) hj
  · rw [notMem_support_iff.1 hj, natDegree_zero]; exact Nat.zero_le _

theorem coeff_reflW (N : ℕ) (P₀ : KZ.Qbar[X][X]) (j : ℕ) :
    (reflW N P₀).coeff j = reflect N (P₀.coeff j) := by
  classical
  simp only [reflW, finsetSum_coeff, coeff_monomial]
  rw [Finset.sum_eq_single j (fun i _ hij => ite_eq_right hij) (fun hj => by
    rw [ite_eq_left rfl, notMem_support_iff.1 hj, reflect_zero])]
  rw [ite_eq_left rfl]

theorem reflW_ne_zero {N : ℕ} {P₀ : KZ.Qbar[X][X]} (h : P₀ ≠ 0) : reflW N P₀ ≠ 0 := by
  intro h0
  apply h
  ext j : 1
  have := congrArg (fun q => q.coeff j) h0
  simp only [coeff_reflW, coeff_zero] at this
  rw [coeff_zero]
  exact (reflect_eq_zero_iff).1 this

theorem bev_reflW {N : ℕ} {P₀ : KZ.Qbar[X][X]} (hN : ∀ j, (P₀.coeff j).natDegree ≤ N) {z : ℂ}
    (hz : z ≠ 0) (w : ℂ) : bev (reflW N P₀) z w = z ^ N * bev P₀ z⁻¹ w := by
  have key : ∀ q : KZ.Qbar[X], q.natDegree ≤ N →
      (reflect N q).eval₂ (algebraMap KZ.Qbar ℂ) z = z ^ N * q.eval₂ (algebraMap KZ.Qbar ℂ) z⁻¹ := by
    intro q hq
    letI : Invertible z⁻¹ := invertibleOfNonzero (inv_ne_zero hz)
    have := eval₂_reflect_mul_pow (algebraMap KZ.Qbar ℂ) z⁻¹ N q hq
    rw [invOf_eq_inv, inv_inv] at this
    rw [← this, mul_comm, mul_assoc, ← mul_pow, inv_mul_cancel₀ hz, one_pow, mul_one]
  simp only [bev, reflW, eval₂_finsetSum, eval₂_monomial]
  rw [eval₂_eq_sum, Polynomial.sum_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [coe_eval₂RingHom]
  rw [key _ (hN j)]
  ring

end SemialgMoments.ArithVar.ArcPer
