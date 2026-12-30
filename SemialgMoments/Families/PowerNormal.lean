module

public import Mathlib.RingTheory.MvPowerSeries.Trunc
public import Mathlib.RingTheory.MvPowerSeries.Order
public import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.UniqueFactorizationDomain.Basic
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.Polynomial.RationalRoot

/-!
# Power series over a field are integrally closed

**`PowerNormal.isIntegrallyClosed`**: `MvPowerSeries σ k` (σ finite, k a field) is an integrally
closed domain. Proof through initial forms: the associated graded ring is `k[X]`, which is normal,
so for `x = a/b` integral one approximates `a` by multiples of `b` to every order, and concludes by
completeness.
-/

@[expose] public section
noncomputable section

open MvPowerSeries Finsupp

namespace PowerNormal

variable {σ k : Type*} [Fintype σ] [Field k]

local notation "A" => MvPowerSeries σ k

/-- The order as a natural number. -/
def ordN (f : A) : ℕ := f.order.toNat

theorem ordN_spec {f : A} (hf : f ≠ 0) : (ordN f : ℕ∞) = f.order :=
  (ne_zero_iff_order_finite.1 hf)

theorem coeff_eq_zero_of_lt_ordN {f : A} (hf : f ≠ 0) {d : σ →₀ ℕ} (hd : d.degree < ordN f) :
    coeff d f = 0 :=
  coeff_of_lt_order (by rw [← ordN_spec hf]; exact_mod_cast hd)

theorem ordN_le {f : A} {d : σ →₀ ℕ} (hd : coeff d f ≠ 0) : ordN f ≤ d.degree := by
  have hf : f ≠ 0 := fun h => hd (by simp [h])
  have := order_le hd
  rw [← ordN_spec hf] at this
  exact_mod_cast this

theorem exists_coeff_ordN {f : A} (hf : f ≠ 0) : ∃ d, coeff d f ≠ 0 ∧ d.degree = ordN f := by
  obtain ⟨d, hd, hdeg⟩ := exists_coeff_ne_zero_and_order (ne_zero_iff_order_finite.1 hf)
  exact ⟨d, hd, by rw [ordN, ← hdeg]; rfl⟩

/-- The initial form. -/
def ini (f : A) : MvPolynomial σ k :=
  MvPolynomial.homogeneousComponent (ordN f) (truncTotal (ordN f + 1) f)

theorem coeff_ini (f : A) (d : σ →₀ ℕ) :
    (ini f).coeff d = if d.degree = ordN f then coeff d f else 0 := by
  rw [ini, MvPolynomial.coeff_homogeneousComponent]
  split_ifs with h
  · rw [coeff_truncTotal]; omega
  · rfl

theorem ini_ne_zero {f : A} (hf : f ≠ 0) : ini f ≠ 0 := by
  obtain ⟨d, hd, hdeg⟩ := exists_coeff_ordN hf
  intro h
  have := coeff_ini f d
  rw [h, MvPolynomial.coeff_zero, ite_eq_left hdeg] at this
  exact hd this.symm

/-- Coefficients of a product in the critical degree are those of the product of initial forms. -/
theorem coeff_mul_crit {f g : A} (hf : f ≠ 0) (hg : g ≠ 0) (d : σ →₀ ℕ)
    (hd : d.degree = ordN f + ordN g) : coeff d (f * g) = (ini f * ini g).coeff d := by
  classical
  rw [coeff_mul, MvPolynomial.coeff_mul]
  refine Finset.sum_congr rfl (fun x hx => ?_)
  rw [Finset.mem_antidiagonal] at hx
  have hdeg : x.1.degree + x.2.degree = d.degree := by rw [← map_add, hx]
  rw [coeff_ini, coeff_ini]
  rcases lt_trichotomy x.1.degree (ordN f) with h1 | h1 | h1
  · rw [coeff_eq_zero_of_lt_ordN hf h1, ite_eq_right h1.ne, zero_mul, zero_mul]
  · rw [ite_eq_left h1, ite_eq_left (by omega)]
  · have h2 : x.2.degree < ordN g := by omega
    rw [coeff_eq_zero_of_lt_ordN hg h2, ite_eq_right h2.ne, mul_zero, mul_zero]

theorem coeff_mul_low {f g : A} (hf : f ≠ 0) (hg : g ≠ 0) (d : σ →₀ ℕ)
    (hd : d.degree < ordN f + ordN g) : coeff d (f * g) = 0 := by
  classical
  rw [coeff_mul]
  refine Finset.sum_eq_zero (fun x hx => ?_)
  rw [Finset.mem_antidiagonal] at hx
  have hdeg : x.1.degree + x.2.degree = d.degree := by rw [← map_add, hx]
  by_cases h1 : x.1.degree < ordN f
  · rw [coeff_eq_zero_of_lt_ordN hf h1, zero_mul]
  · rw [coeff_eq_zero_of_lt_ordN hg (by omega), mul_zero]

theorem ordN_mul {f g : A} (hf : f ≠ 0) (hg : g ≠ 0) : ordN (f * g) = ordN f + ordN g := by
  classical
  have hfg : f * g ≠ 0 := mul_ne_zero hf hg
  apply le_antisymm
  · -- a nonzero coefficient of `ini f * ini g`, necessarily in degree `ordN f + ordN g`
    obtain ⟨d, hd⟩ := MvPolynomial.ne_zero_iff.1 (mul_ne_zero (ini_ne_zero hf) (ini_ne_zero hg))
    have hdeg : d.degree = ordN f + ordN g := by
      by_contra hne
      apply hd
      rw [MvPolynomial.coeff_mul]
      refine Finset.sum_eq_zero (fun x hx => ?_)
      rw [Finset.mem_antidiagonal] at hx
      have hdeg' : x.1.degree + x.2.degree = d.degree := by rw [← map_add, hx]
      rw [coeff_ini, coeff_ini]
      split_ifs with h1 h2 <;> first | omega | simp
    rw [← hdeg]
    exact ordN_le (by rw [coeff_mul_crit hf hg d hdeg]; exact hd)
  · obtain ⟨d, hd, hdeg⟩ := exists_coeff_ordN hfg
    by_contra hlt
    exact hd (coeff_mul_low hf hg d (by omega))

theorem ini_mul {f g : A} (hf : f ≠ 0) (hg : g ≠ 0) : ini (f * g) = ini f * ini g := by
  classical
  ext d
  rw [coeff_ini, ordN_mul hf hg]
  split_ifs with h
  · exact coeff_mul_crit hf hg d h
  · rw [MvPolynomial.coeff_mul]
    refine (Finset.sum_eq_zero (fun x hx => ?_)).symm
    rw [Finset.mem_antidiagonal] at hx
    have hdeg' : x.1.degree + x.2.degree = d.degree := by rw [← map_add, hx]
    rw [coeff_ini, coeff_ini]
    split_ifs with h1 h2 <;> first | omega | simp

theorem ordN_one : ordN (1 : A) = 0 := by
  have := ordN_le (f := (1 : A)) (d := 0) (by simp)
  simpa using this

theorem ini_one : ini (1 : A) = 1 := by
  classical
  ext d
  rw [coeff_ini, ordN_one, MvPolynomial.coeff_one, coeff_one]
  by_cases hd : d = 0
  · subst hd; simp
  · rw [ite_eq_right hd, ite_eq_right (Ne.symm hd)]
    split_ifs with h
    · exact absurd ((degree_eq_zero_iff d).1 h) hd
    · rfl

theorem ini_pow {f : A} (hf : f ≠ 0) (n : ℕ) : ini (f ^ n) = ini f ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, ini_one]
  | succ n ih => rw [pow_succ, ini_mul (pow_ne_zero _ hf) hf, ih, pow_succ]

/-- **Initial forms of an almost-integral fraction divide.** -/
theorem ini_dvd {a b c : A} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (h : ∀ n : ℕ, ∃ e : A, c * a ^ n = b ^ n * e) : ini b ∣ ini a := by
  classical
  let P := MvPolynomial σ k
  let F := FractionRing P
  have hbF : algebraMap P F (ini b) ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero (ini_ne_zero hb))
  have hcF : algebraMap P F (ini c) ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero (ini_ne_zero hc))
  set z : F := algebraMap P F (ini a) / algebraMap P F (ini b)
  have hz : ∀ n : ℕ, z ^ n ∈ Submodule.span P {(algebraMap P F (ini c))⁻¹} := by
    intro n
    obtain ⟨e, he⟩ := h n
    have he0 : e ≠ 0 := by
      rintro rfl; rw [mul_zero] at he; exact mul_ne_zero hc (pow_ne_zero _ ha) he
    have hi := congrArg ini he
    rw [ini_mul hc (pow_ne_zero _ ha), ini_mul (pow_ne_zero _ hb) he0, ini_pow ha, ini_pow hb] at hi
    rw [Submodule.mem_span_singleton]
    refine ⟨ini e, ?_⟩
    have key := congrArg (algebraMap P F) hi
    simp only [map_mul, map_pow] at key
    simp only [z]
    rw [Algebra.smul_def, div_pow, eq_div_iff (pow_ne_zero _ hbF)]
    apply mul_left_cancel₀ hcF
    rw [show algebraMap P F (ini c) * (algebraMap P F (ini e) * (algebraMap P F (ini c))⁻¹ *
        algebraMap P F (ini b) ^ n) = algebraMap P F (ini b) ^ n * algebraMap P F (ini e) *
        (algebraMap P F (ini c) * (algebraMap P F (ini c))⁻¹) by ring, mul_inv_cancel₀ hcF, mul_one,
      ← key]
  let N : Submodule P F := Submodule.span P (Set.range (fun n : ℕ => z ^ n))
  have hNle : N ≤ Submodule.span P {(algebraMap P F (ini c))⁻¹} :=
    Submodule.span_le.2 (by rintro _ ⟨n, rfl⟩; exact hz n)
  have hNfg : N.FG := Submodule.FG.of_le (Submodule.fg_span_singleton _) hNle
  have hN0 : N ≠ ⊥ := by
    intro h0
    have : z ^ 0 ∈ N := Submodule.subset_span ⟨0, rfl⟩
    rw [h0, Submodule.mem_bot, pow_zero] at this
    exact one_ne_zero this
  have hint : IsIntegral P z := by
    refine isIntegral_of_smul_mem_submodule N hN0 hNfg z (fun n hn => ?_)
    refine Submodule.span_induction (p := fun y _ => z • y ∈ N) ?_ ?_ ?_ ?_ hn
    · rintro _ ⟨m, rfl⟩
      exact Submodule.subset_span ⟨m + 1, by simp [pow_succ, smul_eq_mul, mul_comm]⟩
    · simp
    · intro x y _ _ hx hy; rw [smul_add]; exact N.add_mem hx hy
    · intro r x _ hx; rw [smul_comm]; exact N.smul_mem r hx
  haveI : IsIntegrallyClosed P := UniqueFactorizationMonoid.instIsIntegrallyClosed
  obtain ⟨q, hq⟩ := IsIntegrallyClosed.isIntegral_iff.1 hint
  refine ⟨q, IsFractionRing.injective P F ?_⟩
  rw [map_mul, hq]
  simp only [z]
  rw [mul_div_cancel₀ _ hbF]

/-- Agreement of `a` with `b * s` below degree `N`. -/
def Approx (a b s : A) (N : ℕ) : Prop := ∀ d : σ →₀ ℕ, d.degree < N → coeff d (a - b * s) = 0

/-- **Improvement step.** -/
theorem step {a' b : A} (ha : a' ≠ 0) (hb : b ≠ 0) (hdvd : ini b ∣ ini a') :
    ∃ q : A, ∀ d : σ →₀ ℕ, d.degree ≤ ordN a' → coeff d (a' - b * q) = 0 := by
  classical
  obtain ⟨q, hq⟩ := hdvd
  set N := ordN a'
  set ob := ordN b
  refine ⟨(MvPolynomial.homogeneousComponent (N - ob) q : MvPolynomial σ k), fun d hd => ?_⟩
  rw [map_sub, coeff_mul, sub_eq_zero]
  have hq0 : ∀ x : σ →₀ ℕ, coeff x ((MvPolynomial.homogeneousComponent (N - ob) q :
      MvPolynomial σ k) : A) = if x.degree = N - ob then q.coeff x else 0 := by
    intro x; rw [MvPolynomial.coeff_coe, MvPolynomial.coeff_homogeneousComponent]
  rcases lt_or_eq_of_le hd with hlt | heq
  · rw [coeff_eq_zero_of_lt_ordN ha hlt]
    refine (Finset.sum_eq_zero (fun x hx => ?_)).symm
    rw [Finset.mem_antidiagonal] at hx
    have hdeg : x.1.degree + x.2.degree = d.degree := by rw [← map_add, hx]
    rw [hq0]
    split_ifs with h2
    · rw [coeff_eq_zero_of_lt_ordN hb (by omega), zero_mul]
    · rw [mul_zero]
  · have hc : coeff d a' = (ini b * q).coeff d := by
      rw [← hq, coeff_ini, ite_eq_left heq]
    rw [hc, MvPolynomial.coeff_mul]
    refine Finset.sum_congr rfl (fun x hx => ?_)
    rw [Finset.mem_antidiagonal] at hx
    have hdeg : x.1.degree + x.2.degree = d.degree := by rw [← map_add, hx]
    rw [coeff_ini, hq0]
    rcases lt_trichotomy x.1.degree ob with h1 | h1 | h1
    · rw [ite_eq_right h1.ne, coeff_eq_zero_of_lt_ordN hb h1, zero_mul, zero_mul]
    · rw [ite_eq_left h1, ite_eq_left (by omega)]
    · rw [ite_eq_right h1.ne', ite_eq_right (by omega), zero_mul, mul_zero]

/-- Approximation to every order. -/
theorem approx_all {a b c : A} (hb : b ≠ 0) (hc : c ≠ 0)
    (h : ∀ s : A, ∀ n : ℕ, ∃ e : A, c * (a - b * s) ^ n = b ^ n * e) :
    ∀ N : ℕ, ∃ s : A, Approx a b s N := by
  intro N
  induction N with
  | zero => exact ⟨0, fun d hd => absurd hd (Nat.not_lt_zero _)⟩
  | succ N ih =>
    obtain ⟨s, hs⟩ := ih
    by_cases h0 : a - b * s = 0
    · exact ⟨s, fun d _ => by rw [h0, coeff_zero]⟩
    · have hN : N ≤ ordN (a - b * s) := by
        by_contra hlt
        push Not at hlt
        obtain ⟨d, hd, hdeg⟩ := exists_coeff_ordN h0
        exact hd (hs d (by omega))
      obtain ⟨q, hq⟩ := step h0 hb (ini_dvd h0 hb hc (h s))
      refine ⟨s + q, fun d hd => ?_⟩
      have := hq d (by omega)
      rw [mul_add, ← sub_sub]; exact this

/-- If `b * t` vanishes below degree `L` then `t` vanishes below degree `L - ordN b`. -/
theorem coeff_eq_zero_of_mul {b t : A} (hb : b ≠ 0) {L : ℕ}
    (h : ∀ d : σ →₀ ℕ, d.degree < L → coeff d (b * t) = 0) (e : σ →₀ ℕ)
    (he : e.degree + ordN b < L) : coeff e t = 0 := by
  by_contra hne
  have ht : t ≠ 0 := fun h0 => hne (by rw [h0, coeff_zero])
  obtain ⟨d, hd, hdeg⟩ := exists_coeff_ordN (mul_ne_zero hb ht)
  rw [ordN_mul hb ht] at hdeg
  have := ordN_le hne
  exact hd (h d (by omega))

/-- **Completeness.** -/
theorem dvd_of_approx {a b : A} (hb : b ≠ 0) (h : ∀ N : ℕ, ∃ s : A, Approx a b s N) : b ∣ a := by
  classical
  choose s hs using h
  set o := ordN b
  -- stabilisation of coefficients
  have hstab : ∀ e : σ →₀ ℕ, ∀ M, e.degree + o < M → coeff e (s M) = coeff e (s (e.degree + o + 1)) := by
    intro e M hM
    rw [← sub_eq_zero, ← map_sub]
    refine coeff_eq_zero_of_mul hb (L := min M (e.degree + o + 1)) (fun d hd => ?_) e (by omega)
    have h1 := hs M d (by omega)
    have h2 := hs (e.degree + o + 1) d (by omega)
    rw [mul_sub]
    rw [map_sub] at h1 h2 ⊢
    linear_combination h2 - h1
  let t : A := fun e => coeff e (s (e.degree + o + 1))
  have ht : ∀ e, coeff e t = coeff e (s (e.degree + o + 1)) := fun e => rfl
  refine ⟨t, ?_⟩
  ext d
  have hd := hs (d.degree + o + 1) d (by omega)
  rw [map_sub, sub_eq_zero] at hd
  rw [hd, coeff_mul, coeff_mul]
  refine Finset.sum_congr rfl (fun x hx => ?_)
  rw [Finset.mem_antidiagonal] at hx
  have hdeg : x.1.degree + x.2.degree = d.degree := by rw [← map_add, hx]
  rw [ht, hstab x.2 (d.degree + o + 1) (by omega)]

/-- **`k⟦X_σ⟧` is integrally closed.** -/
theorem isIntegrallyClosed : IsIntegrallyClosed A := by
  classical
  let K := FractionRing A
  rw [isIntegrallyClosed_iff K]
  intro x hx
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (MvPowerSeries σ k) x
  have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
  have hbK : algebraMap A K b ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb
  set x := algebraMap A K a / algebraMap A K b with hxdef
  -- a common denominator for `A[x]`
  obtain ⟨gens, hgens⟩ := hx.fg_adjoin_singleton
  obtain ⟨c, hc⟩ := IsLocalization.exist_integer_multiples_of_finset (nonZeroDivisors A) gens
  have hcint : ∀ y ∈ Algebra.adjoin A {x}, IsLocalization.IsInteger A ((c : A) • y) := by
    intro y hy
    have hy' : y ∈ Submodule.span A (gens : Set K) := by rw [hgens]; exact hy
    refine Submodule.span_induction (p := fun y _ => IsLocalization.IsInteger A ((c : A) • y))
      (fun g hg => hc g hg) ?_ ?_ ?_ hy'
    · simp [IsLocalization.isInteger_zero]
    · intro y z _ _ hy hz; rw [smul_add]; exact IsLocalization.isInteger_add hy hz
    · intro r y _ hy; rw [smul_comm]; exact IsLocalization.isInteger_smul hy
  have hc0 : (c : A) ≠ 0 := nonZeroDivisors.ne_zero c.2
  have key : ∀ s : A, ∀ n : ℕ, ∃ e : A, (c : A) * (a - b * s) ^ n = b ^ n * e := by
    intro s n
    have hmem : (x - algebraMap A K s) ^ n ∈ Algebra.adjoin A {x} :=
      pow_mem (sub_mem (Algebra.self_mem_adjoin_singleton A x) (Subalgebra.algebraMap_mem _ s)) n
    obtain ⟨e, he⟩ := hcint _ hmem
    refine ⟨e, IsFractionRing.injective A K ?_⟩
    rw [Algebra.smul_def] at he
    have hx' : x - algebraMap A K s = algebraMap A K (a - b * s) / algebraMap A K b := by
      rw [hxdef, map_sub, map_mul, eq_div_iff hbK, sub_mul, div_mul_cancel₀ _ hbK]; ring
    rw [hx', div_pow] at he
    have hBn : (algebraMap A K b) ^ n ≠ 0 := pow_ne_zero _ hbK
    have h2 : algebraMap A K e * (algebraMap A K b) ^ n =
        algebraMap A K (c : A) * (algebraMap A K (a - b * s)) ^ n := by
      rw [he, mul_div_assoc', div_mul_cancel₀ _ hBn]
    simp only [map_mul, map_pow]
    rw [← h2, mul_comm]
  obtain ⟨t, ht⟩ := dvd_of_approx hb0 (approx_all hb0 hc0 key)
  refine ⟨t, ?_⟩
  rw [hxdef, ht, map_mul, mul_div_cancel_left₀ _ hbK]

end PowerNormal
