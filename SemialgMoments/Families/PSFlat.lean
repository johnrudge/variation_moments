module

public import Mathlib.RingTheory.MvPowerSeries.Equiv
public import Mathlib.RingTheory.MvPowerSeries.Derivative
public import Mathlib.RingTheory.AdicCompletion.AsTensorProduct
public import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
public import Mathlib.RingTheory.Ideal.GoingDown
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

/-!
# Polynomials inside power series

* `PSFlat.flat`: `k⟦X⟧` is flat over `k[X]` (it is the adic completion).
* `PSFlat.height_comap_le`: primes of `k⟦X⟧` contract to primes of no bigger height (going-down).
* `PSFlat.not_mul_mem_sq`: if a prime `Q` of `k⟦X⟧` contracts to `(g)` (char 0), then `s g ∉ Q²`
  for `s ∉ Q`; i.e. `g` is a uniformiser at `Q` (proof by partial derivatives).
-/

@[expose] public section
noncomputable section

open MvPolynomial

namespace PSFlat

variable {σ k : Type*} [Fintype σ] [Field k]

instance : Algebra (MvPolynomial σ k) (MvPowerSeries σ k) := inferInstance

theorem flat : Module.Flat (MvPolynomial σ k) (MvPowerSeries σ k) :=
  Module.Flat.of_linearEquiv (MvPowerSeries.toAdicCompletionAlgEquiv σ k).toLinearEquiv

theorem height_comap_le (Q : Ideal (MvPowerSeries σ k)) [Q.IsPrime] :
    (Q.comap (algebraMap (MvPolynomial σ k) (MvPowerSeries σ k))).height ≤ Q.height := by
  haveI := flat (σ := σ) (k := k)
  set p := Q.comap (algebraMap (MvPolynomial σ k) (MvPowerSeries σ k))
  haveI : Q.LiesOver p := ⟨rfl⟩
  rw [Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown p Q]
  exact le_self_add

/-- Partial derivatives lower the total degree. -/
theorem totalDegree_pderiv_lt {g : MvPolynomial σ k} (i : σ) (h : pderiv i g ≠ 0) :
    (pderiv i g).totalDegree < g.totalDegree := by
  classical
  have key : ∀ m ∈ (pderiv i g).support, (m.sum fun _ e => e) + 1 ≤ g.totalDegree := by
    intro m hm
    have hc : g.coeff (m + Finsupp.single i 1) ≠ 0 := by
      intro h0; apply (mem_support_iff.1 hm); rw [coeff_pderiv, h0, zero_mul]
    have := le_totalDegree (mem_support_iff.2 hc)
    have e : ((m + Finsupp.single i 1).sum fun _ e => e) = (m.sum fun _ e => e) + 1 := by
      rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl]
    omega
  obtain ⟨m, hm⟩ : (pderiv i g).support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]; intro he; exact h (support_eq_empty.1 he)
  have h1 := key m hm
  have h2 : (pderiv i g).totalDegree ≤ g.totalDegree - 1 :=
    Finset.sup_le (fun m' hm' => by have := key m' hm'; omega)
  omega

theorem pderiv_eq_zero_of_dvd {g : MvPolynomial σ k} (hg : g ≠ 0) (i : σ) (h : g ∣ pderiv i g) :
    pderiv i g = 0 := by
  by_contra hne
  obtain ⟨t, ht⟩ := h
  have ht0 : t ≠ 0 := by rintro rfl; rw [mul_zero] at ht; exact hne ht
  have h1 := totalDegree_pderiv_lt i hne
  rw [ht, totalDegree_mul_of_isDomain hg ht0] at h1
  omega

theorem eq_C_of_pderiv_eq_zero [CharZero k] {g : MvPolynomial σ k} (h : ∀ i, pderiv i g = 0) :
    g = C (g.coeff 0) := by
  classical
  ext m
  rw [coeff_C]
  split_ifs with hm
  · rw [hm]
  · obtain ⟨i, hi⟩ : ∃ i, m i ≠ 0 := by
      by_contra hall; push Not at hall; exact hm (Finsupp.ext hall).symm
    have := congrArg (fun p => p.coeff (m - Finsupp.single i 1)) (h i)
    simp only [coeff_pderiv] at this
    rw [show (0 : MvPolynomial σ k).coeff (m - Finsupp.single i 1) = 0 from rfl] at this
    have hm' : m - Finsupp.single i 1 + Finsupp.single i 1 = m := by
      ext j; by_cases hj : j = i
      · subst hj; simp; omega
      · simp [Ne.symm hj]
    rw [hm'] at this
    rcases mul_eq_zero.1 this with h0 | h0
    · exact h0
    · exfalso; exact (Nat.cast_add_one_ne_zero _) h0

/-- A derivation maps `Q²` into `Q`. -/
theorem deriv_sq_mem {R : Type*} [CommRing R] [Algebra k R] (D : Derivation k R R) (Q : Ideal R) {x : R}
    (hx : x ∈ Q ^ 2) : D x ∈ Q := by
  rw [pow_two] at hx
  refine Submodule.mul_induction_on hx (fun a ha b hb => ?_) (fun x y hx hy => ?_)
  · rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact Q.add_mem (Q.mul_mem_right _ ha) (Q.mul_mem_right _ hb)
  · rw [map_add]; exact Q.add_mem hx hy

/-- **`g` is a uniformiser at `Q`.** -/
theorem not_mul_mem_sq [CharZero k] {Q : Ideal (MvPowerSeries σ k)} [Q.IsPrime]
    {g : MvPolynomial σ k}
    (hg : Q.comap (algebraMap (MvPolynomial σ k) (MvPowerSeries σ k)) = Ideal.span {g})
    (hgu : ¬ IsUnit g) (hg0 : g ≠ 0) {s : MvPowerSeries σ k} (hs : s ∉ Q) :
    s * (g : MvPowerSeries σ k) ∉ Q ^ 2 := by
  intro hmem
  have hgQ : (g : MvPowerSeries σ k) ∈ Q := by
    have : g ∈ Q.comap (algebraMap (MvPolynomial σ k) (MvPowerSeries σ k)) := by
      rw [hg]; exact Ideal.mem_span_singleton_self g
    exact this
  have hall : ∀ i, pderiv i g = 0 := by
    intro i
    have hD := deriv_sq_mem (MvPowerSeries.pderiv i) Q hmem
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul] at hD
    have h2 : s * MvPowerSeries.pderiv i (g : MvPowerSeries σ k) ∈ Q := by
      have := Q.sub_mem hD (Q.mul_mem_left (MvPowerSeries.pderiv i s) hgQ)
      convert this using 1; ring
    have h3 : (MvPolynomial.pderiv i g : MvPowerSeries σ k) ∈ Q := by
      rw [← MvPowerSeries.pderiv_coe]
      exact (Ideal.IsPrime.mem_or_mem ‹_› h2).resolve_left hs
    have h4 : MvPolynomial.pderiv i g ∈ Ideal.span {g} := by rw [← hg]; exact h3
    exact pderiv_eq_zero_of_dvd hg0 i (Ideal.mem_span_singleton.1 h4)
  apply hgu
  rw [eq_C_of_pderiv_eq_zero hall] at hg0 ⊢
  exact (C_ne_zero.1 hg0 |> isUnit_iff_ne_zero.2).map C

end PSFlat
