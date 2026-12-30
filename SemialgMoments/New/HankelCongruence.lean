module

public import SemialgMoments.New.RationalRecurrence
public import SemialgMoments.New.BranchCandidate
public import SemialgMoments.PairThms
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Rationality passes through a congruence modulo `π𝒫`

This is the arithmetic engine behind survey Claim 11.4 (branch space), isolated from all
geometry.

* `eventualLinRec_of_congr` — **the Hankel congruence lemma.**  Let `y` be a sequence of algebraic
  numbers and `r` a sequence of complex numbers satisfying a linear recurrence (the Laurent
  coefficients of a rational function).  If `r m - y m ∈ π𝒫` for every `m`, then `y` satisfies a
  linear recurrence too.

  Proof.  The recurrence for `r` kills every Hankel-type minor of `r`.  Such a minor is a
  polynomial in the entries, the entries of `r` and `y` lie in `𝒫` and agree modulo the ideal
  `π𝒫`, so the corresponding minor of `y` lies in `ℚ̄ ∩ π𝒫`, which is `0` because `1/π ∉ 𝒫`
  (`eq_zero_of_piP`).  Vanishing of all these minors for `y` gives a recurrence
  (`exists_rec_of_minors`).

  The conclusion cannot be improved to `y = r`: by `Main.prop_1_5` every `c ∈ π𝒫` is the zeroth
  moment of a semialgebraic pair whose other moments vanish, so `r = (c, 0, 0, …)` and `y = 0`
  satisfy the hypotheses.
* `rational_of_eventualLinRec` — the converse of `RatRec.eventualLinRec_of_mul_eq`: a sequence
  with a linear recurrence has a rational generating function.
* `not_eventualLinRec_sqrt`, `not_eventualLinRec_mixed` — the coefficient sequences of
  `1/√(1-t)` and `1/(1-t) + 1/√(1-t)` satisfy no linear recurrence.
-/

open Problem26 Finset

@[expose] public section
noncomputable section

namespace SemialgMoments

namespace HankelCongr

open RatRec

/-- Determinants respect congruence modulo an ideal. -/
theorem det_sub_mem {R : Type*} [CommRing R] (I : Ideal R) {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) R) (h : ∀ i j, A i j - B i j ∈ I) : A.det - B.det ∈ I := by
  rw [← Ideal.Quotient.eq, RingHom.map_det, RingHom.map_det]
  congr 1
  ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply]
  exact Ideal.Quotient.eq.2 (h i j)

/-- If `A ≡ B` modulo `π𝒫` entrywise, `B` has algebraic entries and `det A = 0`, then
`det B = 0`.  This uses `1/π ∉ 𝒫`. -/
theorem det_eq_zero_of_congr {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ)
    (hB : ∀ i j, B i j ∈ KZ.Qbar) (h : ∀ i j, piP (A i j - B i j)) (hA : A.det = 0) :
    B.det = 0 := by
  have hBP : ∀ i j, B i j ∈ KZ.periodRing := fun i j => qbar_mem_periodRing (hB i j)
  have hAP : ∀ i j, A i j ∈ KZ.periodRing := fun i j => by
    obtain ⟨p, hp, hap⟩ := h i j
    have : A i j = B i j + Real.pi * p := by rw [← hap]; ring
    rw [this]; exact add_mem (hBP i j) (mul_mem KZ.pi_mem_periodRing hp)
  let A' : Matrix (Fin n) (Fin n) KZ.periodRing := fun i j => ⟨A i j, hAP i j⟩
  let B' : Matrix (Fin n) (Fin n) KZ.periodRing := fun i j => ⟨B i j, hBP i j⟩
  let π' : KZ.periodRing := ⟨Real.pi, KZ.pi_mem_periodRing⟩
  have hI : A'.det - B'.det ∈ Ideal.span {π'} := det_sub_mem _ A' B' fun i j => by
    obtain ⟨p, hp, hap⟩ := h i j
    rw [Ideal.mem_span_singleton']
    exact ⟨⟨p, hp⟩, Subtype.ext (by simp [A', B', π', hap, mul_comm])⟩
  have hA' : algebraMap KZ.periodRing ℂ A'.det = A.det := by
    rw [RingHom.map_det]; rfl
  have hB' : algebraMap KZ.periodRing ℂ B'.det = B.det := by
    rw [RingHom.map_det]; rfl
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.1 hI
  have hpi : piP B.det := by
    refine ⟨-(a : ℂ), neg_mem a.2, ?_⟩
    have h1 := congrArg (algebraMap KZ.periodRing ℂ) ha
    rw [map_sub, hA', hB', hA, map_mul] at h1
    have h2 : (algebraMap KZ.periodRing ℂ a) * (Real.pi : ℂ) = 0 - B.det := h1
    have h3 : algebraMap KZ.periodRing ℂ a = (a : ℂ) := rfl
    rw [h3] at h2
    linear_combination h2
  have hQ : B.det ∈ KZ.Qbar := by
    let B'' : Matrix (Fin n) (Fin n) KZ.Qbar := fun i j => ⟨B i j, hB i j⟩
    have : algebraMap KZ.Qbar ℂ B''.det = B.det := by
      rw [RingHom.map_det]; rfl
    rw [← this]
    exact (B''.det).2
  exact eq_zero_of_piP hQ hpi

/-- A family of vectors `v m ∈ ℂ^{d+1}` all of whose `(d+1) × (d+1)` minors vanish lies in a
hyperplane. -/
theorem exists_rec_of_minors {d : ℕ} (v : ℕ → Fin (d + 1) → ℂ)
    (h : ∀ col : Fin (d + 1) → ℕ, (Matrix.of fun i j => v (col j) i).det = 0) :
    ∃ q : Fin (d + 1) → ℂ, q ≠ 0 ∧ ∀ m, ∑ i, q i * v m i = 0 := by
  classical
  by_contra hcon
  push Not at hcon
  have hspan : Submodule.span ℂ (Set.range v) = ⊤ := by
    by_contra hne
    obtain ⟨f, hf0, hf⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hne)
    let q : Fin (d + 1) → ℂ := fun i => f fun j => if i = j then 1 else 0
    have hfq : ∀ x, f x = ∑ i, q i * x i := fun x => by
      rw [LinearMap.pi_apply_eq_sum_univ f x]
      exact Finset.sum_congr rfl fun i _ => by simp [q, mul_comm]
    have hq : q ≠ 0 := by
      intro h0
      apply hf0
      refine LinearMap.ext fun x => ?_
      rw [hfq]
      simp [h0]
    obtain ⟨m, hm⟩ := hcon q hq
    exact hm (by rw [← hfq]; exact hf (Submodule.subset_span ⟨m, rfl⟩))
  obtain ⟨b, hbsub, hbspan, hbli⟩ := exists_linearIndependent ℂ (Set.range v)
  have hbtop : ⊤ ≤ Submodule.span ℂ (Set.range (Subtype.val : b → Fin (d + 1) → ℂ)) := by
    rw [Subtype.range_coe, hbspan, hspan]
  let B := Module.Basis.mk hbli hbtop
  have hcard : Nat.card b = d + 1 := by
    rw [← Module.finrank_eq_nat_card_basis B, Module.finrank_fin_fun]
  have : Finite b := Nat.finite_of_card_ne_zero (by omega)
  let _ : Fintype b := Fintype.ofFinite b
  have hcard' : Fintype.card b = d + 1 := by rw [← Nat.card_eq_fintype_card, hcard]
  let e : Fin (d + 1) ≃ b := (Fintype.equivFinOfCardEq hcard').symm
  choose col hcol using fun j => hbsub (e j).2
  have hli : LinearIndependent ℂ (Matrix.of fun i j => v (col j) i).col := by
    have h1 : (Matrix.of fun i j => v (col j) i).col = fun j => ((e j : b) : Fin (d + 1) → ℂ) := by
      ext j i
      simp [Matrix.col, hcol]
    rw [h1]
    exact hbli.comp e e.injective
  have hu := (Matrix.isUnit_iff_isUnit_det _).1 (Matrix.linearIndependent_cols_iff_isUnit.1 hli)
  rw [h col] at hu
  exact not_isUnit_zero hu

/-- **The Hankel congruence lemma.**  A sequence of algebraic numbers which is congruent modulo
`π𝒫` to a sequence with a linear recurrence has a linear recurrence itself. -/
theorem eventualLinRec_of_congr {y r : ℕ → ℂ} (hy : ∀ m, y m ∈ KZ.Qbar)
    (hr : EventualLinRec r) (h : ∀ m, piP (r m - y m)) : EventualLinRec y := by
  obtain ⟨d, q, ⟨i₀, hi₀, hq⟩, N, hdN, hrec⟩ := eventualLinRec_range hr
  have hminor : ∀ col : Fin (d + 1) → ℕ,
      (Matrix.of fun (i j : Fin (d + 1)) => y (col j + N - i)).det = 0 := by
    intro col
    refine det_eq_zero_of_congr (Matrix.of fun (i j : Fin (d + 1)) => r (col j + N - i)) _
      (fun i j => hy _) (fun i j => h _) ?_
    rw [← Matrix.exists_vecMul_eq_zero_iff]
    refine ⟨fun i => q i, ?_, ?_⟩
    · intro h0
      exact hq (by simpa using congrFun h0 ⟨i₀, by omega⟩)
    · ext j
      simp only [Matrix.vecMul, dotProduct, Matrix.of_apply, Pi.zero_apply]
      rw [Fin.sum_univ_eq_sum_range (fun i => q i * r (col j + N - i)) (d + 1)]
      exact hrec _ (by omega)
  obtain ⟨q', hq', hrec'⟩ :=
    exists_rec_of_minors (fun m (i : Fin (d + 1)) => y (m + N - i)) hminor
  obtain ⟨i₁, hi₁⟩ : ∃ i, q' i ≠ 0 := by
    by_contra hc
    exact hq' (funext fun i => by_contra fun hi => hc ⟨i, hi⟩)
  refine eventualLinRec_of_range (d := d) (N := N)
    (q := fun i => if hi : i < d + 1 then q' ⟨i, hi⟩ else 0) (i₀ := i₁) (by omega)
    (by simp only [i₁.2, ↓reduceDIte]; exact hi₁) hdN fun n hn => ?_
  have h1 := hrec' (n - N)
  rw [← Fin.sum_univ_eq_sum_range
    (fun i => (if hi : i < d + 1 then q' ⟨i, hi⟩ else 0) * y (n - i)) (d + 1), ← h1]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [i.2, ↓reduceDIte, Nat.sub_add_cancel hn]

/-- A sequence with a linear recurrence has a rational generating function. -/
theorem rational_of_eventualLinRec {c : ℕ → ℂ} (h : EventualLinRec c) :
    ∃ p q : Polynomial ℂ, q ≠ 0 ∧ (q : PowerSeries ℂ) * PowerSeries.mk c = p := by
  obtain ⟨Q, hQ, N, hN⟩ := h
  refine ⟨((Q : PowerSeries ℂ) * PowerSeries.mk c).trunc N, Q, hQ, ?_⟩
  ext n
  rw [Polynomial.coeff_coe, PowerSeries.coeff_trunc]
  split_ifs with hn
  · rfl
  · rw [PowerSeries.coeff_mul]
    rw [← hN n (not_lt.1 hn)]
    exact Finset.sum_congr rfl fun p _ => by rw [Polynomial.coeff_coe, PowerSeries.coeff_mk]

/-- The coefficients `C(2m,m)/4^m` of `1/√(1-t)` satisfy no linear recurrence. -/
theorem not_eventualLinRec_sqrt : ¬ EventualLinRec BranchCandidate.sqrtCoeff := fun h =>
  BranchCandidate.sqrt_not_rational (rational_of_eventualLinRec h)

/-- The coefficients `1 + C(2m,m)/4^m` of `1/(1-t) + 1/√(1-t)` satisfy no linear recurrence. -/
theorem not_eventualLinRec_mixed : ¬ EventualLinRec BranchCandidate.mixedCoeff := fun h =>
  BranchCandidate.mixed_not_rational (rational_of_eventualLinRec h)

end HankelCongr

end SemialgMoments

end
end

#print axioms SemialgMoments.HankelCongr.eventualLinRec_of_congr
#print axioms SemialgMoments.HankelCongr.rational_of_eventualLinRec
#print axioms SemialgMoments.HankelCongr.not_eventualLinRec_mixed
