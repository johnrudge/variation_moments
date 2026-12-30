module

public import SemialgMoments.New.ConformalTwo

/-!
# `thm:conformal`(1) in full, from the witness case of `thm:disc`

`conformal_one` (`ConformalTwo.lean`) proves `δ ≤ δ_hol`, `2 ≤ δ_hol ≤ ⌈2√n⌉ - 1`.  The remaining
bound `2 ≤ δ(P𝔻)` excludes witnesses `αz + βz̄ + γ` with `αβ ≠ 0`; the manuscript does this with part
(4), i.e. with Theorem `thm:disc`.  Here `DiscHyp` is the witness case of Theorem `thm:disc`, in the
coordinates `z = x + iy`, `w = x - iy` (equation `eq:circ`: `g_d(1, ±i)` is `2^d` times the
coefficient of `w^d`, resp. `z^d`), and `two_le_delta_img` derives `2 ≤ δ(P𝔻)` from it.
-/

@[expose] public section
noncomputable section

namespace SemialgMoments
namespace Conformal

open MeasureTheory Metric Polynomial

/-- A polynomial in `(z, w)` evaluated at `(z, z̄)`. -/
def evZW (F : MvPolynomial (Fin 2) ℂ) (w : ℂ) : ℂ :=
  MvPolynomial.eval ![w, starRingEnd ℂ w] F

/-- **Theorem `thm:disc`, witness case** (hypothesis, not proved): if `G, H ∈ ℂ[z, w]`, `∫_𝔻 H ≠ 0`
and `∫_𝔻 H G^m = 0` for all `m ≥ 1` (so that the transform is `(∫_𝔻 H)/s`, rational), and `G` has
degree at most `d ≥ 1`, then the product of the coefficients of `z^d` and `w^d` in `G` vanishes.
(If `deg G < d` this is trivial; if `deg G = d` it is `g_d(1, i) g_d(1, -i) = 0` by `eq:circ`.) -/
def DiscHyp : Prop :=
  ∀ (G Hh : MvPolynomial (Fin 2) ℂ) (d : ℕ), 1 ≤ d → G.totalDegree ≤ d →
    (∫ w in ball (0 : ℂ) 1, evZW Hh w) ≠ 0 →
    (∀ m : ℕ, 1 ≤ m → ∫ w in ball (0 : ℂ) 1, evZW Hh w * evZW G w ^ m = 0) →
    G.coeff (Finsupp.single 0 d) * G.coeff (Finsupp.single 1 d) = 0

/-! ### Polynomials of degree one -/

theorem mem_three_of_le_one {s : Fin 2 →₀ ℕ} (hs : s.sum (fun _ e => e) ≤ 1) :
    s = 0 ∨ s = Finsupp.single 0 1 ∨ s = Finsupp.single 1 1 := by
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at hs
  have h0 : s 0 ≤ 1 := by omega
  have h1 : s 1 ≤ 1 := by omega
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 h0 with a | a <;>
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 h1 with b | b
  · left; ext i; fin_cases i <;> simp [a, b]
  · right; right; ext i; fin_cases i <;> simp [a, b]
  · right; left; ext i; fin_cases i <;> simp [a, b]
  · omega

theorem evC_of_totalDegree_le_one {f : MvPolynomial (Fin 2) ℂ} (hf : f.totalDegree ≤ 1) (z : ℂ) :
    evC f z = f.coeff 0 + f.coeff (Finsupp.single 0 1) * (z.re : ℂ)
      + f.coeff (Finsupp.single 1 1) * (z.im : ℂ) := by
  classical
  set S : Finset (Fin 2 →₀ ℕ) := {0, Finsupp.single 0 1, Finsupp.single 1 1} with hS
  have hsub : f.support ⊆ S := fun s hs => by
    rcases mem_three_of_le_one ((MvPolynomial.le_totalDegree hs).trans hf) with h | h | h <;>
      simp [hS, h]
  have h01 : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single 0 1 := fun h => by
    have := congrArg (fun s => s 0) h; simp at this
  have h02 : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single 1 1 := fun h => by
    have := congrArg (fun s => s 1) h; simp at this
  have h12 : (Finsupp.single 0 1 : Fin 2 →₀ ℕ) ≠ Finsupp.single 1 1 := fun h => by
    have := congrArg (fun s => s 0) h; simp at this
  rw [evC, MvPolynomial.eval_eq, Finset.sum_subset hsub (fun s _ hs => by
    rw [MvPolynomial.notMem_support_iff.1 hs, zero_mul]), hS,
    Finset.sum_insert (by simp [h01, h02]), Finset.sum_insert (by simp [h12]),
    Finset.sum_singleton]
  simp [Fin.prod_univ_two, Finsupp.single_apply]
  ring

theorem coeff_ne_of_totalDegree_eq_one {f : MvPolynomial (Fin 2) ℂ} (hf : f.totalDegree = 1) :
    f.coeff (Finsupp.single 0 1) ≠ 0 ∨ f.coeff (Finsupp.single 1 1) ≠ 0 := by
  by_contra h
  push Not at h
  have hsub : ∀ s ∈ f.support, s = 0 := fun s hs => by
    rcases mem_three_of_le_one ((MvPolynomial.le_totalDegree hs).trans hf.le) with h' | h' | h'
    · exact h'
    · rw [h', MvPolynomial.mem_support_iff] at hs; exact absurd h.1 hs
    · rw [h', MvPolynomial.mem_support_iff] at hs; exact absurd h.2 hs
  have : f.totalDegree = 0 := by
    refine Nat.eq_zero_of_le_zero (Finset.sup_le fun s hs => ?_)
    rw [hsub s hs]; simp
  omega

/-! ### Polynomials in one of the two variables -/

theorem coeff_aeval_X_self (Q : ℂ[X]) (i : Fin 2) (k : ℕ) :
    (Polynomial.aeval (MvPolynomial.X i : MvPolynomial (Fin 2) ℂ) Q).coeff (Finsupp.single i k)
      = Q.coeff k := by
  classical
  rw [aeval_eq_sum_range]
  simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_smul, MvPolynomial.coeff_X_pow,
    (Finsupp.single_injective i).eq_iff, smul_eq_mul, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq']
  split_ifs with hk
  · rfl
  · rw [Finset.mem_range, not_lt] at hk
    exact (coeff_eq_zero_of_natDegree_lt (by omega)).symm

theorem coeff_aeval_X_ne (Q : ℂ[X]) {i j : Fin 2} (hij : i ≠ j) {k : ℕ} (hk : 1 ≤ k) :
    (Polynomial.aeval (MvPolynomial.X i : MvPolynomial (Fin 2) ℂ) Q).coeff (Finsupp.single j k)
      = 0 := by
  classical
  rw [aeval_eq_sum_range]
  simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_smul, MvPolynomial.coeff_X_pow]
  refine Finset.sum_eq_zero fun x _ => ?_
  rw [ite_eq_right, smul_zero]
  rw [Finsupp.single_eq_single_iff]
  omega

theorem totalDegree_aeval_X_le (Q : ℂ[X]) (i : Fin 2) :
    (Polynomial.aeval (MvPolynomial.X i : MvPolynomial (Fin 2) ℂ) Q).totalDegree ≤ Q.natDegree := by
  rw [aeval_eq_sum_range]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun k hk => ?_)
  refine (MvPolynomial.totalDegree_smul_le _ _).trans ?_
  rw [MvPolynomial.totalDegree_X_pow]
  exact Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)

theorem eval_aeval_X (Q : ℂ[X]) (x : Fin 2 → ℂ) (i : Fin 2) :
    MvPolynomial.eval x (Polynomial.aeval (MvPolynomial.X i : MvPolynomial (Fin 2) ℂ) Q)
      = Q.eval (x i) := by
  induction Q using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial n a => simp

theorem eval_map_conj (Q : ℂ[X]) (w : ℂ) :
    (Q.map (starRingEnd ℂ)).eval (starRingEnd ℂ w) = starRingEnd ℂ (Q.eval w) := by
  induction Q using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial n a => simp

/-! ### The theorem -/

/-- **`thm:conformal`(1): `2 ≤ δ(P𝔻)`, from the witness case of `thm:disc`.** -/
theorem two_le_delta_img (hD : DiscHyp) {P : ℂ[X]} (h0 : P.eval 0 = 0) (hn : 2 ≤ P.natDegree)
    (hinj : Set.InjOn (fun w => P.eval w) (ball 0 1)) : (2 : ℕ∞) ≤ delta (img P) := by
  refine le_sInf ?_
  rintro _ ⟨f, hf, rfl⟩
  by_contra hlt
  push Not at hlt
  have hf1 : f.totalDegree = 1 := by
    have := hf.1
    have : f.totalDegree < 2 := by exact_mod_cast hlt
    omega
  set c0 := f.coeff 0 with hc0
  set c1 := f.coeff (Finsupp.single 0 1) with hc1
  set c2 := f.coeff (Finsupp.single 1 1) with hc2
  set A : ℂ := (c1 - Complex.I * c2) / 2 with hA
  set B : ℂ := (c1 + Complex.I * c2) / 2 with hB
  have hform : ∀ z : ℂ, evC f z = c0 + A * z + B * starRingEnd ℂ z := fun z => by
    have h2I : (z - starRingEnd ℂ z) / (2 * Complex.I) = -Complex.I * (z - starRingEnd ℂ z) / 2 := by
      rw [div_eq_div_iff (by simp) (by norm_num)]
      linear_combination (2 * (z - starRingEnd ℂ z)) * Complex.I_sq
    rw [evC_of_totalDegree_le_one hf1.le, Complex.re_eq_add_conj, Complex.im_eq_sub_conj, h2I,
      hA, hB]
    ring
  have hW : ∀ m : ℕ, 1 ≤ m → ∫ z in img P, (c0 + A * z + B * starRingEnd ℂ z) ^ m = 0 :=
    fun m hm => by simpa only [hform] using hf.2 m hm
  have hAB : A ≠ 0 ∨ B ≠ 0 := by
    by_contra h
    push Not at h
    rcases coeff_ne_of_totalDegree_eq_one hf1 with h' | h'
    · exact h' (show c1 = 0 by
        rw [show c1 = A + B by rw [hA, hB]; ring, h.1, h.2, add_zero])
    · exact h' (show c2 = 0 by
        rw [show c2 = -Complex.I * (B - A) by
          rw [hA, hB]; linear_combination c2 * Complex.I_sq, h.1, h.2, sub_zero, mul_zero])
  have hhol := two_le_deltaHol h0 hn hinj
  -- a holomorphic witness of degree one is impossible
  have hnohol : ∀ a c : ℂ, a ≠ 0 → (∀ m : ℕ, 1 ≤ m → ∫ z in img P, (a * z + c) ^ m = 0) → False :=
    fun a c ha hm => by
      have hq : IsHolWitness (img P) (C a * X + C c) := by
        refine ⟨by rw [natDegree_linear ha]; norm_num, fun m hm1 => ?_⟩
        simpa using hm m hm1
      have := (deltaHol_le_of_isHolWitness hq).trans' hhol
      rw [natDegree_linear ha] at this
      exact absurd this (by norm_num)
  by_cases hB0 : B = 0
  · have hA0 : A ≠ 0 := hAB.resolve_right (not_not.2 hB0)
    exact hnohol A c0 hA0 fun m hm => by
      rw [← hW m hm]; congr 1; funext z; rw [hB0]; ring
  by_cases hA0 : A = 0
  · refine hnohol (starRingEnd ℂ B) (starRingEnd ℂ c0) ((_root_.map_ne_zero _).2 hB0) fun m hm => ?_
    have := congrArg (starRingEnd ℂ) (hW m hm)
    rw [map_zero, ← integral_conj] at this
    rw [← this]; congr 1; funext z
    rw [hA0]; simp only [map_pow, map_add, map_mul, Complex.conj_conj, map_zero, zero_mul, add_zero]
    (try ring)
  -- both nonzero: the disc theorem
  set Pb : ℂ[X] := P.map (starRingEnd ℂ) with hPb
  set G : MvPolynomial (Fin 2) ℂ := MvPolynomial.C c0
    + MvPolynomial.C A * Polynomial.aeval (MvPolynomial.X 0) P
    + MvPolynomial.C B * Polynomial.aeval (MvPolynomial.X 1) Pb with hG
  set Hh : MvPolynomial (Fin 2) ℂ := Polynomial.aeval (MvPolynomial.X 0) (derivative P)
    * Polynomial.aeval (MvPolynomial.X 1) ((derivative P).map (starRingEnd ℂ)) with hHh
  have hGev : ∀ w, evZW G w = evC f (P.eval w) := fun w => by
    simp only [evZW, hG, map_add, map_mul, MvPolynomial.eval_C, eval_aeval_X,
      Matrix.cons_val_zero, Matrix.cons_val_one, hPb, eval_map_conj, hform]
  have hHev : ∀ w, evZW Hh w = ((‖(derivative P).eval w‖ ^ 2 : ℝ) : ℂ) := fun w => by
    simp only [evZW, hHh, map_mul, eval_aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
      eval_map_conj]
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hmom : ∀ g : ℂ → ℂ, ∫ w in ball (0 : ℂ) 1, evZW Hh w * g (P.eval w)
      = ∫ z in img P, g z := fun g => by
    rw [integral_image_ball hinj]
    refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
    simp only [hHev, Complex.real_smul]
  have hlead : P.coeff P.natDegree ≠ 0 := by
    rw [← leadingCoeff]; exact leadingCoeff_ne_zero.2 (fun h => by rw [h] at hn; simp at hn)
  have hdeg : G.totalDegree ≤ P.natDegree := by
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le ((MvPolynomial.totalDegree_add _ _).trans
      (max_le (by simp) ?_)) ?_)
    · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      simpa using totalDegree_aeval_X_le P 0
    · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      have := totalDegree_aeval_X_le Pb 1
      rw [hPb, natDegree_map_eq_of_injective (RingHom.injective _)] at this
      simpa using this
  have hn1 : 1 ≤ P.natDegree := by omega
  have key := hD G Hh P.natDegree hn1 hdeg
    (by
      have := hmom (fun z => z ^ 0)
      simp only [pow_zero, mul_one] at this
      rw [this]
      simpa using moment_zero_img_ne h0 hinj)
    (fun m hm => by
      have := hmom (fun z => evC f z ^ m)
      simp only [← hGev] at this
      rw [this]; exact hf.2 m hm)
  have hc0' : (MvPolynomial.C c0 : MvPolynomial (Fin 2) ℂ).coeff (Finsupp.single 0 P.natDegree) = 0
      ∧ (MvPolynomial.C c0 : MvPolynomial (Fin 2) ℂ).coeff (Finsupp.single 1 P.natDegree) = 0 := by
    constructor <;> simp only [MvPolynomial.coeff_C] <;> rw [ite_eq_right] <;>
      exact fun h => by have := congrArg (fun s => s.sum (fun _ e => e)) h; simp at this; omega
  have e1 : G.coeff (Finsupp.single 0 P.natDegree) = A * P.coeff P.natDegree := by
    simp only [hG, MvPolynomial.coeff_add, MvPolynomial.coeff_C_mul]
    simp only [hc0'.1, coeff_aeval_X_self, coeff_aeval_X_ne _ (by decide : (1 : Fin 2) ≠ 0) hn1]
    ring
  have e2 : G.coeff (Finsupp.single 1 P.natDegree) = B * starRingEnd ℂ (P.coeff P.natDegree) := by
    simp only [hG, MvPolynomial.coeff_add, MvPolynomial.coeff_C_mul]
    simp only [hc0'.2, coeff_aeval_X_self, coeff_aeval_X_ne _ (by decide : (0 : Fin 2) ≠ 1) hn1,
      hPb, coeff_map]
    ring
  rw [e1, e2] at key
  exact mul_ne_zero (mul_ne_zero hA0 hlead) (mul_ne_zero hB0 ((_root_.map_ne_zero _).2 hlead)) key

/-- **`thm:conformal`(1) in full, from the witness case of `thm:disc`**:
`2 ≤ δ(P𝔻) ≤ δ_hol(P𝔻) ≤ ⌈2√n⌉ - 1`. -/
theorem conformal_one_full (hD : DiscHyp) {P : ℂ[X]} (h0 : P.eval 0 = 0) (hn : 2 ≤ P.natDegree)
    (hinj : Set.InjOn (fun w => P.eval w) (ball 0 1)) :
    (2 : ℕ∞) ≤ delta (img P) ∧ delta (img P) ≤ deltaHol (img P) ∧
      deltaHol (img P) ≤ ((ceilTwoSqrt P.natDegree - 1 : ℕ) : ℕ∞) :=
  ⟨two_le_delta_img hD h0 hn hinj, (conformal_one h0 hn hinj).1, (conformal_one h0 hn hinj).2.2⟩

end Conformal
end SemialgMoments
