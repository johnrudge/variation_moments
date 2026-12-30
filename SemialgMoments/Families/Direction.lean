module

public import SemialgMoments.Families.Dim

/-!
# Good directions

For a nonzero polynomial `g` on `ℝⁿ` of total degree `D`, choose `v` where the top homogeneous
component of `g` does not vanish (`exists_good_direction`). Then for every `x` the polynomial
`t ↦ g(x + t v)` (`lineP g x v`) has coefficient of `t^D` equal to that value, independent of `x`
(`coeff_lineP_top`), and has degree at most `D` (`natDegree_lineP_le`).

So the lines in direction `v` meet `{g = 0}` in at most `D` points (`card_line_zeros_le`). This is
the normalisation used in Hardt-type arguments: in direction `v` the projection of the zero set has
finite fibres.
-/

@[expose] public section
noncomputable section

open Set Polynomial

namespace SemialgMoments.Families.OMin

/-- `t ↦ g(x + t v)` as a polynomial. -/
def lineP {n : ℕ} (g : MvPolynomial (Fin n) ℝ) (x v : Fin n → ℝ) : ℝ[X] :=
  MvPolynomial.eval₂ C (fun i => C (x i) + C (v i) * X) g

theorem eval_lineP {n : ℕ} (g : MvPolynomial (Fin n) ℝ) (x v : Fin n → ℝ) (t : ℝ) :
    (lineP g x v).eval t = MvPolynomial.eval (x + t • v) g := by
  rw [lineP, ← coe_evalRingHom, MvPolynomial.eval₂_comp_left, MvPolynomial.eval]
  congr 1
  · ext r; simp
  · funext i; simp only [coe_evalRingHom, eval_add, eval_C, eval_mul, eval_X, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, Function.comp_apply]; ring

theorem coeff_mul_of_le {p q : ℝ[X]} {m k : ℕ} (hp : p.natDegree ≤ m) (hq : q.natDegree ≤ k) :
    (p * q).coeff (m + k) = p.coeff m * q.coeff k := by
  rw [coeff_mul, Finset.sum_eq_single (m, k)]
  · rintro ⟨i, j⟩ hij hne
    have hij : i + j = m + k := Finset.HasAntidiagonal.mem_antidiagonal.1 hij
    show p.coeff i * q.coeff j = 0
    rcases lt_or_gt_of_ne (show i ≠ m from fun h => hne (by ext <;> simp_all)) with h | h
    · rw [coeff_eq_zero_of_natDegree_lt (show q.natDegree < j by omega), mul_zero]
    · rw [coeff_eq_zero_of_natDegree_lt (show p.natDegree < i by omega), zero_mul]
  · intro h; exact absurd (by simp) h

theorem lin_prod {ι : Type*} (s : Finset ι) (a b : ι → ℝ) (k : ι → ℕ) :
    (∏ i ∈ s, (C (a i) + C (b i) * X) ^ k i).natDegree ≤ ∑ i ∈ s, k i ∧
      (∏ i ∈ s, (C (a i) + C (b i) * X) ^ k i).coeff (∑ i ∈ s, k i) = ∏ i ∈ s, b i ^ k i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj, Finset.prod_insert hj]
    have hlin : (C (a j) + C (b j) * X).natDegree ≤ 1 := by
      rw [add_comm]; exact natDegree_linear_le
    have hpow : ((C (a j) + C (b j) * X) ^ k j).natDegree ≤ k j := by
      have := natDegree_pow_le (p := C (a j) + C (b j) * X) (n := k j)
      calc _ ≤ _ := this
        _ ≤ k j * 1 := Nat.mul_le_mul_left _ hlin
        _ = k j := mul_one _
    refine ⟨natDegree_mul_le.trans (Nat.add_le_add hpow ih.1), ?_⟩
    rw [coeff_mul_of_le hpow ih.1, ih.2]
    congr 1
    have := coeff_pow_of_natDegree_le (m := k j) hlin
    rw [mul_one] at this
    rw [this]
    simp

theorem natDegree_lineP_le {n : ℕ} (g : MvPolynomial (Fin n) ℝ) (x v : Fin n → ℝ) :
    (lineP g x v).natDegree ≤ g.totalDegree := by
  rw [lineP, MvPolynomial.eval₂_eq']
  refine natDegree_sum_le_of_forall_le _ _ fun d hd => ?_
  refine (natDegree_C_mul_le _ _).trans ?_
  refine (lin_prod Finset.univ x v d).1.trans ?_
  have := MvPolynomial.le_totalDegree hd
  rwa [Finsupp.sum_fintype _ _ (by simp)] at this

/-- **The top coefficient of `t ↦ g(x + t v)` does not depend on `x`.** -/
theorem coeff_lineP_top {n : ℕ} (g : MvPolynomial (Fin n) ℝ) (x v : Fin n → ℝ) :
    (lineP g x v).coeff g.totalDegree =
      MvPolynomial.eval v (MvPolynomial.homogeneousComponent g.totalDegree g) := by
  classical
  rw [lineP, MvPolynomial.eval₂_eq', finsetSum_coeff, MvPolynomial.homogeneousComponent_apply,
    map_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdeg : ∑ i, d i ≤ g.totalDegree := by
    have := MvPolynomial.le_totalDegree hd
    rwa [Finsupp.sum_fintype _ _ (by simp)] at this
  have hdd : d.degree = ∑ i, d i := Finsupp.degree_eq_sum d
  rw [coeff_C_mul, MvPolynomial.eval_monomial, hdd]
  split_ifs with h
  · rw [← h, (lin_prod Finset.univ x v d).2, Finsupp.prod_fintype _ _ (by simp)]
  · rw [coeff_eq_zero_of_natDegree_lt ((lin_prod Finset.univ x v d).1.trans_lt
      (lt_of_le_of_ne hdeg h)), mul_zero]

/-- **Good directions exist.** -/
theorem exists_good_direction {n : ℕ} {g : MvPolynomial (Fin n) ℝ} (hg : g ≠ 0) :
    ∃ v : Fin n → ℝ, MvPolynomial.eval v (MvPolynomial.homogeneousComponent g.totalDegree g) ≠ 0 := by
  classical
  have hne : MvPolynomial.homogeneousComponent g.totalDegree g ≠ 0 := by
    obtain ⟨d, hd, hsup⟩ := Finset.exists_mem_eq_sup g.support
      (MvPolynomial.support_nonempty.2 hg) fun s => s.sum fun _ e => e
    intro h0
    have := congrArg (MvPolynomial.coeff d) h0
    simp only [MvPolynomial.coeff_homogeneousComponent, AddMonoidAlgebra.coeff_zero] at this
    have hdeg : d.degree = g.totalDegree := by
      rw [MvPolynomial.totalDegree, hsup, Finsupp.degree_eq_sum, Finsupp.sum_fintype _ _ (by simp)]
    rw [ite_eq_left hdeg] at this
    exact (MvPolynomial.mem_support_iff.1 hd) this
  by_contra hall
  push Not at hall
  exact hne (MvPolynomial.funext fun x => by rw [hall x, map_zero])

/-- In a good direction, every line meets the zero set in at most `deg g` points. -/
theorem card_line_zeros_le {n : ℕ} {g : MvPolynomial (Fin n) ℝ} {v : Fin n → ℝ}
    (hv : MvPolynomial.eval v (MvPolynomial.homogeneousComponent g.totalDegree g) ≠ 0)
    (x : Fin n → ℝ) :
    {t : ℝ | MvPolynomial.eval (x + t • v) g = 0}.Finite ∧
      {t : ℝ | MvPolynomial.eval (x + t • v) g = 0}.ncard ≤ g.totalDegree := by
  have hne : lineP g x v ≠ 0 := by
    intro h0
    have := coeff_lineP_top g x v
    rw [h0, coeff_zero] at this
    exact hv this.symm
  have hset : {t : ℝ | MvPolynomial.eval (x + t • v) g = 0} = (lineP g x v).roots.toFinset := by
    ext t
    simp [Polynomial.mem_roots hne, ← eval_lineP]
  rw [hset]
  refine ⟨Finset.finite_toSet _, ?_⟩
  rw [ncard_coe_finset]
  exact (Multiset.toFinset_card_le _).trans ((card_roots' _).trans (natDegree_lineP_le g x v))

end SemialgMoments.Families.OMin
