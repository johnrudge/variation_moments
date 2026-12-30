module

public import SemialgMoments.New.ConformalRelation
public import Mathlib.Combinatorics.Nullstellensatz

/-!
# Theorem `thm:conformal`(2): generically `δ_hol(P𝔻) = ⌈2√n⌉ - 1`

Quadrature manuscript, Theorem `thm:conformal`(2), via Proposition `prop:hol`(2).

Write `P_a(t) = a₀ t + a₁ t² + ⋯ + a_{n-1} tⁿ` (`polyOf a`).  The main result, `generic_deltaHol`,
gives a nonzero polynomial `S` in `2n` variables such that for every `a` with `P_a` injective on
the disc and `S(a, ā) ≠ 0`,

  `deg P_a = n`  and  `δ_hol(P_a 𝔻) = ⌈2√n⌉ - 1`.

`exists_ab_ne_zero` shows that `{a : S(a, ā) = 0}` is a proper subset of `ℂⁿ`.  Writing
`a = x + iy`, it is the zero set of the real and imaginary parts of `S(x+iy, x-iy)`, so it is a
proper real algebraic subset of `ℂⁿ = ℝ²ⁿ`: this is the manuscript's notion of "generic".

The manuscript passes through Lemma `closed` (projective elimination) and an algebraically
independent point.  Here the polynomial `S` is produced directly by `exists_relation`, a
transcendence-degree count in a universal ring, so no elimination theory is needed.
-/

@[expose] public section
noncomputable section

namespace SemialgMoments
namespace Conformal

open MeasureTheory Metric Polynomial

variable {n : ℕ}

/-! ### The polynomial `P_a` and the universal moments -/

/-- `P_a(t) = ∑_{i<n} a_i t^{i+1}`. -/
def polyOf (a : Fin n → ℂ) : ℂ[X] := ∑ i : Fin n, C (a i) * X ^ ((i : ℕ) + 1)

theorem coeff_polyOf_succ (a : Fin n → ℂ) (u : Fin n) : (polyOf a).coeff ((u : ℕ) + 1) = a u := by
  classical
  rw [polyOf, finsetSum_coeff, Finset.sum_eq_single u]
  · simp
  · intro j _ hj
    rw [coeff_C_mul_X_pow, ite_eq_right]
    intro h; exact hj (Fin.ext (by omega))
  · intro h; exact absurd (Finset.mem_univ u) h

theorem natDegree_polyOf_le (a : Fin n → ℂ) : (polyOf a).natDegree ≤ n :=
  natDegree_sum_le_of_forall_le _ _ fun i _ =>
    (natDegree_C_mul_X_pow_le _ _).trans (by have := i.2; omega)

@[simp] theorem eval_polyOf_zero (a : Fin n → ℂ) : (polyOf a).eval 0 = 0 := by
  simp [polyOf, eval_finsetSum]

/-- The generic `P` over `ℂ[A, B]`. -/
def genP (n : ℕ) : Polynomial (MvPolynomial (Fin n ⊕ Fin n) ℂ) :=
  ∑ i : Fin n, C (MvPolynomial.X (Sum.inl i)) * X ^ ((i : ℕ) + 1)

/-- The universal moment `M_j(A, B) = ∑_u [t^u](P^j P') · B_u`; at `B = ā` it is `μ_j/π`. -/
def Mgen (n j : ℕ) : MvPolynomial (Fin n ⊕ Fin n) ℂ :=
  ∑ u : Fin n, ((genP n) ^ j * derivative (genP n)).coeff u * MvPolynomial.X (Sum.inr u)

/-- The point `(a, ā)`. -/
def ab (a : Fin n → ℂ) : Fin n ⊕ Fin n → ℂ := Sum.elim a (fun i => starRingEnd ℂ (a i))

theorem map_genP (a : Fin n → ℂ) : (genP n).map (MvPolynomial.eval (ab a)) = polyOf a := by
  simp [genP, polyOf, Polynomial.map_sum, ab]

theorem eval_Mgen (a : Fin n → ℂ) (j : ℕ) :
    MvPolynomial.eval (ab a) (Mgen n j)
      = ∑ u : Fin n, ((polyOf a) ^ j * derivative (polyOf a)).coeff u * starRingEnd ℂ (a u) := by
  simp only [Mgen, map_sum, map_mul, MvPolynomial.eval_X]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [← map_genP a, derivative_map, ← Polynomial.map_pow, ← Polynomial.map_mul, coeff_map]
  rfl

/-- **The moments of `P_a(𝔻)` are `π M_j(a, ā)`.** -/
theorem moment_polyOf (a : Fin n → ℂ) (hinj : Set.InjOn (fun w => (polyOf a).eval w) (ball 0 1))
    (j : ℕ) : ∫ z in img (polyOf a), z ^ j = Real.pi * MvPolynomial.eval (ab a) (Mgen n j) := by
  set P := polyOf a with hP
  have hdP : P.natDegree ≤ n := natDegree_polyOf_le a
  have hd' := natDegree_derivative_le P
  set N := (P ^ j * derivative P).natDegree + n + 1 with hN
  rw [moment_img P hinj j (N := N) (by omega) (by omega), eval_Mgen]
  congr 1
  rw [← Finset.sum_subset (Finset.range_subset_range.mpr (show n ≤ N by omega)), Finset.sum_range]
  · refine Finset.sum_congr rfl fun u _ => ?_
    rw [coeff_polyOf_succ]
  · intro u _ hu
    rw [Finset.mem_range, not_lt] at hu
    rw [coeff_eq_zero_of_natDegree_lt (p := P) (n := u + 1) (by omega), map_zero, mul_zero]

/-! ### The moment functional -/

/-- `Λ(r) = ∑_{i<n} r_i y_i`. -/
def Lam (y : ℕ → ℂ) (n : ℕ) (r : ℂ[X]) : ℂ := ∑ i : Fin n, r.coeff i * y i

theorem Lam_add (y : ℕ → ℂ) (r s : ℂ[X]) : Lam y n (r + s) = Lam y n r + Lam y n s := by
  simp [Lam, add_mul, Finset.sum_add_distrib]

theorem Lam_C_mul (y : ℕ → ℂ) (c : ℂ) (r : ℂ[X]) : Lam y n (C c * r) = c * Lam y n r := by
  simp [Lam, Finset.mul_sum, mul_assoc]

theorem Lam_sum (y : ℕ → ℂ) {ι : Type*} (s : Finset ι) (f : ι → ℂ[X]) :
    Lam y n (∑ i ∈ s, f i) = ∑ i ∈ s, Lam y n (f i) := by
  simp only [Lam, finsetSum_coeff, Finset.sum_mul]
  exact Finset.sum_comm

theorem Lam_X_pow_mul (y : ℕ → ℂ) (s : ℂ[X]) : Lam y n (X ^ n * s) = 0 := by
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [coeff_X_pow_mul', ite_eq_right (by have := i.2; omega), zero_mul]

theorem Lam_one (y : ℕ → ℂ) (hn : 1 ≤ n) : Lam y n 1 = y 0 := by
  classical
  rw [Lam, Finset.sum_eq_single (⟨0, hn⟩ : Fin n)]
  · simp
  · intro i _ hi
    rw [coeff_one, ite_eq_right, zero_mul]
    intro h; exact hi (Fin.ext (by simp [h]))
  · intro h; exact absurd (Finset.mem_univ _) h

/-- **A witness has no constant term** (proof of Proposition `prop:hol`(2)): otherwise `q` is a
unit modulo `zⁿ` and `1` is a combination of its positive powers. -/
theorem coeff_zero_eq_zero_of_Lam (hn : 1 ≤ n) {y : ℕ → ℂ} (hy0 : y 0 ≠ 0) {q : ℂ[X]}
    (hW : ∀ m, 1 ≤ m → Lam y n (q ^ m) = 0) : q.coeff 0 = 0 := by
  by_contra hc
  set c := q.coeff 0
  set u : ℂ[X] := C c⁻¹ * q with hu
  set r : ℂ[X] := 1 - u with hr
  have hr0 : r.coeff 0 = 0 := by
    simp [hr, hu, coeff_one, coeff_C_mul, c, inv_mul_cancel₀ hc]
  have hLr : Lam y n (r ^ n) = 0 := by
    obtain ⟨s, hs⟩ := pow_dvd_pow_of_dvd (X_dvd_iff.mpr hr0) n
    rw [hs]
    exact Lam_X_pow_mul y s
  set g : ℂ[X] := 1 - (1 - X) ^ n with hg
  have hg0 : g.coeff 0 = 0 := by
    rw [coeff_zero_eq_eval_zero]
    simp [hg, zero_pow (by omega : n ≠ 0)]
  have hgc : g.comp u = 1 - r ^ n := by
    simp [hg, hr, sub_comp, pow_comp]
  have hLg : Lam y n (g.comp u) = 0 := by
    rw [comp, eval₂_eq_sum_range, Lam_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · rw [hg0, C_0, zero_mul]
      simp [Lam]
    · rw [Lam_C_mul, show u ^ j = C (c⁻¹ ^ j) * q ^ j by rw [hu, mul_pow, C_pow], Lam_C_mul,
        hW j hj, mul_zero, mul_zero]
  have h1 : Lam y n 1 = 0 := by
    have h2 : (1 : ℂ[X]) = g.comp u + r ^ n := by rw [hgc]; ring
    rw [h2, Lam_add, hLg, hLr, add_zero]
  rw [Lam_one y hn] at h1
  exact hy0 h1

/-- The values `y_j = M_j(a, ā)`. -/
def yOf (a : Fin n → ℂ) (j : ℕ) : ℂ := MvPolynomial.eval (ab a) (Mgen n j)

theorem yOf_zero_ne (a : Fin n → ℂ) {u₀ : Fin n} (ha : a u₀ ≠ 0) : yOf a 0 ≠ 0 := by
  have hval : yOf a 0 = ((∑ u : Fin n, ((u : ℝ) + 1) * Complex.normSq (a u) : ℝ) : ℂ) := by
    rw [yOf, eval_Mgen]
    push_cast
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [pow_zero, one_mul, coeff_derivative, coeff_polyOf_succ]
    rw [show a u * ((u : ℂ) + 1) * starRingEnd ℂ (a u)
        = ((u : ℂ) + 1) * (a u * starRingEnd ℂ (a u)) by ring, Complex.mul_conj]
  rw [hval, Complex.ofReal_ne_zero]
  refine ne_of_gt (Finset.sum_pos' (fun u _ => mul_nonneg (by positivity) (Complex.normSq_nonneg _))
    ⟨u₀, Finset.mem_univ _, ?_⟩)
  exact mul_pos (by positivity) (Complex.normSq_pos.mpr ha)

/-- **Integrals over `P_a(𝔻)` through `Λ`.** -/
theorem integral_eq_Lam (a : Fin n → ℂ) (hinj : Set.InjOn (fun w => (polyOf a).eval w) (ball 0 1))
    (hP : (polyOf a).natDegree ≠ 0) (r : ℂ[X]) :
    ∫ z in img (polyOf a), r.eval z = Real.pi * Lam (yOf a) n r := by
  have hy : ∀ j, n ≤ j → yOf a j = 0 := by
    intro j hj
    have h1 := moment_polyOf a hinj j
    rw [moment_image_eq_zero hP (eval_polyOf_zero a) hinj
      ((natDegree_polyOf_le a).trans hj)] at h1
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    exact (mul_eq_zero.mp h1.symm).resolve_left hpi
  rw [integral_img_eval (polyOf a) r (N := r.natDegree + n + 1) (by omega)]
  simp_rw [moment_polyOf a hinj]
  rw [Lam, Finset.mul_sum, ← Finset.sum_range (fun i => Real.pi * (r.coeff i * yOf a i))]
  rw [← Finset.sum_subset (Finset.range_subset_range.mpr (show n ≤ r.natDegree + n + 1 by omega))]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [yOf]; ring
  · intro i _ hi
    rw [Finset.mem_range, not_lt] at hi
    rw [show MvPolynomial.eval (ab a) (Mgen n i) = yOf a i from rfl, hy i hi]
    ring

/-! ### The genericity polynomial -/

/-- The specialisation `A = (1, 0, …, 0)`, `B = Y`, under which `P` becomes `t` and `M_j`
becomes `Y_j`. -/
def specAB (n : ℕ) : MvPolynomial (Fin n ⊕ Fin n) ℂ →ₐ[ℂ] MvPolynomial (Fin n) ℂ :=
  MvPolynomial.aeval
    (Sum.elim (fun i : Fin n => if (i : ℕ) = 0 then (1 : MvPolynomial (Fin n) ℂ) else 0)
      MvPolynomial.X)

theorem specAB_Mgen (hn : 1 ≤ n) (j : Fin n) : specAB n (Mgen n j) = MvPolynomial.X j := by
  classical
  have hmap : (genP n).map (specAB n).toRingHom = X := by
    simp only [genP, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_pow, map_C, map_X]
    rw [Finset.sum_eq_single (⟨0, hn⟩ : Fin n)]
    · simp [specAB]
    · intro i _ hi
      have : (i : ℕ) ≠ 0 := fun h => hi (Fin.ext h)
      simp [specAB, this]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hc : ∀ u : ℕ, specAB n (((genP n) ^ (j : ℕ) * derivative (genP n)).coeff u)
      = if u = (j : ℕ) then 1 else 0 := by
    intro u
    have := congrArg (fun p => p.coeff u)
      (show ((genP n) ^ (j : ℕ) * derivative (genP n)).map (specAB n).toRingHom
        = X ^ (j : ℕ) by
          rw [Polynomial.map_mul, Polynomial.map_pow, ← derivative_map, hmap, derivative_X,
            mul_one])
    simp only [coeff_map, coeff_X_pow] at this
    exact this
  simp only [Mgen, map_sum, map_mul, hc]
  rw [Finset.sum_eq_single j]
  · simp [specAB]
  · intro u _ hu
    rw [ite_eq_right (fun h => hu (Fin.ext h)), zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem eval_aeval_Mgen (a : Fin n → ℂ) (Q : MvPolynomial (Fin n) ℂ) :
    MvPolynomial.eval (ab a) (MvPolynomial.aeval (fun j : Fin n => Mgen n j) Q)
      = MvPolynomial.eval (fun j : Fin n => yOf a j) Q := by
  have := MvPolynomial.comp_aeval_apply (f := fun j : Fin n => Mgen n j)
    (MvPolynomial.aeval (R := ℂ) (ab a)) Q
  exact this

/-- **Theorem `thm:conformal`(2).**  There is a nonzero polynomial `S` in `2n` variables such that,
whenever `P_a` is injective on the disc and `S(a, ā) ≠ 0`, `P_a` has degree `n` and
`δ_hol(P_a 𝔻) = ⌈2√n⌉ - 1`. -/
theorem generic_deltaHol (n : ℕ) (hn : 1 ≤ n) :
    ∃ S : MvPolynomial (Fin n ⊕ Fin n) ℂ, S ≠ 0 ∧
      ∀ a : Fin n → ℂ, Set.InjOn (fun w => (polyOf a).eval w) (ball 0 1) →
        MvPolynomial.eval (ab a) S ≠ 0 →
          (polyOf a).natDegree = n ∧
            deltaHol (img (polyOf a)) = ((ceilTwoSqrt n - 1 : ℕ) : ℕ∞) := by
  classical
  set D := ceilTwoSqrt n - 1 with hD
  have hex : ∀ k : ℕ, 1 ≤ k → ∃ Q : MvPolynomial (Fin n) ℂ, Q ≠ 0 ∧
      ∀ (q : ℂ[X]) (y : Fin n → ℂ), (∀ i < k, q.coeff i = 0) → q.coeff k ≠ 0 →
        q.natDegree < D → (∀ m, 1 ≤ m → ∑ i : Fin n, (q ^ m).coeff i * y i = 0) →
          MvPolynomial.eval y Q = 0 :=
    fun k hk => exists_relation n D k hk (ceilTwoSqrt_sub_one_le hk)
  choose Q hQne hQ using hex
  let Q' : ℕ → MvPolynomial (Fin n) ℂ := fun k => if hk : 1 ≤ k then Q k hk else 1
  have hQ'ne : ∀ k, Q' k ≠ 0 := by
    intro k; by_cases hk : 1 ≤ k
    · simp only [Q', dite_eq_left hk]; exact hQne k hk
    · simp only [Q', dite_eq_right hk]; exact one_ne_zero
  let last : Fin n := ⟨n - 1, by omega⟩
  let S : MvPolynomial (Fin n ⊕ Fin n) ℂ := MvPolynomial.X (Sum.inr last) *
    ∏ k ∈ Finset.Icc 1 D, MvPolynomial.aeval (fun j : Fin n => Mgen n j) (Q' k)
  refine ⟨S, ?_, fun a hinj hS => ?_⟩
  · -- `S ≠ 0`: specialise to `P = t`
    intro h0
    have h1 := congrArg (specAB n) h0
    rw [map_zero] at h1
    simp only [S, map_mul, map_prod, MvPolynomial.comp_aeval_apply, specAB_Mgen hn,
      MvPolynomial.aeval_X_left_apply] at h1
    have hX : specAB n (MvPolynomial.X (Sum.inr last)) = MvPolynomial.X last := by simp [specAB]
    rw [hX] at h1
    rcases mul_eq_zero.mp h1 with h | h
    · exact MvPolynomial.X_ne_zero _ h
    · exact (Finset.prod_ne_zero_iff.mpr fun k _ => hQ'ne k) h
  -- the factors of `S(a, ā)`
  simp only [S, map_mul, map_prod, eval_aeval_Mgen, MvPolynomial.eval_X] at hS
  have hlast : a last ≠ 0 := by
    intro h; apply hS; simp [ab, h]
  have hfac : ∀ k ∈ Finset.Icc 1 D, MvPolynomial.eval (fun j : Fin n => yOf a j) (Q' k) ≠ 0 :=
    Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hS)
  have hdeg : (polyOf a).natDegree = n := by
    refine le_antisymm (natDegree_polyOf_le a) ?_
    have h := coeff_polyOf_succ a last
    have : ((last : ℕ) + 1) = n := by simp [last]; omega
    rw [this] at h
    exact le_natDegree_of_ne_zero (by rw [h]; exact hlast)
  have hP : (polyOf a).natDegree ≠ 0 := by omega
  refine ⟨hdeg, le_antisymm ?_ ?_⟩
  · have := deltaHol_image_le_ceil_two_sqrt hP (eval_polyOf_zero a) hinj
    rwa [hdeg] at this
  · refine le_deltaHol fun q hq => ?_
    by_contra hlt
    push Not at hlt
    have hqD : q.natDegree < D := by exact_mod_cast hlt
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hW : ∀ m, 1 ≤ m → Lam (yOf a) n (q ^ m) = 0 := by
      intro m hm
      have h1 := hq.2 m hm
      simp_rw [← eval_pow] at h1
      rw [integral_eq_Lam a hinj hP] at h1
      exact (mul_eq_zero.mp h1).resolve_left hpi
    have hq0 := coeff_zero_eq_zero_of_Lam hn (yOf_zero_ne a hlast) hW
    have hqne : q ≠ 0 := by
      intro h; have h1 := hq.1; rw [h, natDegree_zero] at h1; exact lt_irrefl _ h1
    set k := q.natTrailingDegree with hk
    have hk1 : 1 ≤ k := by
      rcases Nat.eq_zero_or_pos k with h | h
      · rw [hk, natTrailingDegree_eq_zero] at h
        rcases h with h | h
        · exact absurd h hqne
        · exact absurd hq0 h
      · exact h
    have hkD : k ≤ D := (natTrailingDegree_le_natDegree q).trans hqD.le
    have hlow : ∀ i < k, q.coeff i = 0 := fun i hi => coeff_eq_zero_of_lt_natTrailingDegree hi
    have hk0 : q.coeff k ≠ 0 := by
      have := mt trailingCoeff_eq_zero.mp hqne
      exact this
    have := hQ k hk1 q (fun j : Fin n => yOf a j) hlow hk0 hqD (fun m hm => hW m hm)
    apply hfac k (Finset.mem_Icc.mpr ⟨hk1, hkD⟩)
    simp only [Q', dite_eq_left hk1]
    exact this

/-- **The exceptional set is proper.**  A nonzero `S` does not vanish at every `(a, ā)`. -/
theorem exists_ab_ne_zero {S : MvPolynomial (Fin n ⊕ Fin n) ℂ} (hS : S ≠ 0) :
    ∃ a : Fin n → ℂ, MvPolynomial.eval (ab a) S ≠ 0 := by
  classical
  let σf : Fin n ⊕ Fin n → MvPolynomial (Fin n ⊕ Fin n) ℂ :=
    Sum.elim (fun i => MvPolynomial.X (Sum.inl i) + MvPolynomial.C Complex.I * MvPolynomial.X (Sum.inr i))
      (fun i => MvPolynomial.X (Sum.inl i) - MvPolynomial.C Complex.I * MvPolynomial.X (Sum.inr i))
  let τf : Fin n ⊕ Fin n → MvPolynomial (Fin n ⊕ Fin n) ℂ :=
    Sum.elim (fun i => MvPolynomial.C (1 / 2) * (MvPolynomial.X (Sum.inl i) + MvPolynomial.X (Sum.inr i)))
      (fun i => MvPolynomial.C (-Complex.I / 2) * (MvPolynomial.X (Sum.inl i) - MvPolynomial.X (Sum.inr i)))
  set T := MvPolynomial.aeval σf S with hT
  have hIC : (MvPolynomial.C Complex.I * MvPolynomial.C (-Complex.I / 2) :
      MvPolynomial (Fin n ⊕ Fin n) ℂ) = MvPolynomial.C (1 / 2) := by
    rw [← MvPolynomial.C_mul]; congr 1
    rw [mul_div_assoc', mul_neg, Complex.I_mul_I]; ring
  have hhalf : (MvPolynomial.C (1 / 2) + MvPolynomial.C (1 / 2) :
      MvPolynomial (Fin n ⊕ Fin n) ℂ) = 1 := by
    rw [← MvPolynomial.C_add]; norm_num
  have hback : MvPolynomial.aeval τf T = S := by
    rw [hT, MvPolynomial.comp_aeval_apply]
    have : (fun v => MvPolynomial.aeval τf (σf v)) = MvPolynomial.X := by
      funext v
      cases v with
      | inl i =>
        simp only [σf, τf, Sum.elim_inl, map_add, map_mul, MvPolynomial.aeval_X,
          MvPolynomial.aeval_C, Sum.elim_inr, MvPolynomial.algebraMap_eq]
        linear_combination (MvPolynomial.X (Sum.inl i) - MvPolynomial.X (Sum.inr i)) * hIC
          + MvPolynomial.X (Sum.inl i) * hhalf
      | inr i =>
        simp only [σf, τf, Sum.elim_inl, Sum.elim_inr, map_sub, map_mul, MvPolynomial.aeval_X,
          MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
        linear_combination -(MvPolynomial.X (Sum.inl i) - MvPolynomial.X (Sum.inr i)) * hIC
          + MvPolynomial.X (Sum.inr i) * hhalf
    rw [this, MvPolynomial.aeval_X_left_apply]
  have hT0 : T ≠ 0 := fun h => hS (by rw [← hback, h, map_zero])
  by_contra hall
  push Not at hall
  apply hT0
  refine MvPolynomial.eq_zero_of_eval_zero_at_prod_finset T
    (fun _ => (Finset.range (T.totalDegree + 1)).image (fun m : ℕ => (m : ℂ))) ?_ ?_
  · intro i
    rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
    exact Nat.lt_succ_of_le (MvPolynomial.degreeOf_le_totalDegree T i)
  · intro x hx
    have hreal : ∀ v, starRingEnd ℂ (x v) = x v := by
      intro v
      obtain ⟨m, -, hm⟩ := Finset.mem_image.mp (hx v)
      rw [← hm]; simp
    have h := hall (fun i => x (Sum.inl i) + Complex.I * x (Sum.inr i))
    rw [hT, show MvPolynomial.eval x (MvPolynomial.aeval σf S)
        = MvPolynomial.eval (fun v => MvPolynomial.eval x (σf v)) S from
      MvPolynomial.comp_aeval_apply (f := σf) (MvPolynomial.aeval (R := ℂ) x) S]
    have heq : (fun v => MvPolynomial.eval x (σf v))
        = ab (fun i => x (Sum.inl i) + Complex.I * x (Sum.inr i)) := by
      funext v
      cases v with
      | inl i => simp [σf, ab]
      | inr i =>
        simp only [σf, ab, Sum.elim_inr, map_sub, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C,
          Sum.elim_inl, map_add, Complex.conj_I, hreal]
        ring
    rw [heq]
    exact h

end Conformal
end SemialgMoments
