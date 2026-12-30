module

public import SemialgMoments.New.Conseq4

/-!
# Existence of the Jacobi coefficients

`prop4_1` assumes an orthogonal family: it takes the recurrence coefficients `a`, `b` as given,
together with `b_{k+1} ≠ 0` and the orthogonality relations.  For a *positive definite* moment
functional those are not assumptions at all — the coefficients exist, are unique, and satisfy
`b_{k+1} > 0`.  This file constructs them.

Everything here is over `ℝ`, where positive definiteness makes sense, and is transferred to the
complex statement of `Conseq4` at the end.

The construction is the classical one: `p_0 = 1`, and

  `p_{k+2} = (X - a_{k+1}) p_{k+1} - b_{k+1} p_k`,
  `a_k = L(X p_k²) / L(p_k²)`,  `b_{k+1} = L(p_{k+1}²) / L(p_k²)`.

`opoly_orth_pos` is the result: positive definiteness gives `b_{k+1} > 0` and
`L(X^j · opoly a b k) = 0` for `j < k`, which are exactly `prop4_1`'s hypotheses `hb` and
`horth`.
-/

open Polynomial

@[expose] public section
noncomputable section

namespace SemialgMoments.Jacobi

/-! ## The recurrence over a commutative ring -/

/-- The monic polynomials of a three-term recurrence, over any commutative ring. -/
def opolyG {K : Type*} [CommRing K] (a b : ℕ → K) : ℕ → Polynomial K
  | 0 => 1
  | 1 => X - C (a 0)
  | k + 2 => (X - C (a (k + 1))) * opolyG a b (k + 1) - C (b (k + 1)) * opolyG a b k

theorem opoly_eq_opolyG (a b : ℕ → ℂ) : ∀ k, opoly a b k = opolyG a b k
  | 0 => rfl
  | 1 => rfl
  | k + 2 => by
      rw [opoly, opolyG, opoly_eq_opolyG a b (k + 1), opoly_eq_opolyG a b k]

theorem opolyG_monic {K : Type*} [CommRing K] [Nontrivial K] (a b : ℕ → K) :
    ∀ k, (opolyG a b k).Monic ∧ (opolyG a b k).natDegree = k
  | 0 => ⟨monic_one, natDegree_one⟩
  | 1 => ⟨monic_X_sub_C _, natDegree_X_sub_C _⟩
  | k + 2 => by
      obtain ⟨h1, hd1⟩ := opolyG_monic a b (k + 1)
      obtain ⟨h0, hd0⟩ := opolyG_monic a b k
      have hm : ((X - C (a (k + 1))) * opolyG a b (k + 1)).Monic := (monic_X_sub_C _).mul h1
      have hdm : ((X - C (a (k + 1))) * opolyG a b (k + 1)).natDegree = k + 2 := by
        rw [(monic_X_sub_C (a (k+1))).natDegree_mul h1, natDegree_X_sub_C, hd1]
        omega
      have hmd : ((X - C (a (k + 1))) * opolyG a b (k + 1)).degree
          = ((k + 2 : ℕ) : WithBot ℕ) := by
        rw [degree_eq_natDegree hm.ne_zero, hdm]
      have hlt : (C (b (k + 1)) * opolyG a b k).degree < ((X - C (a (k+1))) *
          opolyG a b (k + 1)).degree := by
        have hle : (C (b (k + 1)) * opolyG a b k).degree ≤ ((k : ℕ) : WithBot ℕ) := by
          refine le_trans (le_of_eq (by rw [C_mul'])) (le_trans (degree_smul_le _ _) ?_)
          rw [degree_eq_natDegree h0.ne_zero, hd0]
        rw [hmd]
        exact lt_of_le_of_lt hle (by exact_mod_cast (by omega : k < k + 2))
      have heq : opolyG a b (k + 2)
          = (X - C (a (k + 1))) * opolyG a b (k + 1) - C (b (k + 1)) * opolyG a b k := rfl
      refine ⟨?_, ?_⟩
      · rw [heq]; exact hm.sub_of_left hlt
      · refine natDegree_eq_of_degree_eq_some ?_
        rw [heq, degree_sub_eq_left_of_degree_lt hlt, hmd]

/-! ## Positive definite functionals -/

variable (L : Polynomial ℝ →ₗ[ℝ] ℝ)

/-- `L` is positive definite: `L(p²) > 0` for every non-zero `p`. -/
def PosDef : Prop := ∀ p : Polynomial ℝ, p ≠ 0 → 0 < L (p * p)

/-- The pair `(p_k, p_{k+1})`, built by the classical recursion. -/
def opAux : ℕ → Polynomial ℝ × Polynomial ℝ
  | 0 => (1, X - C (L X / L 1))
  | k + 1 =>
    ((opAux k).2,
      (X - C (L (X * (opAux k).2 * (opAux k).2) / L ((opAux k).2 * (opAux k).2))) * (opAux k).2 -
        C (L ((opAux k).2 * (opAux k).2) / L ((opAux k).1 * (opAux k).1)) * (opAux k).1)

/-- The `k`-th orthogonal polynomial of `L`, monic of degree `k`. -/
def opP (k : ℕ) : Polynomial ℝ := (opAux L k).1

/-- The diagonal recurrence coefficient `a_k = L(X p_k²) / L(p_k²)`. -/
def opA (k : ℕ) : ℝ := L (X * opP L k * opP L k) / L (opP L k * opP L k)

/-- The off-diagonal recurrence coefficient `b_{k+1} = L(p_{k+1}²) / L(p_k²)`. -/
def opB : ℕ → ℝ
  | 0 => 0
  | k + 1 => L (opP L (k + 1) * opP L (k + 1)) / L (opP L k * opP L k)

theorem opP_zero : opP L 0 = 1 := rfl

theorem opP_succ_eq (k : ℕ) : opP L (k + 1) = (opAux L k).2 := rfl

theorem opP_one : opP L 1 = X - C (opA L 0) := by
  rw [opP_succ_eq, opA, opP_zero]
  norm_num
  rfl

theorem opP_add_two (k : ℕ) :
    opP L (k + 2) = (X - C (opA L (k + 1))) * opP L (k + 1) - C (opB L (k + 1)) * opP L k := rfl

/-- `p_k` is the monic polynomial attached to the coefficients `a`, `b`. -/
theorem opP_eq_opolyG : ∀ k, opP L k = opolyG (opA L) (opB L) k
  | 0 => rfl
  | 1 => by rw [opP_one, opolyG]
  | k + 2 => by
      rw [opP_add_two, opolyG, opP_eq_opolyG (k + 1), opP_eq_opolyG k]

theorem opP_monic (k : ℕ) : (opP L k).Monic ∧ (opP L k).natDegree = k := by
  rw [opP_eq_opolyG]; exact opolyG_monic _ _ k

theorem opP_ne_zero (k : ℕ) : opP L k ≠ 0 := (opP_monic L k).1.ne_zero

theorem opP_degree (k : ℕ) : (opP L k).degree = k := by
  rw [Polynomial.degree_eq_natDegree (opP_ne_zero L k), (opP_monic L k).2]

variable {L}

theorem opP_sq_pos (hpd : PosDef L) (k : ℕ) : 0 < L (opP L k * opP L k) :=
  hpd _ (opP_ne_zero L k)

/-! ## Orthogonality -/

/-- Given orthogonality against `p_0, …, p_{k-1}`, the family `p_k` is orthogonal to *every*
polynomial of degree `< k`.  No positivity is needed here. -/
theorem opP_orth_poly {k : ℕ} (hk : ∀ j < k, L (opP L j * opP L k) = 0) :
    ∀ (n : ℕ) (q : Polynomial ℝ), q.natDegree ≤ n → q.degree < (k : ℕ) →
      L (q * opP L k) = 0 := by
  intro n
  induction n with
  | zero =>
      intro q hq hdq
      rcases eq_or_ne q 0 with rfl | hq0
      · simp
      have hc : q.coeff 0 ≠ 0 := by
        intro h
        exact hq0 (by rw [Polynomial.eq_C_of_natDegree_le_zero hq, h, map_zero])
      have hk0 : 0 < k := by
        by_contra hk0
        push Not at hk0
        have : k = 0 := Nat.le_zero.1 hk0
        subst this
        rw [Polynomial.eq_C_of_natDegree_le_zero hq, Polynomial.degree_C hc] at hdq
        simp at hdq
      have h0 : L (opP L k) = 0 := by
        have := hk 0 hk0
        rwa [opP_zero, one_mul] at this
      rw [Polynomial.eq_C_of_natDegree_le_zero hq, Polynomial.C_mul', map_smul, smul_eq_mul,
        h0, mul_zero]
  | succ n ihn =>
      intro q hq hdq
      rcases eq_or_ne q 0 with rfl | hq0
      · simp
      by_cases hqn : q.natDegree ≤ n
      · exact ihn q hqn hdq
      push Not at hqn
      have hqd : q.natDegree = n + 1 := le_antisymm hq hqn
      have hqdeg : q.degree = ((n + 1 : ℕ) : WithBot ℕ) := by
        rw [Polynomial.degree_eq_natDegree hq0, hqd]
      set c := q.leadingCoeff with hc
      have hc0 : c ≠ 0 := Polynomial.leadingCoeff_ne_zero.2 hq0
      have hmon := (opP_monic L (n + 1)).1
      have hCd : (Polynomial.C c * opP L (n + 1)).degree = ((n + 1 : ℕ) : WithBot ℕ) := by
        rw [Polynomial.degree_C_mul (a := c) hc0, opP_degree]
      have hCne : Polynomial.C c * opP L (n + 1) ≠ 0 :=
        mul_ne_zero (Polynomial.C_ne_zero.2 hc0) (opP_ne_zero L (n + 1))
      have hClc : (Polynomial.C c * opP L (n + 1)).leadingCoeff = c := by
        rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, hmon.leadingCoeff, mul_one]
      have hrd : (q - Polynomial.C c * opP L (n + 1)).degree < ((n + 1 : ℕ) : WithBot ℕ) := by
        have := Polynomial.degree_sub_lt_left (hqdeg.trans hCd.symm) hq0 (by rw [hClc])
        rwa [hqdeg] at this
      have hnk : n + 1 < k := by
        have : ((n + 1 : ℕ) : WithBot ℕ) < ((k : ℕ) : WithBot ℕ) := hqdeg ▸ hdq
        exact_mod_cast this
      have hr1 : (q - Polynomial.C c * opP L (n + 1)).natDegree ≤ n := by
        rcases eq_or_ne (q - Polynomial.C c * opP L (n + 1)) 0 with h0 | h0
        · simp [h0]
        · exact Nat.lt_succ_iff.1 ((Polynomial.natDegree_lt_iff_degree_lt h0).2 hrd)
      have hr2 : (q - Polynomial.C c * opP L (n + 1)).degree < ((k : ℕ) : WithBot ℕ) := by
        refine lt_of_lt_of_le hrd ?_
        exact_mod_cast hnk.le
      have hsplit : q = Polynomial.C c * opP L (n + 1) + (q - Polynomial.C c * opP L (n + 1)) := by
        ring
      rw [hsplit, add_mul, map_add, ihn _ hr1 hr2, add_zero, mul_assoc, Polynomial.C_mul',
        map_smul, smul_eq_mul, hk (n + 1) hnk, mul_zero]

/-- Orthogonality against the earlier members of the family. -/
theorem opP_orth (hpd : PosDef L) : ∀ k, ∀ j < k, L (opP L j * opP L k) = 0 := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k IH =>
    match k with
    | 0 => omega
    | 1 =>
        intro j hj
        interval_cases j
        have h1 : L 1 ≠ 0 := by
          have := hpd 1 one_ne_zero
          rw [one_mul] at this
          exact this.ne'
        have hC : ∀ x : ℝ, L (Polynomial.C x) = x * L 1 := by
          intro x
          rw [show (Polynomial.C x : Polynomial ℝ) = x • (1 : Polynomial ℝ) by
            rw [← Polynomial.C_mul', mul_one], map_smul, smul_eq_mul]
        have hA0 : opA L 0 = L Polynomial.X / L 1 := by
          rw [opA, opP_zero]; norm_num
        rw [opP_zero, one_mul, opP_one, map_sub, hC, hA0, div_mul_cancel₀ _ h1, sub_self]
    | (k + 2) =>
        have IH1 := IH (k + 1) (by omega)
        have IH0 := IH k (by omega)
        have low1 := opP_orth_poly IH1
        have hsq1 : L (opP L (k + 1) * opP L (k + 1)) ≠ 0 := (opP_sq_pos hpd (k + 1)).ne'
        have hsq0 : L (opP L k * opP L k) ≠ 0 := (opP_sq_pos hpd k).ne'
        -- the expansion of `L (p_j * p_{k+2})`
        have hexp : ∀ j : ℕ, L (opP L j * opP L (k + 2)) =
            L (Polynomial.X * opP L j * opP L (k + 1)) -
              opA L (k + 1) * L (opP L j * opP L (k + 1)) -
              opB L (k + 1) * L (opP L j * opP L k) := by
          intro j
          have hpoly : opP L j * opP L (k + 2) =
              Polynomial.X * opP L j * opP L (k + 1) -
                Polynomial.C (opA L (k + 1)) * (opP L j * opP L (k + 1)) -
                Polynomial.C (opB L (k + 1)) * (opP L j * opP L k) := by
            rw [opP_add_two]; ring
          rw [hpoly, map_sub, map_sub, Polynomial.C_mul', map_smul, smul_eq_mul,
            Polynomial.C_mul', map_smul, smul_eq_mul]
        intro j hj
        rcases lt_trichotomy j k with hjk | hjk | hjk
        · -- `j < k`
          rw [hexp j]
          have h1 : L (Polynomial.X * opP L j * opP L (k + 1)) = 0 := by
            refine low1 (j + 1) _ ?_ ?_
            · rcases eq_or_ne (Polynomial.X * opP L j) 0 with h0 | h0
              · simp [h0]
              · refine Nat.lt_succ_iff.1 ((Polynomial.natDegree_lt_iff_degree_lt h0).2 ?_)
                rw [Polynomial.degree_mul, Polynomial.degree_X, opP_degree]
                exact_mod_cast by push_cast; omega
            · rw [Polynomial.degree_mul, Polynomial.degree_X, opP_degree]
              exact_mod_cast by push_cast; omega
          rw [h1, IH1 j (by omega), IH0 j hjk, mul_zero, mul_zero, sub_zero, sub_zero]
        · -- `j = k`
          rw [hjk, hexp k]
          have hXd : (Polynomial.X * opP L k).degree = ((k + 1 : ℕ) : WithBot ℕ) := by
            rw [Polynomial.degree_mul, Polynomial.degree_X, opP_degree]
            push_cast; ring
          have hXm : (Polynomial.X * opP L k).Monic := Polynomial.monic_X.mul (opP_monic L k).1
          have hdiff : (Polynomial.X * opP L k - opP L (k + 1)).degree
              < ((k + 1 : ℕ) : WithBot ℕ) := by
            have := Polynomial.degree_sub_lt_left (hXd.trans (opP_degree L (k + 1)).symm)
              hXm.ne_zero
              (by rw [hXm.leadingCoeff, (opP_monic L (k + 1)).1.leadingCoeff])
            rwa [hXd] at this
          have h1 : L (Polynomial.X * opP L k * opP L (k + 1)) =
              L (opP L (k + 1) * opP L (k + 1)) := by
            have h0 := low1 (Polynomial.X * opP L k - opP L (k + 1)).natDegree _ le_rfl hdiff
            rw [sub_mul, map_sub, sub_eq_zero] at h0
            exact h0
          rw [h1, IH1 k (by omega), mul_zero, sub_zero, opB]
          field_simp
          ring
        · -- `j = k + 1`
          have hjk' : j = k + 1 := by omega
          rw [hjk', hexp (k + 1), mul_comm (opP L (k + 1)) (opP L k), IH1 k (by omega),
            mul_zero, sub_zero, opA]
          field_simp
          ring

/-- The off-diagonal coefficients are strictly positive. -/
theorem opB_pos (hpd : PosDef L) (k : ℕ) : 0 < opB L (k + 1) := by
  rw [opB]
  exact div_pos (opP_sq_pos hpd (k + 1)) (opP_sq_pos hpd k)

/-- Orthogonality against the monomials of lower degree. -/
theorem opP_orth_X (hpd : PosDef L) (k j : ℕ) (hj : j < k) :
    L (Polynomial.X ^ j * opP L k) = 0 := by
  refine opP_orth_poly (opP_orth hpd k) j _ ?_ ?_
  · simpa using Polynomial.natDegree_X_pow_le j
  · rw [Polynomial.degree_X_pow]
    exact_mod_cast Nat.cast_lt.2 hj

/-! ## Transfer to the complex statement of `Conseq4` -/

section Transfer

/-- The moment functional of a real moment sequence. -/
def momLR (M : ℕ → ℝ) : Polynomial ℝ →ₗ[ℝ] ℝ :=
  Polynomial.lsum fun n => LinearMap.toSpanSingleton ℝ ℝ (M n)

theorem momLR_C_mul_X_pow (M : ℕ → ℝ) (c : ℝ) (m : ℕ) :
    momLR M (Polynomial.C c * Polynomial.X ^ m) = c * M m := by
  rw [Polynomial.C_mul_X_pow_eq_monomial, momLR, Polynomial.lsum_apply]
  exact Polynomial.sum_monomial_index _ _ (map_zero _)

theorem momL_map (M : ℕ → ℝ) (q : Polynomial ℝ) :
    momL (fun m => ((M m : ℝ) : ℂ)) (q.map (algebraMap ℝ ℂ)) = ((momLR M q : ℝ) : ℂ) := by
  induction q using Polynomial.induction_on' with
  | add p r hp hr => rw [Polynomial.map_add, map_add, map_add, hp, hr, Complex.ofReal_add]
  | monomial n c =>
      rw [Polynomial.map_monomial, ← Polynomial.C_mul_X_pow_eq_monomial,
        ← Polynomial.C_mul_X_pow_eq_monomial, momL_C_mul_X_pow, momLR_C_mul_X_pow]
      simp [Complex.ofReal_mul, mul_comm]

theorem opolyG_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (a b : ℕ → R) :
    ∀ k, (opolyG a b k).map φ = opolyG (fun i => φ (a i)) (fun i => φ (b i)) k
  | 0 => by simp [opolyG]
  | 1 => by simp [opolyG]
  | k + 2 => by
      rw [opolyG, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_mul,
        Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, Polynomial.map_C,
        opolyG_map φ a b (k + 1), opolyG_map φ a b k, opolyG]

variable {M : ℕ → ℝ}

/-- **The Jacobi coefficients exist.**  For a positive definite real moment functional the
recurrence coefficients `a = opA`, `b = opB` satisfy `b_{k+1} ≠ 0` and the orthogonality
relations assumed by `prop4_1` — they are not extra hypotheses. -/
theorem opoly_orth_pos (hpd : PosDef (momLR M)) :
    (∀ k, ((opB (momLR M) (k + 1) : ℝ) : ℂ) ≠ 0) ∧
      (∀ k j, j < k → momL (fun m => ((M m : ℝ) : ℂ))
        (Polynomial.X ^ j * opoly (fun i => ((opA (momLR M) i : ℝ) : ℂ))
          (fun i => ((opB (momLR M) i : ℝ) : ℂ)) k) = 0) := by
  refine ⟨fun k => ?_, fun k j hj => ?_⟩
  · exact_mod_cast (opB_pos hpd k).ne'
  · have hmap : Polynomial.X ^ j * opoly (fun i => ((opA (momLR M) i : ℝ) : ℂ))
        (fun i => ((opB (momLR M) i : ℝ) : ℂ)) k
        = (Polynomial.X ^ j * opP (momLR M) k).map (algebraMap ℝ ℂ) := by
      rw [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X, opoly_eq_opolyG,
        opP_eq_opolyG, opolyG_map]
      rfl
    rw [hmap, momL_map, opP_orth_X hpd k j hj, Complex.ofReal_zero]

/-- **Proposition 4(1) for a positive definite moment functional.**  `prop4_1` takes the
recurrence coefficients and their orthogonality as hypotheses.  When the moment sequence of the
polytope pair is real and its moment functional is positive definite — the classical setting of
orthogonal polynomials — the coefficients are *constructed* (`opA`, `opB`), `b_{k+1} > 0` is
automatic, and the orthogonality relations are theorems.  Only positive definiteness is assumed. -/
theorem prop4_1_posDef {n : ℕ} {A : Set (Fin n → ℝ)} (hA : IsPolytopeUnion A)
    (f h : MvPolynomial (Fin n) ℂ) (hf : ∀ c, f ≠ MvPolynomial.C c)
    (h0 : ∫ x in A, evR h x ≠ 0)
    (hM : ∀ m, ((M m : ℝ) : ℂ) = ∫ x in A, evR f x ^ m * evR h x)
    (hpd : PosDef (momLR M)) :
    ¬ ∃ p k₀, 0 < p ∧ ∀ k ≥ k₀,
      opA (momLR M) (k + p) = opA (momLR M) k ∧ opB (momLR M) (k + p) = opB (momLR M) k := by
  obtain ⟨hb, horth⟩ := opoly_orth_pos hpd
  rintro ⟨p, k₀, hp, hper⟩
  refine prop4_1 hA f h hf h0 (a := fun i => ((opA (momLR M) i : ℝ) : ℂ))
    (b := fun i => ((opB (momLR M) i : ℝ) : ℂ)) hb ?_ ⟨p, k₀, hp, fun k hk => ?_⟩
  · intro k j hj
    have hk := horth k j hj
    rwa [funext hM] at hk
  · exact ⟨by exact_mod_cast (hper k hk).1, by exact_mod_cast (hper k hk).2⟩

end Transfer

end SemialgMoments.Jacobi
