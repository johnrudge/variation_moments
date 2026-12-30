module

public import SemialgMoments.New.Conseq1

/-!
# Proposition 4: eventually periodic recurrence coefficients

For a moment sequence `M` (with `M_0 ≠ 0`) and coefficients `a_k, b_k` (`b_k ≠ 0` for `k ≥ 1`) such
that the monic polynomials `P_0 = 1`, `P_1 = X - a_0`, `P_{k+1} = (X - a_k) P_k - b_k P_{k-1}` are
orthogonal for the moment functional (`L(X^j P_k) = 0` for `j < k`), eventual periodicity of
`(a_k, b_k)` forces `Σ M_m t^m` to be algebraic over `ℂ(t)` (`periodic_algebraic`).

The proof is a formal version of the continued fraction argument: the remainders
`ε_k = Q_k G - R_k` (`Q_k` the reversed `P_k`) satisfy the three-term recurrence and
`ε_k = t^{2k} η_k` with `η_k(0) = M_0 b_1 ⋯ b_k`; the Casoratian `η_k η_{k+p-1} - η_{k+p} η_{k-1}`
is divisible by all powers of `t`, which gives a quadratic relation between `ε_K` and `ε_{K-1}`,
transported down to `G`.

* `prop4_1`: for polynomial pairs on polytopes the recurrence coefficients are not eventually
  periodic.
* `prop4_2`: the spectral moments `⟨e_0, J^m e_0⟩` of an eventually periodic Jacobi operator with
  algebraic entries are not the moments of a semialgebraic pair.
-/

open Problem26

@[expose] public section
noncomputable section

namespace SemialgMoments.Jacobi

open PowerSeries

/-- The monic polynomials of the three-term recurrence. -/
def opoly (a b : ℕ → ℂ) : ℕ → Polynomial ℂ
  | 0 => 1
  | 1 => Polynomial.X - Polynomial.C (a 0)
  | k + 2 => (Polynomial.X - Polynomial.C (a (k + 1))) * opoly a b (k + 1) -
      Polynomial.C (b (k + 1)) * opoly a b k

/-- `1 - a_k t`. -/
def cc (a : ℕ → ℂ) (k : ℕ) : Polynomial ℂ := 1 - Polynomial.C (a k) * Polynomial.X

/-- `b_k t²`. -/
def dd (b : ℕ → ℂ) (k : ℕ) : Polynomial ℂ := Polynomial.C (b k) * Polynomial.X ^ 2

theorem coe_cc (a : ℕ → ℂ) (k : ℕ) : (cc a k : ℂ⟦X⟧) = 1 - C (a k) * X := by
  simp [cc]

theorem coe_dd (b : ℕ → ℂ) (k : ℕ) : (dd b k : ℂ⟦X⟧) = C (b k) * X ^ 2 := by
  simp [dd]

/-- The remainders `ε_k`. -/
def eps (M a b : ℕ → ℂ) : ℕ → ℂ⟦X⟧
  | 0 => mk M
  | 1 => (cc a 0 : ℂ⟦X⟧) * mk M - C (M 0)
  | k + 2 => (cc a (k + 1) : ℂ⟦X⟧) * eps M a b (k + 1) - (dd b (k + 1) : ℂ⟦X⟧) * eps M a b k

/-- The reversed polynomials `Q_k`. -/
def qs (a b : ℕ → ℂ) : ℕ → ℂ⟦X⟧
  | 0 => 1
  | 1 => (cc a 0 : ℂ⟦X⟧)
  | k + 2 => (cc a (k + 1) : ℂ⟦X⟧) * qs a b (k + 1) - (dd b (k + 1) : ℂ⟦X⟧) * qs a b k

theorem constantCoeff_qs (a b : ℕ → ℂ) : ∀ k, constantCoeff (qs a b k) = 1
  | 0 => by simp [qs]
  | 1 => by simp [qs, coe_cc]
  | k + 2 => by
    rw [qs, map_sub, map_mul, map_mul, constantCoeff_qs a b (k + 1), constantCoeff_qs a b k,
      coe_cc, coe_dd]
    simp

/-! ## The transfer coefficients -/

/-- `s_{K+n} = A_n s_K + B_n s_{K-1}` for solutions of the recurrence (`K = j + 1`). -/
def tr (a b : ℕ → ℂ) (j : ℕ) : ℕ → Polynomial ℂ × Polynomial ℂ
  | 0 => (1, 0)
  | 1 => (cc a (j + 1), -dd b (j + 1))
  | n + 2 => (cc a (j + n + 2) * (tr a b j (n + 1)).1 - dd b (j + n + 2) * (tr a b j n).1,
      cc a (j + n + 2) * (tr a b j (n + 1)).2 - dd b (j + n + 2) * (tr a b j n).2)

theorem transfer (a b : ℕ → ℂ) (s : ℕ → ℂ⟦X⟧)
    (hs : ∀ k, s (k + 2) = (cc a (k + 1) : ℂ⟦X⟧) * s (k + 1) - (dd b (k + 1) : ℂ⟦X⟧) * s k)
    (j : ℕ) : ∀ n, s (j + 1 + n) = ((tr a b j n).1 : ℂ⟦X⟧) * s (j + 1) +
      ((tr a b j n).2 : ℂ⟦X⟧) * s j := by
  suffices h : ∀ n, (s (j + 1 + n) = ((tr a b j n).1 : ℂ⟦X⟧) * s (j + 1) +
      ((tr a b j n).2 : ℂ⟦X⟧) * s j) ∧ (s (j + 1 + (n + 1)) = ((tr a b j (n + 1)).1 : ℂ⟦X⟧) *
        s (j + 1) + ((tr a b j (n + 1)).2 : ℂ⟦X⟧) * s j) from fun n => (h n).1
  intro n
  induction n with
  | zero =>
    refine ⟨by simp [tr], ?_⟩
    rw [hs j]; simp [tr]; ring
  | succ n ih =>
    refine ⟨ih.2, ?_⟩
    rw [show j + 1 + (n + 1 + 1) = (j + n + 1) + 2 by ring, hs, show j + n + 1 + 1 = j + 1 + (n + 1)
      by ring, ih.2, show j + n + 1 = j + 1 + n by ring, ih.1]
    simp only [tr, Polynomial.coe_sub, Polynomial.coe_mul]
    rw [show j + 1 + (n + 1) = j + n + 2 by ring]
    ring

/-! ## Coefficients of the remainders -/

variable {M a b : ℕ → ℂ}

theorem coeff_eps (horth : ∀ k j, j < k → momL M (Polynomial.X ^ j * opoly a b k) = 0) :
    ∀ k n, coeff n (eps M a b k) =
      if k ≤ n then momL M (Polynomial.X ^ (n - k) * opoly a b k) else 0 := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  match k with
  | 0 =>
    intro n
    simp [eps, opoly, momL_X_pow]
  | 1 =>
    intro n
    rcases n with _ | n
    · simp [eps, coe_cc]
    · simp only [eps, coe_cc, opoly, sub_mul, one_mul, map_sub, coeff_mk, mul_assoc,
        coeff_C_mul, coeff_succ_X_mul, coeff_C, Nat.succ_ne_zero, ↓reduceIte, sub_zero,
        Nat.le_add_left, Nat.add_sub_cancel, mul_sub, map_sub]
      rw [← pow_succ, momL_X_pow, mul_comm (Polynomial.X ^ n), momL_C_mul_X_pow, mul_comm]
  | k + 2 =>
    intro n
    have e1 := ih (k + 1) (by omega)
    have e0 := ih k (by omega)
    have hform : coeff n (eps M a b (k + 2)) = coeff n (eps M a b (k + 1)) -
        a (k + 1) * (if 1 ≤ n then coeff (n - 1) (eps M a b (k + 1)) else 0) -
        b (k + 1) * (if 2 ≤ n then coeff (n - 2) (eps M a b k) else 0) := by
      rw [eps, coe_cc, coe_dd, sub_mul, one_mul, mul_assoc, mul_assoc, map_sub, map_sub,
        coeff_C_mul, coeff_C_mul, coeff_X_pow_mul',
        show (X : ℂ⟦X⟧) * eps M a b (k + 1) = X ^ 1 * eps M a b (k + 1) by rw [pow_one],
        coeff_X_pow_mul']
    rw [hform, e1, e1, e0]
    have hP : opoly a b (k + 2) = Polynomial.X * opoly a b (k + 1) -
        Polynomial.C (a (k + 1)) * opoly a b (k + 1) - Polynomial.C (b (k + 1)) * opoly a b k := by
      rw [opoly, sub_mul]
    rcases Nat.lt_or_ge n (k + 1) with hn | hn
    · split_ifs <;> first | omega | simp
    rcases Nat.lt_or_ge n (k + 2) with hn' | hn'
    · obtain rfl : n = k + 1 := by omega
      have h0 := horth (k + 1) 0 (by omega)
      rw [pow_zero, one_mul] at h0
      split_ifs <;> first | omega | simp [h0]
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn'
      have h1 : k + 1 ≤ k + 2 + m := by omega
      have h2 : k + 1 ≤ k + 2 + m - 1 := by omega
      have h3 : k ≤ k + 2 + m - 2 := by omega
      have h4 : 1 ≤ k + 2 + m := by omega
      have h5 : 2 ≤ k + 2 + m := by omega
      simp only [h1, h2, h3, h4, h5, le_add_iff_nonneg_right, zero_le, ↓reduceIte]
      rw [show k + 2 + m - (k + 1) = m + 1 by omega, show k + 2 + m - 1 - (k + 1) = m by omega,
        show k + 2 + m - 2 - k = m by omega, show k + 2 + m - (k + 2) = m by omega, hP]
      rw [mul_sub, mul_sub, map_sub, map_sub, pow_succ, mul_assoc, ← mul_assoc _ (Polynomial.C _),
        mul_comm _ (Polynomial.C _), mul_assoc, ← mul_assoc _ (Polynomial.C (b (k + 1))),
        mul_comm _ (Polynomial.C (b (k + 1))), mul_assoc, Polynomial.C_mul', Polynomial.C_mul',
        map_smul, map_smul, smul_eq_mul, smul_eq_mul]

theorem X_mul_opoly (a b : ℕ → ℂ) (k : ℕ) : Polynomial.X * opoly a b (k + 1) =
    opoly a b (k + 2) + Polynomial.C (a (k + 1)) * opoly a b (k + 1) +
      Polynomial.C (b (k + 1)) * opoly a b k := by
  rw [opoly]; ring

/-- `h_k = L(X^k P_k)`, which equals `M_0 b_1 ⋯ b_k`. -/
theorem hk_ne_zero (hM0 : M 0 ≠ 0) (hb : ∀ k, b (k + 1) ≠ 0)
    (horth : ∀ k j, j < k → momL M (Polynomial.X ^ j * opoly a b k) = 0) :
    ∀ k, momL M (Polynomial.X ^ k * opoly a b k) ≠ 0
  | 0 => by
    have := momL_X_pow M 0
    rw [pow_zero] at this
    simpa [opoly, this] using hM0
  | k + 1 => by
    have h1 : momL M (Polynomial.X ^ (k + 1) * opoly a b (k + 1)) =
        b (k + 1) * momL M (Polynomial.X ^ k * opoly a b k) := by
      rw [pow_succ, mul_assoc, X_mul_opoly, mul_add, mul_add, map_add, map_add,
        horth (k + 2) k (by omega), ← mul_assoc, mul_comm (Polynomial.X ^ k), mul_assoc,
        Polynomial.C_mul', map_smul, horth (k + 1) k (by omega), smul_zero, zero_add, zero_add,
        ← mul_assoc, mul_comm (Polynomial.X ^ k), mul_assoc, Polynomial.C_mul', map_smul,
        smul_eq_mul]
    rw [h1]
    exact mul_ne_zero (hb k) (hk_ne_zero hM0 hb horth k)

/-- `ε_k = t^{2k} η_k` with `η_k(0) = h_k ≠ 0`. -/
theorem exists_eta (hM0 : M 0 ≠ 0) (hb : ∀ k, b (k + 1) ≠ 0)
    (horth : ∀ k j, j < k → momL M (Polynomial.X ^ j * opoly a b k) = 0) (k : ℕ) :
    ∃ η : ℂ⟦X⟧, eps M a b k = X ^ (2 * k) * η ∧ constantCoeff η ≠ 0 := by
  have hc := coeff_eps horth k
  obtain ⟨η, hη⟩ : X ^ (2 * k) ∣ eps M a b k := by
    rw [X_pow_dvd_iff]
    intro n hn
    rw [hc]
    split_ifs with h
    · exact horth k (n - k) (by omega)
    · rfl
  refine ⟨η, hη, ?_⟩
  have := hc (2 * k)
  rw [hη, coeff_X_pow_mul'] at this
  simp only [le_refl, ↓reduceIte, Nat.sub_self, coeff_zero_eq_constantCoeff,
    show k ≤ 2 * k by omega, show 2 * k - k = k by omega] at this
  rw [this]
  exact hk_ne_zero hM0 hb horth k

/-! ## Quadratic relations -/

/-- A nonzero homogeneous quadratic relation `α x² + β x y + γ y² = 0` over `ℂ[t]`. -/
def Rel (x y : ℂ⟦X⟧) : Prop := ∃ α β γ : Polynomial ℂ, ¬ (α = 0 ∧ β = 0 ∧ γ = 0) ∧
  (α : ℂ⟦X⟧) * x ^ 2 + (β : ℂ⟦X⟧) * x * y + (γ : ℂ⟦X⟧) * y ^ 2 = 0

theorem Rel.step {x y : ℂ⟦X⟧} {c d : Polynomial ℂ} (hd : d ≠ 0)
    (h : Rel ((c : ℂ⟦X⟧) * x - (d : ℂ⟦X⟧) * y) x) : Rel x y := by
  obtain ⟨α, β, γ, hne, hrel⟩ := h
  refine ⟨α * c ^ 2 + β * c + γ, -(α * c * d) - α * c * d - β * d, α * d ^ 2, ?_, ?_⟩
  · rintro ⟨h1, h2, h3⟩
    have hα : α = 0 := by simpa [hd] using h3
    subst hα
    have hβ : β = 0 := by simpa [hd] using h2
    subst hβ
    exact hne ⟨rfl, rfl, by simpa using h1⟩
  · push_cast
    linear_combination hrel

theorem Rel.algebraic {G : ℂ⟦X⟧} {c : Polynomial ℂ} {m : ℂ} (hm : m ≠ 0)
    (h : Rel ((c : ℂ⟦X⟧) * G - C m) G) : IsAlgebraic (Polynomial ℂ) G := by
  obtain ⟨α, β, γ, hne, hrel⟩ := h
  refine ⟨Polynomial.C (α * c ^ 2 + β * c + γ) * Polynomial.X ^ 2 +
    Polynomial.C (-(α * c * Polynomial.C m) - α * c * Polynomial.C m - β * Polynomial.C m) * Polynomial.X +
    Polynomial.C (α * Polynomial.C m ^ 2), ?_, ?_⟩
  · intro h0
    have h00 := congrArg (fun p => Polynomial.coeff p 0) h0
    have h01 := congrArg (fun p => Polynomial.coeff p 1) h0
    have h02 := congrArg (fun p => Polynomial.coeff p 2) h0
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X,
      Polynomial.coeff_C, Polynomial.coeff_zero] at h00 h01 h02
    norm_num at h00 h01 h02
    have hα : α = 0 := by simpa [hm] using h00
    subst hα
    have hβ : β = 0 := by simpa [hm] using h01
    subst hβ
    exact hne ⟨rfl, rfl, by simpa using h02⟩
  · simp only [map_add, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
      PS.algebraMap_poly, Algebra.algebraMap_self, Polynomial.map_id]
    push_cast
    linear_combination hrel

/-! ## The main theorem -/

/-- **Eventually periodic recurrence coefficients give an algebraic moment series.** -/
theorem periodic_algebraic (hM0 : M 0 ≠ 0) (hb : ∀ k, b (k + 1) ≠ 0)
    (horth : ∀ k j, j < k → momL M (Polynomial.X ^ j * opoly a b k) = 0) {p k₀ : ℕ} (hp : 0 < p)
    (hper : ∀ k ≥ k₀, a (k + p) = a k ∧ b (k + p) = b k) :
    IsAlgebraic (Polynomial ℂ) (mk M) := by
  choose η hη hη0 using exists_eta hM0 hb horth
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  set ε := eps M a b
  have hε : ∀ k, ε (k + 2) = (cc a (k + 1) : ℂ⟦X⟧) * ε (k + 1) - (dd b (k + 1) : ℂ⟦X⟧) * ε k :=
    fun k => rfl
  have hqs : ∀ k, qs a b (k + 2) = (cc a (k + 1) : ℂ⟦X⟧) * qs a b (k + 1) -
      (dd b (k + 1) : ℂ⟦X⟧) * qs a b k := fun k => rfl
  -- the recurrence for `η`
  have hηrec : ∀ k, X ^ 2 * η (k + 2) = (cc a (k + 1) : ℂ⟦X⟧) * η (k + 1) - C (b (k + 1)) * η k := by
    intro k
    have h := hε k
    rw [hη (k + 2), hη (k + 1), hη k, coe_dd] at h
    apply mul_left_cancel₀ (pow_ne_zero (2 * k + 2) (X_ne_zero (R := ℂ)))
    linear_combination h
  -- the Casoratian
  set Δ : ℕ → ℂ⟦X⟧ := fun j => η (j + 1) * η (j + 1 + q) - η (j + q + 2) * η j
  have hΔ : ∀ j ≥ k₀, X ^ 2 * Δ (j + 1) = C (b (j + 1)) * Δ j := by
    intro j hj
    obtain ⟨ha', hb'⟩ := hper (j + 1) (by omega)
    have r1 := hηrec j
    have r2 := hηrec (j + 1 + q)
    rw [show j + 1 + q + 1 = j + 1 + (q + 1) by ring, hb'] at r2
    have hcc : cc a (j + 1 + (q + 1)) = cc a (j + 1) := by rw [cc, cc, ha']
    rw [hcc] at r2
    simp only [Δ]
    rw [show j + 1 + 1 + q = j + 1 + q + 1 by ring, show j + 1 + q + 2 = j + 1 + q + 1 + 1 by ring,
      show j + q + 2 = j + 1 + q + 1 by ring]
    rw [show j + 1 + q + 1 + 1 = j + 1 + q + 2 by ring, show j + 1 + 1 = j + 2 by ring] at *
    linear_combination (η (j + 1 + q + 1)) * r1 - η (j + 1) * r2
  have hΔ0 : Δ k₀ = 0 := by
    have hdiv : ∀ n, ∀ j ≥ k₀, X ^ (2 * n) ∣ Δ j := by
      intro n
      induction n with
      | zero => intro j _; simp
      | succ n ih =>
        intro j hj
        obtain ⟨u, hu⟩ := ih (j + 1) (by omega)
        refine ⟨C (b (j + 1))⁻¹ * u, ?_⟩
        have h1 := hΔ j hj
        rw [hu] at h1
        have h2 : Δ j = C (b (j + 1))⁻¹ * (C (b (j + 1)) * Δ j) := by
          rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ (hb j), map_one, one_mul]
        rw [h2, ← h1]
        ring
    ext m
    rw [map_zero]
    have := hdiv (m + 1) k₀ le_rfl
    rw [X_pow_dvd_iff] at this
    exact this m (by omega)
  -- the quadratic relation between `ε (k₀ + 1)` and `ε k₀`
  have htr := transfer a b ε hε k₀
  have htrQ := transfer a b (qs a b) hqs k₀
  set A := tr a b k₀
  have hmain : ε (k₀ + 1) * ε (k₀ + 1 + q) = ε (k₀ + 1 + (q + 1)) * ε k₀ := by
    have h1 : η (k₀ + 1) * η (k₀ + 1 + q) = η (k₀ + q + 2) * η k₀ := sub_eq_zero.1 hΔ0
    rw [hη (k₀ + 1), hη (k₀ + 1 + q), hη (k₀ + 1 + (q + 1)), hη k₀,
      show k₀ + 1 + (q + 1) = k₀ + q + 2 by ring]
    linear_combination (X ^ (2 * (k₀ + 1)) * X ^ (2 * (k₀ + 1 + q))) * h1
  have hrel : Rel (ε (k₀ + 1)) (ε k₀) := by
    refine ⟨(A q).1, (A q).2 - (A (q + 1)).1, -(A (q + 1)).2, ?_, ?_⟩
    · rintro ⟨h1, h2, h3⟩
      have h3' : (A (q + 1)).2 = 0 := neg_eq_zero.1 h3
      have h2' : (A q).2 = (A (q + 1)).1 := sub_eq_zero.1 h2
      have hQ := htrQ (q + 1)
      rw [h3', Polynomial.coe_zero, zero_mul, add_zero] at hQ
      have hc1 := congrArg constantCoeff hQ
      rw [map_mul, constantCoeff_qs, constantCoeff_qs, mul_one] at hc1
      have hE := htr q
      rw [h1, h2', Polynomial.coe_zero, zero_mul, zero_add, hη (k₀ + 1 + q), hη k₀,
        show 2 * (k₀ + 1 + q) = 2 * k₀ + (2 * q + 2) by ring, pow_add] at hE
      have hE' : X ^ (2 * q + 2) * η (k₀ + 1 + q) = ((A (q + 1)).1 : ℂ⟦X⟧) * η k₀ := by
        apply mul_left_cancel₀ (pow_ne_zero (2 * k₀) (X_ne_zero (R := ℂ)))
        linear_combination hE
      have hc2 := congrArg constantCoeff hE'
      rw [map_mul, map_mul, map_pow, constantCoeff_X, zero_pow (by omega), zero_mul, ← hc1,
        one_mul] at hc2
      exact hη0 k₀ hc2.symm
    · have h1 := htr q
      have h2 := htr (q + 1)
      rw [h1, h2] at hmain
      push_cast
      linear_combination hmain
  -- descent
  have hdesc : ∀ i, Rel (ε (i + 1)) (ε i) → Rel (ε 1) (ε 0) := by
    intro i
    induction i with
    | zero => exact id
    | succ i ih =>
      intro h
      rw [hε i] at h
      refine ih (Rel.step ?_ h)
      rw [dd]
      exact mul_ne_zero (Polynomial.C_ne_zero.2 (hb i)) (pow_ne_zero _ Polynomial.X_ne_zero)
  have h01 := hdesc k₀ hrel
  exact Rel.algebraic hM0 h01

/-- Orthogonality against all polynomials of lower degree. -/
theorem orth_low (horth : ∀ k j, j < k → momL M (Polynomial.X ^ j * opoly a b k) = 0) {k : ℕ}
    (R : Polynomial ℂ) (hR : R.degree < k) : momL M (R * opoly a b k) = 0 := by
  by_cases h0 : R = 0
  · rw [h0, zero_mul, map_zero]
  have hR' : R.natDegree < k := (Polynomial.natDegree_lt_iff_degree_lt h0).2 hR
  rw [Polynomial.as_sum_range' R k hR', Finset.sum_mul, map_sum]
  refine Finset.sum_eq_zero fun i hi => ?_
  rw [← Polynomial.C_mul_X_pow_eq_monomial, mul_assoc, Polynomial.C_mul', map_smul,
    horth k i (Finset.mem_range.1 hi), smul_zero]

/-! ## Proposition 4 (1) -/

/-- **Proposition 4 (1).** For a polynomial pair on a polytope, recurrence coefficients of
orthogonal polynomials for the moment functional are never eventually periodic. -/
theorem prop4_1 {n : ℕ} {A : Set (Fin n → ℝ)} (hA : IsPolytopeUnion A)
    (f h : MvPolynomial (Fin n) ℂ) (hf : ∀ c, f ≠ MvPolynomial.C c) (h0 : ∫ x in A, evR h x ≠ 0)
    {a b : ℕ → ℂ} (hb : ∀ k, b (k + 1) ≠ 0)
    (horth : ∀ k j, j < k → momL (fun m => ∫ x in A, evR f x ^ m * evR h x)
      (Polynomial.X ^ j * opoly a b k) = 0) :
    ¬ ∃ p k₀, 0 < p ∧ ∀ k ≥ k₀, a (k + p) = a k ∧ b (k + p) = b k := by
  rintro ⟨p, k₀, hp, hper⟩
  exact alg_ii_polytope hA f h hf ⟨0, by simpa using h0⟩
    (periodic_algebraic (by simpa using h0) hb horth hp hper)

/-! ## Proposition 4 (2): Jacobi operators -/

/-- The image of `e_k` under the Jacobi operator: `e_{k+1} + a_k e_k + b_k e_{k-1}`. -/
def jacCol (a b : ℕ → ℂ) : ℕ → (ℕ →₀ ℂ)
  | 0 => Finsupp.single 1 1 + Finsupp.single 0 (a 0)
  | k + 1 => Finsupp.single (k + 2) 1 + Finsupp.single (k + 1) (a (k + 1)) +
      Finsupp.single k (b (k + 1))

/-- The Jacobi operator on finitely supported sequences. -/
def jac (a b : ℕ → ℂ) : Module.End ℂ (ℕ →₀ ℂ) := Finsupp.linearCombination ℂ (jacCol a b)

/-- The spectral moments `⟨e_0, J^m e_0⟩`. -/
def jacMoment (a b : ℕ → ℂ) (m : ℕ) : ℂ := ((jac a b ^ m) (Finsupp.single 0 1)) 0

theorem jac_single (a b : ℕ → ℂ) (k : ℕ) : jac a b (Finsupp.single k 1) = jacCol a b k := by
  simp [jac]

theorem opoly_jac (a b : ℕ → ℂ) : ∀ k,
    Polynomial.aeval (jac a b) (opoly a b k) (Finsupp.single 0 1) = Finsupp.single k 1
  | 0 => by simp [opoly]
  | 1 => by
    simp only [opoly, map_sub, Polynomial.aeval_X, Polynomial.aeval_C, LinearMap.sub_apply,
      jac_single, jacCol, Module.algebraMap_end_apply, Finsupp.smul_single, smul_eq_mul, mul_one]
    abel
  | k + 2 => by
    rw [opoly, map_sub, map_mul, map_mul, LinearMap.sub_apply, Module.End.mul_apply,
      Module.End.mul_apply, opoly_jac a b (k + 1), opoly_jac a b k]
    simp only [map_sub, Polynomial.aeval_X, Polynomial.aeval_C, LinearMap.sub_apply, jac_single,
      jacCol, Module.algebraMap_end_apply, Finsupp.smul_single, smul_eq_mul, mul_one]
    abel

theorem jac_apply_eq_zero (a b : ℕ → ℂ) {v : ℕ →₀ ℂ} {r : ℕ} (hv : ∀ i < r, v i = 0) :
    ∀ i, i + 1 < r → jac a b v i = 0 := by
  intro i hi
  rw [jac, Finsupp.linearCombination_apply, Finsupp.sum_apply]
  refine Finset.sum_eq_zero fun k hk => ?_
  have hk : r ≤ k := by
    by_contra h
    exact Finsupp.mem_support_iff.1 hk (hv k (by omega))
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have h1 : k + 2 ≠ i := by omega
  have h2 : k + 1 ≠ i := by omega
  have h3 : k ≠ i := by omega
  simp [jacCol, h1, h2, h3]

theorem jac_pow_single (a b : ℕ → ℂ) (k : ℕ) :
    ∀ j i, i + j < k → (jac a b ^ j) (Finsupp.single k 1) i = 0 := by
  intro j
  induction j with
  | zero =>
    intro i hi
    rw [pow_zero, Module.End.one_apply, Finsupp.single_apply]
    simp only [show k ≠ i by omega, ↓reduceIte]
  | succ j ih =>
    intro i hi
    rw [pow_succ', Module.End.mul_apply]
    exact jac_apply_eq_zero a b (r := k - j) (fun i' hi' => ih i' (by omega)) i (by omega)

theorem momL_jacMoment (a b : ℕ → ℂ) (p : Polynomial ℂ) :
    momL (jacMoment a b) p = Polynomial.aeval (jac a b) p (Finsupp.single 0 1) 0 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, hp, hq, map_add, LinearMap.add_apply, Finsupp.add_apply]
  | monomial n c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, momL_C_mul_X_pow, Polynomial.C_mul', map_smul,
      map_pow, Polynomial.aeval_X, LinearMap.smul_apply, Finsupp.smul_apply, smul_eq_mul]
    rfl

theorem jac_orth (a b : ℕ → ℂ) (k j : ℕ) (hj : j < k) :
    momL (jacMoment a b) (Polynomial.X ^ j * opoly a b k) = 0 := by
  rw [momL_jacMoment, map_mul, map_pow, Polynomial.aeval_X, Module.End.mul_apply, opoly_jac]
  exact jac_pow_single a b k j 0 (by omega)

theorem jacMoment_zero (a b : ℕ → ℂ) : jacMoment a b 0 = 1 := by
  simp [jacMoment]

theorem jac_mem {S : Type*} [SetLike S ℂ] [SubsemiringClass S ℂ] (K : S) {a b : ℕ → ℂ}
    (ha : ∀ k, a k ∈ K) (hb : ∀ k, b k ∈ K) {v : ℕ →₀ ℂ} (hv : ∀ i, v i ∈ K) (i : ℕ) :
    jac a b v i ∈ K := by
  rw [jac, Finsupp.linearCombination_apply, Finsupp.sum_apply]
  refine sum_mem fun k _ => ?_
  show (v k • jacCol a b k) i ∈ K
  rw [Finsupp.smul_apply, smul_eq_mul]
  refine mul_mem (hv k) ?_
  rcases k with _ | k
  · simp only [jacCol, Finsupp.add_apply, Finsupp.single_apply]
    refine add_mem ?_ ?_ <;> split_ifs
    all_goals first | exact one_mem K | exact zero_mem K | exact ha 0
  · simp only [jacCol, Finsupp.add_apply, Finsupp.single_apply]
    refine add_mem (add_mem ?_ ?_) ?_ <;> split_ifs
    all_goals first | exact one_mem K | exact zero_mem K | exact ha (k + 1) | exact hb (k + 1)

theorem jacMoment_mem {S : Type*} [SetLike S ℂ] [SubsemiringClass S ℂ] (K : S) {a b : ℕ → ℂ}
    (ha : ∀ k, a k ∈ K) (hb : ∀ k, b k ∈ K) (m : ℕ) : jacMoment a b m ∈ K := by
  suffices h : ∀ m i, (jac a b ^ m) (Finsupp.single 0 1) i ∈ K from h m 0
  intro m
  induction m with
  | zero =>
    intro i
    rw [pow_zero, Module.End.one_apply, Finsupp.single_apply]
    split_ifs
    · exact one_mem K
    · exact zero_mem K
  | succ m ih =>
    intro i
    rw [pow_succ', Module.End.mul_apply]
    exact jac_mem K ha hb ih i

/-- **Proposition 4 (2).** The spectral moments of an eventually periodic Jacobi operator with
algebraic entries are not the moments of a semialgebraic pair. -/
theorem prop4_2 {a b : ℕ → ℂ} (ha : ∀ k, a k ∈ KZ.Qbar) (hbQ : ∀ k, b k ∈ KZ.Qbar)
    (hb : ∀ k, b (k + 1) ≠ 0) {p k₀ : ℕ} (hp : 0 < p)
    (hper : ∀ k ≥ k₀, a (k + p) = a k ∧ b (k + p) = b k) :
    ¬ ∃ P : SemialgPair, ∀ m, P.moment m = jacMoment a b m := by
  classical
  rintro ⟨P, hP⟩
  have hM0 : jacMoment a b 0 ≠ 0 := by rw [jacMoment_zero]; exact one_ne_zero
  have horth := jac_orth a b
  have halg := periodic_algebraic hM0 hb horth hp hper
  obtain ⟨S, c, -, hfin⟩ :=
    corollary_catalan (jacMoment_mem KZ.Qbar ha hbQ) halg P hP
  set Q : Polynomial ℂ := ∏ α ∈ S, (Polynomial.X - Polynomial.C α)
  have hQm : Q.Monic := Polynomial.monic_prod_of_monic _ _ fun α _ => Polynomial.monic_X_sub_C α
  set N := Q.natDegree
  have h1 : momL (jacMoment a b) (opoly a b N * Q) = 0 := by
    rw [momL_finsum hfin]
    refine Finset.sum_eq_zero fun α hα => ?_
    have : Q.eval α = 0 := by
      rw [Polynomial.eval_prod]
      exact Finset.prod_eq_zero hα (by simp)
    rw [Polynomial.eval_mul, this, mul_zero, mul_zero]
  have h2 : (Q - Polynomial.X ^ N).degree < (N : WithBot ℕ) := by
    have := Polynomial.degree_sub_lt_left (p := Q) (q := Polynomial.X ^ N)
      (by rw [Polynomial.degree_X_pow, Polynomial.degree_eq_natDegree hQm.ne_zero]) hQm.ne_zero
      (by rw [hQm.leadingCoeff, Polynomial.leadingCoeff_X_pow])
    rwa [Polynomial.degree_eq_natDegree hQm.ne_zero] at this
  have h3 : momL (jacMoment a b) (opoly a b N * Q) =
      momL (jacMoment a b) (Polynomial.X ^ N * opoly a b N) := by
    rw [show opoly a b N * Q = Polynomial.X ^ N * opoly a b N + (Q - Polynomial.X ^ N) * opoly a b N
      by ring, map_add, orth_low horth _ h2, add_zero]
  exact hk_ne_zero hM0 hb horth N (h3 ▸ h1)

end SemialgMoments.Jacobi
