module

public import SemialgMoments.Families.AeFace

/-!
# Derivatives of the Bernstein approximation

* `hasDerivAt_B1`: `(Σ_ν b_{n+1,ν} a_ν)' = Σ_ν b_{n,ν} (n+1)(a_{ν+1} - a_ν)`.
* `bern_line`: along the `j`-th coordinate line, `bern n c` is a combination of one-variable
  Bernstein polynomials.
* `hasDerivAt_bern_line`: the partial derivative of `bern (n+1) c` in the `j`-th direction is the
  mixed-degree Bernstein sum `Dj` of the difference quotients.
-/

@[expose] public section
noncomputable section

open Set Filter Topology Metric Polynomial

namespace SemialgMoments.Families.Bern

open SemialgMoments.ArithVar.VarN

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The one-variable Bernstein polynomial with coefficients `a`. -/
def B1 (n : ℕ) (a : Fin (n + 1) → E) (u : ℝ) : E := ∑ ν : Fin (n + 1), bw n ν u • a ν

/-- The summation by parts behind the derivative formula. -/
theorem deriv_sum_range (n : ℕ) (A : ℕ → E) (u : ℝ) :
    ∑ ν ∈ Finset.range (n + 2),
        (derivative (bernsteinPolynomial ℝ (n + 1) ν)).eval u • A ν =
      ∑ ν ∈ Finset.range (n + 1), bw n ν u • (((n : ℝ) + 1) • (A (ν + 1) - A ν)) := by
  rw [Finset.sum_range_succ']
  have e0 : (derivative (bernsteinPolynomial ℝ (n + 1) 0)).eval u = -((n : ℝ) + 1) * bw n 0 u := by
    simp [bernsteinPolynomial.derivative_zero, bw]
  have es : ∀ ν : ℕ, (derivative (bernsteinPolynomial ℝ (n + 1) (ν + 1))).eval u =
      ((n : ℝ) + 1) * (bw n ν u - bw n (ν + 1) u) := fun ν => by
    simp [bernsteinPolynomial.derivative_succ, bw]
  simp only [e0, es]
  have hsh : ∑ ν ∈ Finset.range (n + 1), bw n (ν + 1) u • A (ν + 1) + bw n 0 u • A 0 =
      ∑ ν ∈ Finset.range (n + 1), bw n ν u • A ν := by
    rw [← Finset.sum_range_succ' (fun ν => bw n ν u • A ν), Finset.sum_range_succ,
      show bw n (n + 1) u = 0 by
        simp [bw, bernsteinPolynomial.eq_zero_of_lt ℝ (Nat.lt_succ_self n)], zero_smul, add_zero]
  have L : ∑ ν ∈ Finset.range (n + 1), (((n : ℝ) + 1) * (bw n ν u - bw n (ν + 1) u)) • A (ν + 1) =
      ((n : ℝ) + 1) • (∑ ν ∈ Finset.range (n + 1), bw n ν u • A (ν + 1)) -
        ((n : ℝ) + 1) • ∑ ν ∈ Finset.range (n + 1), bw n (ν + 1) u • A (ν + 1) := by
    rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun ν _ => ?_
    rw [smul_smul, smul_smul, ← sub_smul]; congr 1; ring
  have R : ∑ ν ∈ Finset.range (n + 1), bw n ν u • (((n : ℝ) + 1) • (A (ν + 1) - A ν)) =
      ((n : ℝ) + 1) • (∑ ν ∈ Finset.range (n + 1), bw n ν u • A (ν + 1)) -
        ((n : ℝ) + 1) • ∑ ν ∈ Finset.range (n + 1), bw n ν u • A ν := by
    rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun ν _ => ?_
    rw [smul_sub, smul_sub, smul_comm (bw n ν u) ((n : ℝ) + 1) (A (ν + 1)),
      smul_comm (bw n ν u) ((n : ℝ) + 1) (A ν)]
  rw [L, R, ← hsh]
  module

/-- The derivative of a one-variable Bernstein polynomial. -/
theorem hasDerivAt_B1 (n : ℕ) (a : Fin (n + 2) → E) (u : ℝ) :
    HasDerivAt (B1 (n + 1) a)
      (∑ ν : Fin (n + 1), bw n ν u • (((n : ℝ) + 1) • (a ν.succ - a ν.castSucc))) u := by
  have hb : ∀ ν : Fin (n + 2), HasDerivAt (fun u => bw (n + 1) ν u)
      ((derivative (bernsteinPolynomial ℝ (n + 1) ν)).eval u) u := fun ν =>
    (bernsteinPolynomial ℝ (n + 1) ν).hasDerivAt u
  have h0 := HasDerivAt.fun_sum (u := Finset.univ) fun ν _ => (hb ν).smul_const (a ν)
  have h : HasDerivAt (B1 (n + 1) a) (∑ ν ∈ (Finset.univ : Finset (Fin (n + 2))),
      (derivative (bernsteinPolynomial ℝ (n + 1) ν)).eval u • a ν) u := h0
  convert h using 1
  set A : ℕ → E := fun k => if hk : k < n + 2 then a ⟨k, hk⟩ else 0 with hA
  have hA' : ∀ ν : Fin (n + 2), A ν = a ν := fun ν => by simp [hA, ν.2]
  have hR : ∑ ν ∈ (Finset.univ : Finset (Fin (n + 2))),
      (derivative (bernsteinPolynomial ℝ (n + 1) ν)).eval u • a ν =
      ∑ ν ∈ Finset.range (n + 2), (derivative (bernsteinPolynomial ℝ (n + 1) ν)).eval u • A ν := by
    rw [← Fin.sum_univ_eq_sum_range (fun ν =>
      (derivative (bernsteinPolynomial ℝ (n + 1) ν)).eval u • A ν)]
    exact Finset.sum_congr rfl fun ν _ => by rw [hA']
  rw [hR, deriv_sum_range, ← Fin.sum_univ_eq_sum_range
    (fun ν => bw n ν u • (((n : ℝ) + 1) • (A (ν + 1) - A ν)))]
  refine Finset.sum_congr rfl fun ν _ => ?_
  have e1 : A ((ν : ℕ) + 1) = a ν.succ := by
    rw [show ((ν : ℕ) + 1) = ((ν.succ : Fin (n + 2)) : ℕ) by simp, hA']
  have e2 : A (ν : ℕ) = a ν.castSucc := by
    rw [show (ν : ℕ) = ((ν.castSucc : Fin (n + 2)) : ℕ) by simp, hA']
  rw [e1, e2]

variable {q N : ℕ}

/-- **The Bernstein approximation along a coordinate line.** -/
theorem bern_line {p : ℕ} (n : ℕ) (c : Cub (p + 1) N) (j : Fin (p + 1)) (u : ℝ)
    (x' : Fin p → ℝ) :
    bern n c (Fin.insertNth j u x') = ∑ k' : Fin p → Fin (n + 1),
      W n k' x' • B1 n (fun ν => c (gp n (Fin.insertNth j ν k'))) u := by
  simp only [bern, B1]
  rw [← (Fin.insertNthEquiv (fun _ => Fin (n + 1)) j).sum_comp, Fintype.sum_prod_type]
  have hE : ∀ p' : Fin (n + 1) × (Fin p → Fin (n + 1)),
      (Fin.insertNthEquiv (fun _ => Fin (n + 1)) j) p' = Fin.insertNth j p'.1 p'.2 := fun _ => rfl
  simp only [hE, W_insertNth]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k' _ => ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [smul_smul, mul_comm]

/-- The partial derivative of `bern (n+1) c` in the `j`-th direction. -/
def Dj {p : ℕ} (n : ℕ) (c : Cub (p + 1) N) (j : Fin (p + 1)) (u : ℝ) (x' : Fin p → ℝ) :
    Fin N → ℂ :=
  ∑ k' : Fin p → Fin (n + 2), W (n + 1) k' x' • ∑ ν : Fin (n + 1), bw n ν u •
    (((n : ℝ) + 1) • (c (gp (n + 1) (Fin.insertNth j ν.succ k')) -
      c (gp (n + 1) (Fin.insertNth j ν.castSucc k'))))

theorem hasDerivAt_bern_line {p : ℕ} (n : ℕ) (c : Cub (p + 1) N) (j : Fin (p + 1)) (u : ℝ)
    (x' : Fin p → ℝ) :
    HasDerivAt (fun u => bern (n + 1) c (Fin.insertNth j u x')) (Dj n c j u x') u := by
  have h : (fun u => bern (n + 1) c (Fin.insertNth j u x')) = fun u =>
      ∑ k' : Fin p → Fin (n + 2), W (n + 1) k' x' •
        B1 (n + 1) (fun ν => c (gp (n + 1) (Fin.insertNth j ν k'))) u :=
    funext fun u => bern_line (n + 1) c j u x'
  rw [h]
  exact HasDerivAt.fun_sum fun k' _ =>
    (hasDerivAt_B1 n (fun ν => c (gp (n + 1) (Fin.insertNth j ν k'))) u).const_smul
      (W (n + 1) k' x')

/-! ## Concentration of weights -/

/-- **Weighted averages of a continuous function at concentrated points.** -/
theorem weights_close {ι F : Type*} [Fintype ι] [NormedAddCommGroup F] [NormedSpace ℝ F] {d : ℕ}
    (w : ι → ℝ) (P : ι → Fin d → ℝ) (y : Fin d → ℝ) (G : (Fin d → ℝ) → F)
    (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) {M δ ε : ℝ} (hε : 0 ≤ ε) (hδ : 0 < δ)
    (hM : ∀ i, ‖G (P i) - G y‖ ≤ M) (hc : ∀ i, dist (P i) y < δ → ‖G (P i) - G y‖ ≤ ε) :
    ‖∑ i, w i • G (P i) - G y‖ ≤ ε + M * (∑ i, w i * ∑ l, (P i l - y l) ^ 2) / δ ^ 2 := by
  have hpt : ∀ i, ‖G (P i) - G y‖ ≤ ε + M * (∑ l, (P i l - y l) ^ 2) / δ ^ 2 := fun i => by
    have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM i)
    have hs : 0 ≤ M * (∑ l, (P i l - y l) ^ 2) / δ ^ 2 :=
      div_nonneg (mul_nonneg hM0 (Finset.sum_nonneg fun l _ => sq_nonneg _)) (sq_nonneg _)
    by_cases hd : dist (P i) y < δ
    · exact (hc i hd).trans (le_add_of_nonneg_right hs)
    · obtain ⟨l, hl⟩ : ∃ l, δ ≤ dist (P i l) (y l) := by
        by_contra hcon; push Not at hcon
        exact hd ((dist_pi_lt_iff hδ).2 hcon)
      have h1 : δ ^ 2 ≤ ∑ l, (P i l - y l) ^ 2 := by
        rw [Real.dist_eq] at hl
        calc δ ^ 2 ≤ |P i l - y l| ^ 2 := pow_le_pow_left₀ hδ.le hl 2
          _ = (P i l - y l) ^ 2 := sq_abs _
          _ ≤ _ := Finset.single_le_sum (f := fun l => (P i l - y l) ^ 2)
              (fun l _ => sq_nonneg _) (Finset.mem_univ l)
      have h2 : M ≤ M * (∑ l, (P i l - y l) ^ 2) / δ ^ 2 := by
        rw [le_div_iff₀ (by positivity)]
        exact mul_le_mul_of_nonneg_left h1 hM0
      linarith [hM i]
  have hsum : ∑ i, w i • G (P i) - G y = ∑ i, w i • (G (P i) - G y) := by
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hw1, one_smul]
  rw [hsum]
  calc ‖∑ i, w i • (G (P i) - G y)‖ ≤ ∑ i, w i * ‖G (P i) - G y‖ := by
        refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_))
        rw [norm_smul, Real.norm_of_nonneg (hw0 i)]
    _ ≤ ∑ i, w i * (ε + M * (∑ l, (P i l - y l) ^ 2) / δ ^ 2) :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hpt i) (hw0 i)
    _ = ε + M * (∑ i, w i * ∑ l, (P i l - y l) ^ 2) / δ ^ 2 := by
        simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hw1, one_mul]
        congr 1
        rw [Finset.mul_sum, Finset.sum_div]
        exact Finset.sum_congr rfl fun i _ => by ring

/-! ## Variance bounds -/

theorem var_W (n : ℕ) (hn : 0 < n) {x : Fin q → ℝ} (hx : x ∈ cube q) :
    ∑ k : Fin q → Fin (n + 1), W n k x * ∑ l, (gp n k l - x l) ^ 2 ≤ q / n := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  calc ∑ l, ∑ k : Fin q → Fin (n + 1), W n k x * (gp n k l - x l) ^ 2
      = ∑ l, ∑ ν : Fin (n + 1), bw n ν (x l) * ((ν : ℝ) / n - x l) ^ 2 :=
        Finset.sum_congr rfl fun l _ => sum_W_mul n x l fun ν => ((ν : ℝ) / n - x l) ^ 2
    _ ≤ ∑ _l : Fin q, (1 / n : ℝ) :=
        Finset.sum_le_sum fun l _ => sum_bw_sq_le n hn ⟨hx.1 l, hx.2 l⟩
    _ = q / n := by simp [div_eq_mul_inv]

theorem var_shift (n : ℕ) (hn : 0 < n) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    ∑ ν : Fin (n + 1), bw n ν u * ((ν : ℝ) / (n + 1) - u) ^ 2 ≤ (4 : ℝ) / n := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hpt : ∀ ν : Fin (n + 1), ((ν : ℝ) / (n + 1) - u) ^ 2 ≤
      2 * ((ν : ℝ) / n - u) ^ 2 + 2 * (1 / n) := fun ν => by
    have hν : (ν : ℝ) ≤ n := by exact_mod_cast Nat.lt_succ_iff.1 ν.2
    have hν0 : (0 : ℝ) ≤ ν := Nat.cast_nonneg _
    set t : ℝ := (ν : ℝ) / n - ν / (n + 1) with ht
    have hte : t = ν / (n * (n + 1)) := by rw [ht]; field_simp; ring
    have ht0 : 0 ≤ t := by rw [hte]; positivity
    have ht1 : t ≤ 1 / n := by
      rw [hte, div_le_div_iff₀ (by positivity) hn']
      nlinarith
    have h1n : 1 / (n : ℝ) ≤ 1 := by rw [div_le_one hn']; exact_mod_cast hn
    have hsplit : (ν : ℝ) / (n + 1) - u = ((ν : ℝ) / n - u) - t := by rw [ht]; ring
    rw [hsplit]
    nlinarith [sq_nonneg ((ν : ℝ) / n - u + t), mul_le_mul ht1 ht1 ht0 (by positivity)]
  calc ∑ ν : Fin (n + 1), bw n ν u * ((ν : ℝ) / (n + 1) - u) ^ 2
      ≤ ∑ ν : Fin (n + 1), bw n ν u * (2 * ((ν : ℝ) / n - u) ^ 2 + 2 * (1 / n)) :=
        Finset.sum_le_sum fun ν _ => mul_le_mul_of_nonneg_left (hpt ν) (bw_nonneg n ν hu)
    _ = 2 * ∑ ν : Fin (n + 1), bw n ν u * ((ν : ℝ) / n - u) ^ 2 + 2 * (1 / n) := by
        have e : ∀ ν : Fin (n + 1), bw n ν u * (2 * ((ν : ℝ) / n - u) ^ 2 + 2 * (1 / n)) =
            2 * (bw n ν u * ((ν : ℝ) / n - u) ^ 2) + 2 * (1 / n) * bw n ν u := fun ν => by ring
        simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum, sum_bw, mul_one]
    _ ≤ 2 * (1 / n) + 2 * (1 / n) := by
        gcongr; exact sum_bw_sq_le n hn hu
    _ = 4 / n := by ring

end SemialgMoments.Families.Bern
