module

public import SemialgMoments.Families.LocTrivF

/-!
# Bernstein approximation of cubes

For a cube `c : ℝ^q → ℂ^N`, `bern n c x = Σ_k W_k(x) c(k/n)` with tensor Bernstein weights
`W_k(x) = Π_i b_{n,k_i}(x_i)`.

* `contDiff_bern`: `bern n c` is smooth (a polynomial map).
* `face_bern`: `bern` commutes with taking faces (`n ≥ 1`), so it is a chain map.
* `bern_apply_eq_of_grid`: a coordinate which is constant on the grid points stays constant; in
  particular `bern` preserves the faces `{z_j = 0}`, `{z_j = 1}`.
* `bern_tendsto`: for `c` continuous on `[0,1]^q`, `bern n c → c` uniformly on `[0,1]^q`.
-/

@[expose] public section
noncomputable section

open Set Filter Topology Metric Polynomial

namespace SemialgMoments.Families.Bern

open SemialgMoments.ArithVar.VarN

/-- The Bernstein basis function `b_{n,ν}(x)`. -/
def bw (n ν : ℕ) (x : ℝ) : ℝ := (bernsteinPolynomial ℝ n ν).eval x

theorem bw_nonneg (n ν : ℕ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : 0 ≤ bw n ν x := by
  simp only [bw, bernsteinPolynomial, eval_mul, eval_pow, eval_natCast, eval_X, eval_sub, eval_one]
  exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hx.1 _))
    (pow_nonneg (sub_nonneg.2 hx.2) _)

theorem sum_bw (n : ℕ) (x : ℝ) : ∑ ν : Fin (n + 1), bw n ν x = 1 := by
  have := congrArg (Polynomial.eval x) (bernsteinPolynomial.sum ℝ n)
  rw [eval_finsetSum, eval_one] at this
  rw [← this, Fin.sum_univ_eq_sum_range (fun ν => bw n ν x)]
  rfl

theorem bw_zero (n ν : ℕ) : bw n ν 0 = if ν = 0 then 1 else 0 := bernsteinPolynomial.eval_at_0 ℝ n ν

theorem bw_one (n ν : ℕ) : bw n ν 1 = if ν = n then 1 else 0 := bernsteinPolynomial.eval_at_1 ℝ n ν

/-- The variance identity `Σ_ν b_{n,ν}(x) (ν/n - x)² = x(1 - x)/n`. -/
theorem sum_bw_sq (n : ℕ) (hn : 0 < n) (x : ℝ) :
    ∑ ν : Fin (n + 1), bw n ν x * ((ν : ℝ) / n - x) ^ 2 = x * (1 - x) / n := by
  have h := congrArg (Polynomial.eval x) (bernsteinPolynomial.variance ℝ n)
  simp only [eval_finsetSum, eval_mul, eval_pow, eval_sub, nsmul_eq_mul, eval_natCast, eval_X,
    eval_one] at h
  rw [← Fin.sum_univ_eq_sum_range
    (fun ν => ((n : ℝ) * x - ν) ^ 2 * (bernsteinPolynomial ℝ n ν).eval x) (n + 1)] at h
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  rw [eq_div_iff hn']
  have : ∀ ν : Fin (n + 1), bw n ν x * ((ν : ℝ) / n - x) ^ 2 * n =
      ((n : ℝ) * x - ν) ^ 2 * (bernsteinPolynomial ℝ n ν).eval x / n := fun ν => by
    simp only [bw]; field_simp; ring
  rw [Finset.sum_mul, Finset.sum_congr rfl fun ν _ => this ν, ← Finset.sum_div, h]
  field_simp

theorem sum_bw_sq_le (n : ℕ) (hn : 0 < n) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    ∑ ν : Fin (n + 1), bw n ν x * ((ν : ℝ) / n - x) ^ 2 ≤ 1 / n := by
  rw [sum_bw_sq n hn]
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  apply div_le_div_of_nonneg_right _ hn'.le
  nlinarith [hx.1, hx.2]

variable {q N : ℕ}

/-- The tensor weights. -/
def W (n : ℕ) (k : Fin q → Fin (n + 1)) (x : Fin q → ℝ) : ℝ := ∏ i, bw n (k i) (x i)

/-- The grid point `k / n`. -/
def gp (n : ℕ) (k : Fin q → Fin (n + 1)) : Fin q → ℝ := fun i => (k i : ℝ) / n

/-- **The Bernstein approximation of a cube.** -/
def bern (n : ℕ) (c : Cub q N) : Cub q N := fun x => ∑ k : Fin q → Fin (n + 1), W n k x • c (gp n k)

theorem W_nonneg (n : ℕ) (k : Fin q → Fin (n + 1)) {x : Fin q → ℝ} (hx : x ∈ cube q) :
    0 ≤ W n k x := Finset.prod_nonneg fun i _ => bw_nonneg n _ ⟨hx.1 i, hx.2 i⟩

/-- Sums of products over the grid. -/
theorem sum_prod (n : ℕ) (f : Fin q → Fin (n + 1) → ℝ) :
    ∑ k : Fin q → Fin (n + 1), ∏ i, f i (k i) = ∏ i, ∑ ν, f i ν := by
  rw [Finset.prod_univ_sum]; simp

theorem sum_W (n : ℕ) (x : Fin q → ℝ) : ∑ k : Fin q → Fin (n + 1), W n k x = 1 := by
  simp only [W]
  rw [sum_prod n fun i ν => bw n ν (x i)]
  simp [sum_bw]

/-- The marginal of the tensor weights. -/
theorem sum_W_mul (n : ℕ) (x : Fin q → ℝ) (i : Fin q) (g : Fin (n + 1) → ℝ) :
    ∑ k : Fin q → Fin (n + 1), W n k x * g (k i) = ∑ ν : Fin (n + 1), bw n ν (x i) * g ν := by
  classical
  set f : Fin q → Fin (n + 1) → ℝ :=
    fun j ν => if j = i then bw n ν (x j) * g ν else bw n ν (x j) with hf
  have h1 : ∀ k : Fin q → Fin (n + 1), W n k x * g (k i) = ∏ j, f j (k j) := fun k => by
    rw [W, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase _ (fun j => f j (k j)) (Finset.mem_univ i)]
    have : ∏ j ∈ Finset.univ.erase i, f j (k j) = ∏ j ∈ Finset.univ.erase i, bw n (k j) (x j) :=
      Finset.prod_congr rfl fun j hj => by simp only [hf, ite_eq_right (Finset.ne_of_mem_erase hj)]
    rw [this]; simp only [hf, ite_true]; ring
  rw [Finset.sum_congr rfl fun k _ => h1 k, sum_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  have hrest : ∏ j ∈ Finset.univ.erase i, ∑ ν, f j ν = 1 := Finset.prod_eq_one fun j hj => by
    simp only [hf, ite_eq_right (Finset.ne_of_mem_erase hj)]; exact sum_bw n (x j)
  rw [hrest, mul_one]
  simp only [hf, ite_true]

theorem contDiff_bern (n : ℕ) (c : Cub q N) : ContDiff ℝ (⊤ : ℕ∞) (bern n c) := by
  unfold bern W
  refine ContDiff.sum fun k _ => ?_
  have hb : ∀ ν : ℕ, ContDiff ℝ (⊤ : ℕ∞) (bw n ν) := fun ν => by
    have : bw n ν = fun x => (n.choose ν : ℝ) * x ^ ν * (1 - x) ^ (n - ν) :=
      funext fun x => by simp [bw, bernsteinPolynomial]
    rw [this]; fun_prop
  have h : ContDiff ℝ (⊤ : ℕ∞) fun x : Fin q → ℝ => ∏ i, bw n (k i) (x i) :=
    contDiff_prod fun i _ => (hb _).comp (contDiff_apply ℝ ℝ i)
  exact h.smul contDiff_const

/-- A coordinate which is constant on the grid stays constant. -/
theorem bern_apply_eq_of_grid (n : ℕ) {c : Cub q N} {l : Fin N} {e : ℂ}
    (h : ∀ k : Fin q → Fin (n + 1), c (gp n k) l = e) (x : Fin q → ℝ) : bern n c x l = e := by
  simp only [bern, Finset.sum_apply, Pi.smul_apply, h, Complex.real_smul]
  rw [← Finset.sum_mul, ← Complex.ofReal_sum, sum_W, Complex.ofReal_one, one_mul]

theorem gp_mem_cube (n : ℕ) (hn : 0 < n) (k : Fin q → Fin (n + 1)) : gp n k ∈ cube q := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  refine ⟨fun i => div_nonneg (Nat.cast_nonneg _) hn'.le, fun i => ?_⟩
  show (k i : ℝ) / n ≤ 1
  rw [div_le_one hn']
  exact_mod_cast Nat.lt_succ_iff.1 (k i).2

/-! ## Faces -/

theorem gp_insertNth (n : ℕ) (i : Fin (q + 1)) (ν : Fin (n + 1)) (k : Fin q → Fin (n + 1)) :
    gp n (Fin.insertNth i ν k) = Fin.insertNth i ((ν : ℝ) / n) (gp n k) := by
  funext j
  rcases Fin.eq_self_or_eq_succAbove i j with rfl | ⟨j', rfl⟩
  · simp [gp]
  · simp [gp]

theorem W_insertNth (n : ℕ) (i : Fin (q + 1)) (ν : Fin (n + 1)) (k : Fin q → Fin (n + 1))
    (e : ℝ) (x : Fin q → ℝ) :
    W n (Fin.insertNth i ν k) (Fin.insertNth i e x) = bw n ν e * W n k x := by
  simp only [W]
  rw [Fin.prod_univ_succAbove _ i]
  simp

theorem face_bern_aux (n : ℕ) (c : Cub (q + 1) N) (i : Fin (q + 1)) (e : ℝ)
    (ν₀ : Fin (n + 1)) (hν : ∀ ν : Fin (n + 1), bw n ν e = if ν = ν₀ then 1 else 0)
    (he : (ν₀ : ℝ) / n = e) : face i e (bern n c) = bern n (face i e c) := by
  funext x
  simp only [face, bern]
  rw [← (Fin.insertNthEquiv (fun _ => Fin (n + 1)) i).sum_comp, Fintype.sum_prod_type]
  have hE : ∀ p : Fin (n + 1) × (Fin q → Fin (n + 1)),
      (Fin.insertNthEquiv (fun _ => Fin (n + 1)) i) p = Fin.insertNth i p.1 p.2 := fun p => rfl
  simp only [hE, W_insertNth, gp_insertNth, hν, ite_mul, one_mul, zero_mul, ite_smul, zero_smul]
  rw [Finset.sum_comm, Finset.sum_congr rfl fun k _ => Finset.sum_ite_eq' _ _ _]
  simp [he, mul_smul]

theorem face_bern (n : ℕ) (hn : 0 < n) (c : Cub (q + 1) N) (i : Fin (q + 1)) (b : Bool) :
    face i (TrivChains.ev b) (bern n c) = bern n (face i (TrivChains.ev b) c) := by
  cases b
  · refine face_bern_aux n c i _ 0 (fun ν => ?_) (by simp [TrivChains.ev])
    have h0 : TrivChains.ev false = 0 := by simp [TrivChains.ev]
    rw [h0, bw_zero]
    by_cases hν : ν = 0
    · simp [hν]
    · rw [ite_eq_right hν]; exact ite_eq_right fun h => hν (Fin.ext h)
  · refine face_bern_aux n c i _ (Fin.last n) (fun ν => ?_) ?_
    · have h1 : TrivChains.ev true = 1 := by simp [TrivChains.ev]
      rw [h1, bw_one]
      by_cases hν : ν = Fin.last n
      · simp [hν]
      · rw [ite_eq_right hν]; exact ite_eq_right fun h => hν (Fin.ext (h.trans (Fin.val_last n).symm))
    · simp [TrivChains.ev, (Nat.cast_pos.2 hn).ne']

/-! ## Uniform convergence -/

theorem bern_sub (n : ℕ) (c : Cub q N) (x : Fin q → ℝ) :
    bern n c x - c x = ∑ k : Fin q → Fin (n + 1), W n k x • (c (gp n k) - c x) := by
  simp only [bern, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, sum_W, one_smul]

/-- **Uniform convergence of the Bernstein approximation.** -/
theorem bern_tendsto {c : Cub q N} (hc : ContinuousOn c (cube q)) {ε : ℝ} (hε : 0 < ε) :
    ∃ n₀ : ℕ, 0 < n₀ ∧ ∀ n ≥ n₀, ∀ x ∈ cube q, ‖bern n c x - c x‖ ≤ ε := by
  have hK : IsCompact (cube q) := isCompact_Icc
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hc
  have hM0 : 0 ≤ max M 0 := le_max_right _ _
  obtain ⟨δ, hδ, hδc⟩ := Metric.uniformContinuousOn_iff.1
    (hK.uniformContinuousOn_of_continuous hc) (ε / 2) (half_pos hε)
  obtain ⟨n₀, hn₀⟩ := exists_nat_gt (2 * max M 0 * q / (δ ^ 2 * (ε / 2)))
  refine ⟨n₀ + 1, Nat.succ_pos _, fun n hnn₀ x hx => ?_⟩
  have hn : 0 < n := lt_of_lt_of_le (Nat.succ_pos _) hnn₀
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  rw [bern_sub]
  -- pointwise estimate
  have hpt : ∀ k : Fin q → Fin (n + 1), ‖c (gp n k) - c x‖ ≤
      ε / 2 + 2 * max M 0 * (∑ i, ((k i : ℝ) / n - x i) ^ 2) / δ ^ 2 := fun k => by
    have hb1 : ‖c (gp n k)‖ ≤ max M 0 := (hM _ (gp_mem_cube n hn k)).trans (le_max_left M 0)
    have hb2 : ‖c x‖ ≤ max M 0 := (hM x hx).trans (le_max_left M 0)
    have hb : ‖c (gp n k) - c x‖ ≤ 2 * max M 0 := (norm_sub_le _ _).trans (by linarith)
    have hs : 0 ≤ 2 * max M 0 * (∑ i, ((k i : ℝ) / n - x i) ^ 2) / δ ^ 2 :=
      div_nonneg (mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => sq_nonneg _))
        (sq_nonneg _)
    by_cases hd : dist (gp n k) x < δ
    · rw [← dist_eq_norm]
      exact (hδc _ (gp_mem_cube n hn k) _ hx hd).le.trans (le_add_of_nonneg_right hs)
    · -- some coordinate is far
      obtain ⟨i, hi⟩ : ∃ i, δ ≤ dist (gp n k i) (x i) := by
        by_contra hcon
        push Not at hcon
        exact hd ((dist_pi_lt_iff hδ).2 hcon)
      have h1 : δ ^ 2 ≤ ∑ i, ((k i : ℝ) / n - x i) ^ 2 := by
        rw [Real.dist_eq] at hi
        calc δ ^ 2 ≤ |gp n k i - x i| ^ 2 := pow_le_pow_left₀ hδ.le hi 2
          _ = ((k i : ℝ) / n - x i) ^ 2 := sq_abs _
          _ ≤ _ := Finset.single_le_sum (f := fun i => ((k i : ℝ) / n - x i) ^ 2)
              (fun i _ => sq_nonneg _) (Finset.mem_univ i)
      have h2 : 2 * max M 0 ≤ 2 * max M 0 * (∑ i, ((k i : ℝ) / n - x i) ^ 2) / δ ^ 2 := by
        rw [le_div_iff₀ (by positivity)]
        exact mul_le_mul_of_nonneg_left h1 (by positivity)
      linarith
  calc ‖∑ k : Fin q → Fin (n + 1), W n k x • (c (gp n k) - c x)‖
      ≤ ∑ k : Fin q → Fin (n + 1), W n k x * ‖c (gp n k) - c x‖ := by
        refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun k _ => ?_))
        rw [norm_smul, Real.norm_of_nonneg (W_nonneg n k hx)]
    _ ≤ ∑ k : Fin q → Fin (n + 1), W n k x *
          (ε / 2 + 2 * max M 0 * (∑ i, ((k i : ℝ) / n - x i) ^ 2) / δ ^ 2) :=
        Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hpt k) (W_nonneg n k hx)
    _ = ε / 2 + 2 * max M 0 / δ ^ 2 *
          ∑ i, ∑ ν : Fin (n + 1), bw n ν (x i) * ((ν : ℝ) / n - x i) ^ 2 := by
        have hs : ∀ k : Fin q → Fin (n + 1), W n k x * (ε / 2 + 2 * max M 0 *
            (∑ i, ((k i : ℝ) / n - x i) ^ 2) / δ ^ 2) = ε / 2 * W n k x +
            2 * max M 0 / δ ^ 2 * ∑ i, W n k x * ((k i : ℝ) / n - x i) ^ 2 := fun k => by
          rw [← Finset.mul_sum]; ring
        rw [Finset.sum_congr rfl fun k _ => hs k, Finset.sum_add_distrib, ← Finset.mul_sum,
          ← Finset.mul_sum, sum_W, mul_one, Finset.sum_comm]
        congr 2
        exact Finset.sum_congr rfl fun i _ => sum_W_mul n x i fun ν => ((ν : ℝ) / n - x i) ^ 2
    _ ≤ ε / 2 + 2 * max M 0 / δ ^ 2 * (q * (1 / n)) := by
        gcongr
        calc ∑ i, ∑ ν : Fin (n + 1), bw n ν (x i) * ((ν : ℝ) / n - x i) ^ 2
            ≤ ∑ _i : Fin q, (1 / n : ℝ) :=
              Finset.sum_le_sum fun i _ => sum_bw_sq_le n hn ⟨hx.1 i, hx.2 i⟩
          _ = q * (1 / n) := by simp
    _ ≤ ε := by
        have hnn : (n₀ : ℝ) < n := by exact_mod_cast Nat.lt_of_succ_le hnn₀
        have hA : 2 * max M 0 * q < n₀ * (δ ^ 2 * (ε / 2)) := (div_lt_iff₀ (by positivity)).1 hn₀
        have hA' : 2 * max M 0 * q ≤ n * (δ ^ 2 * (ε / 2)) :=
          hA.le.trans (mul_le_mul_of_nonneg_right hnn.le (by positivity))
        have : 2 * max M 0 / δ ^ 2 * (q * (1 / n)) ≤ ε / 2 := by
          rw [show 2 * max M 0 / δ ^ 2 * (q * (1 / n)) = 2 * max M 0 * q / (δ ^ 2 * n) by
            field_simp]
          rw [div_le_iff₀ (by positivity)]
          linarith
        linarith

end SemialgMoments.Families.Bern
