module

public import SemialgMoments.Families.GridFace

/-!
# Piecewise multilinear interpolation on the grid

For `n ≥ 1`, `hat n κ u = max 0 (1 - |n u - κ|)` is the hat function at `κ / n`. The tensor
weights `Wh n k y = Π_i hat n (k_i) (y_i)` form a partition of unity on `[0,1]^q`, and `Wh n k y ≠ 0`
only if `|y_i - k_i / n| < 1 / n` for all `i`. The interpolation
`hint n E c y = Σ_k Wh n k y • E(c(k / n))` commutes with faces (`face_hint`).
-/

@[expose] public section
noncomputable section

open Set Filter Topology Metric

namespace SemialgMoments.ArithVar.VarN.RayTop

open CubeDatum TrivChains SemialgMoments.Families.Bern

variable {q N : ℕ}

/-- The hat function at `κ / n`. -/
def hat (n κ : ℕ) (u : ℝ) : ℝ := max 0 (1 - |(n : ℝ) * u - κ|)

theorem hat_nonneg (n κ : ℕ) (u : ℝ) : 0 ≤ hat n κ u := le_max_left _ _

theorem continuous_hat (n κ : ℕ) : Continuous (hat n κ) := by
  unfold hat; fun_prop

theorem hat_zero (n κ : ℕ) : hat n κ 0 = if κ = 0 then 1 else 0 := by
  unfold hat
  split_ifs with h
  · subst h; simp
  · have : (1 : ℝ) ≤ κ := by exact_mod_cast Nat.one_le_iff_ne_zero.2 h
    simp only [mul_zero, zero_sub, abs_neg, Nat.abs_cast]
    exact max_eq_left (by linarith)

theorem hat_one (n κ : ℕ) (hκ : κ ≤ n) : hat n κ 1 = if κ = n then 1 else 0 := by
  unfold hat
  split_ifs with h
  · subst h; simp
  · have h1 : (κ : ℝ) + 1 ≤ n := by exact_mod_cast Nat.lt_of_le_of_ne hκ h
    rw [mul_one, abs_of_nonneg (by linarith)]
    exact max_eq_left (by linarith)

theorem hat_ne_zero {n κ : ℕ} {u : ℝ} (h : hat n κ u ≠ 0) : |(n : ℝ) * u - κ| < 1 := by
  by_contra h'
  apply h
  exact max_eq_left (by linarith [not_lt.1 h'])

theorem sum_hat (n : ℕ) (hn : 0 < n) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    ∑ κ : Fin (n + 1), hat n κ u = 1 := by
  rw [Fin.sum_univ_eq_sum_range (fun κ => hat n κ u)]
  set t : ℝ := n * u with ht
  have ht0 : 0 ≤ t := mul_nonneg (Nat.cast_nonneg _) hu.1
  have htn : t ≤ n := by
    have := mul_le_mul_of_nonneg_left hu.2 (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
    simpa [ht] using this
  set a : ℕ := min (Nat.floor t) (n - 1) with ha
  have ha1 : (a : ℝ) ≤ t := by
    have : (a : ℝ) ≤ Nat.floor t := by exact_mod_cast min_le_left _ _
    exact this.trans (Nat.floor_le ht0)
  have ha2 : t ≤ a + 1 := by
    by_cases hf : Nat.floor t ≤ n - 1
    · rw [ha, min_eq_left hf]
      exact (Nat.lt_floor_add_one t).le
    · push Not at hf
      have hft : (n : ℝ) ≤ t := by
        have : n ≤ Nat.floor t := by omega
        exact (Nat.cast_le.2 this).trans (Nat.floor_le ht0)
      rw [ha, min_eq_right hf.le]
      have : ((n - 1 : ℕ) : ℝ) + 1 = n := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      linarith
  have han : a + 1 < n + 1 := by omega
  rw [Finset.sum_eq_add a (a + 1) (by omega)]
  · simp only [hat]
    rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ t - a)]
    push_cast
    rw [abs_of_nonpos (by linarith : t - (a + 1) ≤ 0)]
    rw [max_eq_right (by linarith), max_eq_right (by linarith)]
    ring
  · intro κ _ hκ
    simp only [hat]
    refine max_eq_left ?_
    rcases Nat.lt_or_gt_of_ne hκ.1 with h | h
    · have : (κ : ℝ) + 1 ≤ a := by exact_mod_cast h
      rw [abs_of_nonneg (by linarith)]; linarith
    · have : (a : ℝ) + 2 ≤ κ := by exact_mod_cast (show a + 2 ≤ κ by omega)
      rw [abs_of_nonpos (by linarith)]; linarith
  · intro h; exact absurd (Finset.mem_range.2 (by omega)) h
  · intro h; exact absurd (Finset.mem_range.2 han) h

/-- The tensor hat weights. -/
def Wh (n : ℕ) (k : Fin q → Fin (n + 1)) (y : Fin q → ℝ) : ℝ := ∏ i, hat n (k i) (y i)

theorem Wh_nonneg (n : ℕ) (k : Fin q → Fin (n + 1)) (y : Fin q → ℝ) : 0 ≤ Wh n k y :=
  Finset.prod_nonneg fun i _ => hat_nonneg _ _ _

theorem sum_Wh (n : ℕ) (hn : 0 < n) {y : Fin q → ℝ} (hy : y ∈ cube q) :
    ∑ k : Fin q → Fin (n + 1), Wh n k y = 1 := by
  unfold Wh
  rw [sum_prod n fun i ν => hat n ν (y i)]
  exact Finset.prod_eq_one fun i _ => sum_hat n hn ⟨hy.1 i, hy.2 i⟩

theorem Wh_ne_zero {n : ℕ} {k : Fin q → Fin (n + 1)} {y : Fin q → ℝ} (h : Wh n k y ≠ 0) (i : Fin q) :
    |(n : ℝ) * y i - k i| < 1 :=
  hat_ne_zero fun h0 => h (Finset.prod_eq_zero (Finset.mem_univ i) h0)

theorem continuous_Wh (n : ℕ) (k : Fin q → Fin (n + 1)) : Continuous (Wh n k) := by
  unfold Wh
  exact continuous_finsetProd _ fun i _ => (continuous_hat n _).comp (continuous_apply i)

theorem Wh_insertNth (n : ℕ) (i : Fin (q + 1)) (ν : Fin (n + 1)) (k : Fin q → Fin (n + 1))
    (e : ℝ) (x : Fin q → ℝ) :
    Wh n (Fin.insertNth i ν k) (Fin.insertNth i e x) = hat n ν e * Wh n k x := by
  simp only [Wh]
  rw [Fin.prod_univ_succAbove _ i]
  simp

/-- **Piecewise multilinear interpolation** of `E ∘ c` on the grid `k / n`. -/
def hint {M : Type*} [AddCommGroup M] [Module ℝ M] (n : ℕ) (E : (Fin N → ℂ) → M) (c : Cub q N)
    (y : Fin q → ℝ) : M :=
  ∑ k : Fin q → Fin (n + 1), Wh n k y • E (c (gp n k))

theorem continuous_hint {M : Type*} [NormedAddCommGroup M] [NormedSpace ℝ M] (n : ℕ)
    (E : (Fin N → ℂ) → M) (c : Cub q N) : Continuous (hint n E c) := by
  unfold hint
  exact continuous_finsetSum _ fun k _ => (continuous_Wh n k).smul continuous_const

theorem face_hint_aux {M : Type*} [AddCommGroup M] [Module ℝ M] (n : ℕ) (E : (Fin N → ℂ) → M)
    (c : Cub (q + 1) N) (i : Fin (q + 1)) (e : ℝ) (ν₀ : Fin (n + 1))
    (hν : ∀ ν : Fin (n + 1), hat n ν e = if ν = ν₀ then 1 else 0) (he : (ν₀ : ℝ) / n = e) :
    (fun x => hint n E c (Fin.insertNth i e x)) = hint n E (face i e c) := by
  funext x
  simp only [face, hint]
  rw [← (Fin.insertNthEquiv (fun _ => Fin (n + 1)) i).sum_comp, Fintype.sum_prod_type]
  have hE : ∀ p : Fin (n + 1) × (Fin q → Fin (n + 1)),
      (Fin.insertNthEquiv (fun _ => Fin (n + 1)) i) p = Fin.insertNth i p.1 p.2 := fun p => rfl
  simp only [hE, Wh_insertNth, gp_insertNth, hν, ite_mul, one_mul, zero_mul, ite_smul, zero_smul]
  rw [Finset.sum_comm, Finset.sum_congr rfl fun k _ => Finset.sum_ite_eq' _ _ _]
  simp [he]

/-- **Interpolation commutes with faces.** -/
theorem face_hint {M : Type*} [AddCommGroup M] [Module ℝ M] (n : ℕ) (hn : 0 < n)
    (E : (Fin N → ℂ) → M) (c : Cub (q + 1) N) (i : Fin (q + 1)) (b : Bool) :
    (fun x => hint n E c (Fin.insertNth i (ev b) x)) = hint n E (face i (ev b) c) := by
  cases b
  · refine face_hint_aux n E c i _ 0 (fun ν => ?_) (by simp [ev])
    have h0 : ev false = 0 := by simp [ev]
    rw [h0, hat_zero]
    by_cases hν : ν = 0
    · simp [hν]
    · rw [ite_eq_right hν]; exact ite_eq_right fun h => hν (Fin.ext h)
  · refine face_hint_aux n E c i _ (Fin.last n) (fun ν => ?_) ?_
    · have h1 : ev true = 1 := by simp [ev]
      rw [h1, hat_one n ν (Nat.lt_succ_iff.1 ν.2)]
      by_cases hν : ν = Fin.last n
      · simp [hν]
      · rw [ite_eq_right hν]; exact ite_eq_right fun h => hν (Fin.ext (h.trans (Fin.val_last n).symm))
    · simp [ev, (Nat.cast_pos.2 hn).ne']

/-- Grid points with non-zero weight are close. -/
theorem dist_gp_le {n : ℕ} (hn : 0 < n) {k : Fin q → Fin (n + 1)} {y : Fin q → ℝ}
    (h : Wh n k y ≠ 0) : dist y (gp n k) ≤ 1 / n := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  refine (dist_pi_le_iff (by positivity)).2 fun i => ?_
  have := Wh_ne_zero h i
  rw [Real.dist_eq]
  simp only [gp]
  rw [show y i - (k i : ℝ) / n = ((n : ℝ) * y i - k i) / n by field_simp, abs_div,
    abs_of_pos hn', div_le_div_iff_of_pos_right hn']
  exact this.le

end SemialgMoments.ArithVar.VarN.RayTop
