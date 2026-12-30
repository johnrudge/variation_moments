module

public import SemialgMoments.Families.Unconditional

/-!
# Nilsson germs at `0+`

`NilGerm F`: `F` has a convergent expansion of the shape (eqB) (`ConvExp`) for some parameters.
Closed under sums (`NilGerm.add`, `NilGerm.sum`), multiplication by `r^{-L}` (`NilGerm.mul_zpow`)
and eventual equality (`NilGerm.congr`).
-/

@[expose] public section
noncomputable section

open Complex Filter Topology Set

namespace SemialgMoments.ArithVar

/-- `F` has a convergent expansion (eqB) at `0+`. -/
def NilGerm (F : ℝ → ℂ) : Prop := ∃ (e : ℕ) (k₀ : ℤ) (J : ℕ) (g : ℕ → ℂ → ℂ), ConvExp F e k₀ J g

/-- The rescaling identity behind a change of the ramification index. -/
theorem rescale_term {r : ℝ} (hr : 0 < r) {e d : ℕ} (he : 0 < e) (hd : 0 < d) (k₀ k : ℤ)
    (hk : k ≤ k₀ * d) (z : ℂ → ℂ) :
    ((r ^ ((k₀ : ℝ) / (e : ℝ)) : ℝ) : ℂ) * z ((r ^ ((1 : ℝ) / (e : ℝ)) : ℝ) : ℂ) =
      ((r ^ ((k : ℝ) / ((e * d : ℕ) : ℝ)) : ℝ) : ℂ) *
        (((r ^ ((1 : ℝ) / ((e * d : ℕ) : ℝ)) : ℝ) : ℂ) ^ (k₀ * d - k).toNat *
          z ((((r ^ ((1 : ℝ) / ((e * d : ℕ) : ℝ)) : ℝ) : ℂ)) ^ d)) := by
  have he' : (0 : ℝ) < e := by exact_mod_cast he
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  set s : ℝ := r ^ ((1 : ℝ) / ((e * d : ℕ) : ℝ)) with hs
  have hsd : s ^ d = r ^ ((1 : ℝ) / (e : ℝ)) := by
    rw [hs, ← Real.rpow_natCast, ← Real.rpow_mul hr.le]
    congr 1; push_cast; field_simp
  have hn : ((k₀ * d - k).toNat : ℤ) = k₀ * d - k := Int.toNat_of_nonneg (by omega)
  have hsn : s ^ (k₀ * d - k).toNat = r ^ (((k₀ * d - k : ℤ) : ℝ) / ((e * d : ℕ) : ℝ)) := by
    rw [hs, ← Real.rpow_natCast, ← Real.rpow_mul hr.le]
    congr 1
    rw [show (((k₀ * d - k).toNat : ℕ) : ℝ) = ((k₀ * d - k : ℤ) : ℝ) by exact_mod_cast hn]
    ring
  rw [← ofReal_pow, ← ofReal_pow, hsd, hsn, ← mul_assoc, ← ofReal_mul, ← Real.rpow_add hr]
  congr 3
  push_cast
  field_simp
  ring

/-- Change of parameters of a convergent expansion. -/
theorem ConvExp.lift {P : ℝ → ℂ} {e : ℕ} {k₀ : ℤ} {J : ℕ} {g : ℕ → ℂ → ℂ}
    (h : ConvExp P e k₀ J g) {d : ℕ} (hd : 0 < d) {k : ℤ} (hk : k ≤ k₀ * d) {J' : ℕ}
    (hJ : J ≤ J') :
    ConvExp P (e * d) k J'
      (fun j ζ => if j ≤ J then ζ ^ (k₀ * d - k).toNat * g j (ζ ^ d) else 0) where
  pos := Nat.mul_pos h.pos hd
  an j := by
    split_ifs
    · exact (analyticAt_id.pow _).mul ((h.an j).comp_of_eq (f := fun ζ : ℂ => ζ ^ d)
        (by fun_prop) (by simp [zero_pow hd.ne']))
    · exact analyticAt_const
  eq := by
    filter_upwards [h.eq, self_mem_nhdsWithin] with r hr hr0
    have hr0' : (0 : ℝ) < r := hr0
    rw [hr]
    have hsub : Finset.range (J + 1) = (Finset.range (J' + 1)).filter (· ≤ J) := by
      ext j; simp only [Finset.mem_range, Finset.mem_filter]; omega
    rw [hsub, Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs with hj
    · rw [mul_assoc, rescale_term hr0' h.pos hd k₀ k hk (g j), ← mul_assoc]
    · simp

theorem ConvExp.add' {P Q : ℝ → ℂ} {e : ℕ} {k₀ : ℤ} {J : ℕ} {g g' : ℕ → ℂ → ℂ}
    (h : ConvExp P e k₀ J g) (h' : ConvExp Q e k₀ J g') :
    ConvExp (fun r => P r + Q r) e k₀ J (fun j ζ => g j ζ + g' j ζ) where
  pos := h.pos
  an j := (h.an j).add (h'.an j)
  eq := by
    filter_upwards [h.eq, h'.eq] with r hr hr'
    rw [hr, hr', ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring

theorem NilGerm.add {P Q : ℝ → ℂ} (hP : NilGerm P) (hQ : NilGerm Q) :
    NilGerm fun r => P r + Q r := by
  obtain ⟨e, k₀, J, g, h⟩ := hP
  obtain ⟨e', k₀', J', g', h'⟩ := hQ
  have h1 := h.lift h'.pos (k := min (k₀ * e') (k₀' * e)) (min_le_left _ _) (le_max_left J J')
  have h2 := h'.lift h.pos (k := min (k₀ * e') (k₀' * e)) (min_le_right _ _) (le_max_right J J')
  rw [mul_comm e' e] at h2
  exact ⟨_, _, _, _, h1.add' h2⟩

theorem NilGerm.congr {P Q : ℝ → ℂ} (hP : NilGerm P) (he : P =ᶠ[𝓝[>] (0 : ℝ)] Q) : NilGerm Q := by
  obtain ⟨e, k₀, J, g, h⟩ := hP
  exact ⟨e, k₀, J, g, ⟨h.pos, h.an, by filter_upwards [h.eq, he] with r h1 h2; rw [← h2, h1]⟩⟩

theorem nilGerm_zero : NilGerm fun _ => 0 :=
  ⟨1, 0, 0, fun _ _ => 0, ⟨one_pos, fun _ => analyticAt_const, Eventually.of_forall fun r => by
    simp⟩⟩

theorem NilGerm.sum {ι : Type*} (s : Finset ι) {F : ι → ℝ → ℂ} (h : ∀ i ∈ s, NilGerm (F i)) :
    NilGerm fun r => ∑ i ∈ s, F i r := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using nilGerm_zero
  | insert a s ha ih =>
    have := (h a (Finset.mem_insert_self a s)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
    exact this.congr (Eventually.of_forall fun r => by simp [Finset.sum_insert ha])

/-- Multiplication by `r^{-L}`. -/
theorem NilGerm.mul_pow_inv {P : ℝ → ℂ} (hP : NilGerm P) (L : ℕ) :
    NilGerm fun r => ((r ^ L : ℝ) : ℂ)⁻¹ * P r := by
  obtain ⟨e, k₀, J, g, h⟩ := hP
  refine ⟨e, k₀ - L * e, J, g, ⟨h.pos, h.an, ?_⟩⟩
  filter_upwards [h.eq, self_mem_nhdsWithin] with r hr hr0
  have hr0' : (0 : ℝ) < r := hr0
  have he : (0 : ℝ) < e := by exact_mod_cast h.pos
  rw [hr, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hpow : r ^ (((k₀ - L * e : ℤ) : ℝ) / (e : ℝ)) =
      (r ^ L)⁻¹ * r ^ ((k₀ : ℝ) / (e : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_neg hr0'.le, ← Real.rpow_add hr0']
    congr 1; push_cast; field_simp; ring
  rw [hpow]; push_cast; ring

end SemialgMoments.ArithVar
