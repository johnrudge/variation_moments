module

public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Log-monomial sums on `(0, 1]` with coefficient bounds

`LMRep Λ K B H`: on `(0, 1]`, `H r = Σ_{μ ∈ Λ, j < K} a_{μ j} (-log r)^j r^μ` with `Σ |a_{μ j}| ≤ B`.

The main result `LMRep.step` is the effect of the multiplicative-convolution step
`H ↦ r^λ ∫_r^1 H(s) s^{-λ-1} ds` used for densities of monomial maps: nodes `Λ ∪ {λ}`, log
degree `+1`, and bound multiplied by `2 K! E^K` when all nodes differ from `λ` by elements of
`E⁻¹ ℤ`.
-/

@[expose] public section
noncomputable section

open Real Set Finset intervalIntegral

namespace SemialgMoments.LogMono

/-- `(-log r)^j r^μ`. -/
def lmono (μ : ℝ) (j : ℕ) (r : ℝ) : ℝ := (-Real.log r) ^ j * r ^ μ

/-- Log-monomial representation on `(0,1]` with nodes `Λ`, log degree `< K`, coefficient mass
`≤ B`. -/
def LMRep (Λ : Finset ℝ) (K : ℕ) (B : ℝ) (H : ℝ → ℝ) : Prop :=
  ∃ a : ℝ → ℕ → ℝ, (∑ μ ∈ Λ, ∑ j ∈ range K, |a μ j|) ≤ B ∧
    ∀ r ∈ Ioc (0 : ℝ) 1, H r = ∑ μ ∈ Λ, ∑ j ∈ range K, a μ j * lmono μ j r

namespace LMRep

variable {Λ Λ' : Finset ℝ} {K K' : ℕ} {B B' : ℝ} {H H' : ℝ → ℝ}

theorem congr (h : LMRep Λ K B H) (he : ∀ r ∈ Ioc (0 : ℝ) 1, H r = H' r) : LMRep Λ K B H' := by
  obtain ⟨a, ha, hH⟩ := h
  exact ⟨a, ha, fun r hr => (he r hr).symm.trans (hH r hr)⟩

theorem mono (h : LMRep Λ K B H) (hΛ : Λ ⊆ Λ') (hK : K ≤ K') (hB : B ≤ B') :
    LMRep Λ' K' B' H := by
  classical
  obtain ⟨a, ha, hH⟩ := h
  let a' : ℝ → ℕ → ℝ := fun μ j => if μ ∈ Λ ∧ j < K then a μ j else 0
  have hsum : ∀ g : ℝ → ℕ → ℝ, (∀ μ j, ¬ (μ ∈ Λ ∧ j < K) → g μ j = 0) →
      ∑ μ ∈ Λ', ∑ j ∈ range K', g μ j = ∑ μ ∈ Λ, ∑ j ∈ range K, g μ j := by
    intro g hg
    rw [← Finset.sum_subset hΛ (fun μ _ hμ => Finset.sum_eq_zero fun j _ => hg μ j
      (fun h => hμ h.1))]
    refine Finset.sum_congr rfl fun μ hμ => ?_
    exact (Finset.sum_subset (Finset.range_subset_range.2 hK) fun j _ hj =>
      hg μ j fun h => hj (Finset.mem_range.2 h.2)).symm
  refine ⟨a', ?_, fun r hr => ?_⟩
  · rw [hsum (fun μ j => |a' μ j|) fun μ j h => by simp [a', h]]
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun μ hμ => Finset.sum_congr rfl
      fun j hj => ?_)) (ha.trans hB)
    simp [a', hμ, Finset.mem_range.1 hj]
  · rw [hsum (fun μ j => a' μ j * lmono μ j r) fun μ j h => by simp [a', h], hH r hr]
    refine Finset.sum_congr rfl fun μ hμ => Finset.sum_congr rfl fun j hj => ?_
    simp [a', hμ, Finset.mem_range.1 hj]

theorem zero : LMRep ∅ 0 0 (fun _ => 0) := ⟨fun _ _ => 0, by simp, fun r _ => by simp⟩

theorem add (h : LMRep Λ K B H) (h' : LMRep Λ' K' B' H') :
    LMRep (Λ ∪ Λ') (max K K') (B + B') (fun r => H r + H' r) := by
  obtain ⟨a, ha, hH⟩ := h.mono (Λ' := Λ ∪ Λ') (K' := max K K') subset_union_left
    (le_max_left _ _) le_rfl
  obtain ⟨b, hb, hH'⟩ := h'.mono (Λ' := Λ ∪ Λ') (K' := max K K') subset_union_right
    (le_max_right _ _) le_rfl
  refine ⟨fun μ j => a μ j + b μ j, ?_, fun r hr => ?_⟩
  · refine le_trans (Finset.sum_le_sum fun μ _ => Finset.sum_le_sum fun j _ =>
      abs_add_le (a μ j) (b μ j)) ?_
    simp only [Finset.sum_add_distrib]
    exact add_le_add ha hb
  · show H r + H' r = _
    rw [hH r hr, hH' r hr, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring

theorem smul (h : LMRep Λ K B H) (c : ℝ) : LMRep Λ K (|c| * B) (fun r => c * H r) := by
  obtain ⟨a, ha, hH⟩ := h
  refine ⟨fun μ j => c * a μ j, ?_, fun r hr => ?_⟩
  · simp only [abs_mul, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left ha (abs_nonneg c)
  · show c * H r = _
    rw [hH r hr, Finset.mul_sum]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring

theorem single (μ : ℝ) (j : ℕ) : LMRep {μ} (j + 1) 1 (lmono μ j) := by
  classical
  refine ⟨fun ν i => if i = j then 1 else 0, ?_, fun r _ => ?_⟩
  · rw [Finset.sum_singleton, Finset.sum_eq_single j (fun i _ hi => by simp [hi]) (by simp)]
    simp
  · simp [Finset.sum_ite_eq', Finset.mem_range]

theorem nonneg (h : LMRep Λ K B H) : 0 ≤ B ∨ (Λ = ∅ ∨ K = 0) := by
  obtain ⟨a, ha, -⟩ := h
  left
  exact le_trans (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) ha

theorem sum {ι : Type*} (s : Finset ι) {Λi : ι → Finset ℝ} {Bi : ι → ℝ} {Hi : ι → ℝ → ℝ}
    (h : ∀ i ∈ s, LMRep (Λi i) K (Bi i) (Hi i)) :
    LMRep (s.biUnion Λi) K (∑ i ∈ s, Bi i) (fun r => ∑ i ∈ s, Hi i r) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact (zero.mono (empty_subset _) (Nat.zero_le K) le_rfl).congr (fun r _ => by simp)
  | insert i s hi ih =>
    have h1 := (h i (mem_insert_self i s)).add (ih fun j hj => h j (mem_insert_of_mem hj))
    rw [max_self] at h1
    refine (h1.mono (by rw [Finset.biUnion_insert]) le_rfl (by
      rw [Finset.sum_insert hi])).congr fun r _ => ?_
    rw [Finset.sum_insert hi]

end LMRep

/-! ## The integrals `∫_r^1 (-log s)^j s^{β-1} ds` -/

/-- `∫_r^1 (-log s)^j s^{β-1} ds`. -/
def J (j : ℕ) (β r : ℝ) : ℝ := ∫ s in r..1, (-Real.log s) ^ j * s ^ (β - 1)

theorem uIcc_pos {r s : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) (hs : s ∈ uIcc r 1) : 0 < s := by
  rw [uIcc_of_le hr1] at hs; exact hr.trans_le hs.1

theorem contOn_lm (j : ℕ) (β : ℝ) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    ContinuousOn (fun s => (-Real.log s) ^ j * s ^ β) (uIcc r 1) := by
  intro s hs
  have hs0 := uIcc_pos hr hr1 hs
  exact (((continuousAt_log hs0.ne').neg.pow j).mul
    (continuousAt_id.rpow_const (Or.inl hs0.ne'))).continuousWithinAt

theorem J_zero (j : ℕ) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    J j 0 r = (-Real.log r) ^ (j + 1) / (j + 1) := by
  have hd : ∀ s ∈ uIcc r 1, HasDerivAt (fun s => -((-Real.log s) ^ (j + 1) / (j + 1)))
      ((-Real.log s) ^ j * s ^ ((0 : ℝ) - 1)) s := by
    intro s hs
    have hs0 := uIcc_pos hr hr1 hs
    have h0 : HasDerivAt (fun x => -Real.log x) (-s⁻¹) s := (hasDerivAt_log hs0.ne').neg
    convert ((h0.pow (j + 1)).div_const ((j : ℝ) + 1)).neg using 1
    rw [zero_sub, rpow_neg_one]
    simp only [Nat.add_sub_cancel]
    push_cast
    field_simp
  rw [J, integral_eq_sub_of_hasDerivAt hd ((contOn_lm j (0 - 1) hr hr1).intervalIntegrable)]
  simp

theorem J_base {β : ℝ} (hβ : β ≠ 0) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    J 0 β r = (1 - r ^ β) / β := by
  have hd : ∀ s ∈ uIcc r 1, HasDerivAt (fun s => s ^ β / β) ((-Real.log s) ^ 0 * s ^ (β - 1))
      s := by
    intro s hs
    have hs0 := uIcc_pos hr hr1 hs
    convert (hasDerivAt_rpow_const (p := β) (Or.inl hs0.ne')).div_const β using 1
    field_simp
  rw [J, integral_eq_sub_of_hasDerivAt hd ((contOn_lm 0 (β - 1) hr hr1).intervalIntegrable)]
  simp [one_rpow]
  ring

theorem J_succ (j : ℕ) {β : ℝ} (hβ : β ≠ 0) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    J (j + 1) β r = -((-Real.log r) ^ (j + 1) * r ^ β / β) + (j + 1) / β * J j β r := by
  have hu : ∀ s ∈ uIcc r 1, HasDerivAt (fun s => (-Real.log s) ^ (j + 1))
      ((j + 1 : ℕ) * (-Real.log s) ^ j * (-s⁻¹)) s := by
    intro s hs
    have h0 : HasDerivAt (fun x => -Real.log x) (-s⁻¹) s :=
      (hasDerivAt_log (uIcc_pos hr hr1 hs).ne').neg
    convert h0.pow (j + 1) using 1
    simp
  have hv : ∀ s ∈ uIcc r 1, HasDerivAt (fun s => s ^ β / β) (s ^ (β - 1)) s := by
    intro s hs
    convert (hasDerivAt_rpow_const (p := β) (Or.inl (uIcc_pos hr hr1 hs).ne')).div_const β
      using 1
    field_simp
  have hu' : IntervalIntegrable (fun s => ((j + 1 : ℕ) : ℝ) * (-Real.log s) ^ j * (-s⁻¹))
      MeasureTheory.volume r 1 := by
    refine ContinuousOn.intervalIntegrable fun s hs => ?_
    have hs0 := uIcc_pos hr hr1 hs
    exact ((continuousAt_const.mul ((continuousAt_log hs0.ne').neg.pow j)).mul
      (continuousAt_inv₀ hs0.ne').neg).continuousWithinAt
  have hv' : IntervalIntegrable (fun s => s ^ (β - 1)) MeasureTheory.volume r 1 := by
    refine ContinuousOn.intervalIntegrable fun s hs => ?_
    exact (continuousAt_id.rpow_const (Or.inl (uIcc_pos hr hr1 hs).ne')).continuousWithinAt
  have ibp := integral_mul_deriv_eq_deriv_mul hu hv hu' hv'
  have hJ : ∫ s in r..1, ((j + 1 : ℕ) : ℝ) * (-Real.log s) ^ j * (-s⁻¹) * (s ^ β / β) =
      -((j + 1) / β * J j β r) := by
    rw [J, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_neg]
    refine integral_congr fun s hs => ?_
    have hs0 := uIcc_pos hr hr1 hs
    rw [rpow_sub_one hs0.ne']
    push_cast
    field_simp
  rw [J, ibp, hJ]
  simp
  ring

/-! ## One convolution term -/

/-- The bound for one term of log degree `j`. -/
def Bt (j : ℕ) (E : ℝ) : ℝ := 2 * (j + 1).factorial * E ^ (j + 1)

theorem Bt_succ (j : ℕ) (E : ℝ) : Bt (j + 1) E = (j + 2) * E * Bt j E := by
  unfold Bt
  rw [Nat.factorial_succ (j + 1)]
  push_cast
  ring

theorem one_le_Bt {E : ℝ} (hE : 1 ≤ E) (j : ℕ) : 1 ≤ Bt j E := by
  unfold Bt
  have h2 : (1 : ℝ) ≤ (j + 1).factorial := by
    exact_mod_cast Nat.succ_le_of_lt (Nat.factorial_pos _)
  have h3 : (1 : ℝ) ≤ E ^ (j + 1) := one_le_pow₀ hE
  nlinarith

theorem Bt_mono {E : ℝ} (hE : 1 ≤ E) {j k : ℕ} (h : j ≤ k) : Bt j E ≤ Bt k E := by
  unfold Bt
  have h1 : ((j + 1).factorial : ℝ) ≤ (k + 1).factorial := by
    exact_mod_cast Nat.factorial_le (by omega)
  have h2 : E ^ (j + 1) ≤ E ^ (k + 1) := pow_le_pow_right₀ hE (by omega)
  have h3 : (0 : ℝ) ≤ E ^ (j + 1) := by positivity
  have h4 : (0 : ℝ) ≤ ((k + 1).factorial : ℝ) := by positivity
  nlinarith

/-- The term `r^λ ∫_r^1 (-log s)^j s^{μ-λ-1} ds` for `μ ≠ λ`. -/
theorem term_ne {μ l E : ℝ} (hE : 1 ≤ E) (hsep : 1 / E ≤ |μ - l|) (j : ℕ) :
    LMRep {μ, l} (j + 2) (Bt j E) (fun r => r ^ l * J j (μ - l) r) := by
  have hβ : μ - l ≠ 0 := fun h => by
    rw [h, abs_zero] at hsep; exact absurd hsep (not_le.2 (by positivity))
  have hinv : 1 / |μ - l| ≤ E := by
    rw [div_le_iff₀ (abs_pos.2 hβ)]
    rw [div_le_iff₀ (by linarith)] at hsep
    linarith
  have hE0 : (0 : ℝ) < E := by linarith
  have hlm : ∀ r ∈ Ioc (0 : ℝ) 1, r ^ l * r ^ (μ - l) = r ^ μ := fun r hr => by
    rw [← rpow_add hr.1]; ring_nf
  induction j with
  | zero =>
    have h := ((LMRep.single l 0).smul (1 / (μ - l))).add ((LMRep.single μ 0).smul
      (-(1 / (μ - l))))
    refine (h.mono (by intro x; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto) (by omega) ?_).congr fun r hr => ?_
    · unfold Bt
      simp only [abs_neg, mul_one, abs_div, abs_one]
      rw [one_div] at hinv
      norm_num
      linarith
    · rw [J_base hβ hr.1 hr.2]
      simp only [lmono, pow_zero, one_mul]
      rw [← hlm r hr]
      field_simp
      ring_nf
  | succ j ih =>
    have h := ((LMRep.single μ (j + 1)).smul (-(1 / (μ - l)))).add
      (ih.smul ((j + 1) / (μ - l)))
    refine (h.mono (by intro x; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto) (by omega) ?_).congr fun r hr => ?_
    · have hj : |((j : ℝ) + 1) / (μ - l)| ≤ (j + 1) * E := by
        rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < j + 1), div_eq_mul_one_div]
        exact mul_le_mul_of_nonneg_left hinv (by positivity)
      have hb : 0 ≤ Bt j E := by unfold Bt; positivity
      have : |-(1 / (μ - l))| * 1 + |((j : ℝ) + 1) / (μ - l)| * Bt j E ≤
          E + (j + 1) * E * Bt j E := by
        rw [abs_neg, mul_one, abs_div, abs_one]
        exact add_le_add hinv (mul_le_mul_of_nonneg_right hj hb)
      refine this.trans ?_
      rw [Bt_succ]
      have h1 := one_le_Bt hE j
      nlinarith
    · rw [J_succ j hβ hr.1 hr.2]
      simp only [lmono]
      rw [← hlm r hr]
      field_simp

/-- The term for `μ = λ`. -/
theorem term_eq {l E : ℝ} (hE : 1 ≤ E) (j : ℕ) :
    LMRep {l} (j + 2) (Bt j E) (fun r => r ^ l * J j (l - l) r) := by
  refine ((LMRep.single l (j + 1)).smul (1 / (j + 1))).mono subset_rfl le_rfl ?_ |>.congr
    fun r hr => ?_
  · rw [abs_of_pos (by positivity), mul_one]
    unfold Bt
    have h1 : 1 / ((j : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    have h2 : (1 : ℝ) ≤ (j + 1).factorial := by
      exact_mod_cast Nat.succ_le_of_lt (Nat.factorial_pos _)
    have h3 : (1 : ℝ) ≤ E ^ (j + 1) := one_le_pow₀ hE
    nlinarith
  · rw [sub_self, J_zero j hr.1 hr.2]
    simp only [lmono]
    ring

/-! ## The convolution step -/

/-- **The convolution step.** -/
theorem LMRep.step {Λ : Finset ℝ} {K : ℕ} {B : ℝ} {H : ℝ → ℝ} (h : LMRep Λ K B H) {l E : ℝ}
    (hE : 1 ≤ E) (hlat : ∀ μ ∈ Λ, μ = l ∨ 1 / E ≤ |μ - l|) :
    LMRep (insert l Λ) (K + 1) (Bt K E * B)
      (fun r => r ^ l * ∫ s in r..1, H s * s ^ (-l - 1)) := by
  classical
  obtain ⟨a, ha, hH⟩ := h
  have hterm : ∀ μ ∈ Λ, ∀ j ∈ range K, LMRep (insert l Λ) (K + 1) (|a μ j| * Bt K E)
      (fun r => a μ j * (r ^ l * J j (μ - l) r)) := by
    intro μ hμ j hj
    have hjK : j + 2 ≤ K + 1 := by have := Finset.mem_range.1 hj; omega
    have hB : |a μ j| * Bt j E ≤ |a μ j| * Bt K E :=
      mul_le_mul_of_nonneg_left (Bt_mono hE (by have := Finset.mem_range.1 hj; omega))
        (abs_nonneg _)
    rcases hlat μ hμ with rfl | hs
    · exact ((term_eq hE j).smul (a μ j)).mono (by simp) hjK hB
    · exact ((term_ne hE hs j).smul (a μ j)).mono
        (by intro x; simp only [Finset.mem_insert, Finset.mem_singleton]; rintro (rfl | rfl) <;> simp [hμ])
        hjK hB
  have hs := LMRep.sum Λ fun μ hμ => LMRep.sum (range K) (hterm μ hμ)
  refine (hs.mono (by simp [Finset.biUnion_subset_iff_forall_subset])
    le_rfl ?_).congr fun r hr => ?_
  · rw [mul_comm]
    simp only [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right ha (by unfold Bt; positivity)
  · show _ = r ^ l * ∫ s in r..1, H s * s ^ (-l - 1)
    have hint : ∀ μ j, IntervalIntegrable (fun s => a μ j * ((-Real.log s) ^ j *
        s ^ ((μ - l) - 1))) MeasureTheory.volume r 1 := fun μ j =>
      ((contOn_lm j _ hr.1 hr.2).intervalIntegrable).const_mul _
    have hc : ∫ s in r..1, H s * s ^ (-l - 1) =
        ∫ s in r..1, ∑ μ ∈ Λ, ∑ j ∈ range K, a μ j * ((-Real.log s) ^ j * s ^ ((μ - l) - 1)) := by
      refine integral_congr fun s hs => ?_
      have hs0 := uIcc_pos hr.1 hr.2 hs
      have hs1 : s ∈ Ioc (0 : ℝ) 1 := by
        rw [uIcc_of_le hr.2] at hs; exact ⟨hs0, hs.2⟩
      rw [hH s hs1, Finset.sum_mul]
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [lmono]
      rw [mul_assoc, mul_assoc, ← rpow_add hs0]
      ring_nf
    have hint2 : ∀ μ, IntervalIntegrable (fun s => ∑ j ∈ range K, a μ j * ((-Real.log s) ^ j *
        s ^ ((μ - l) - 1))) MeasureTheory.volume r 1 := fun μ =>
      ContinuousOn.intervalIntegrable (continuousOn_finsetSum _ fun j _ =>
        continuousOn_const.mul (contOn_lm j _ hr.1 hr.2))
    rw [hc, intervalIntegral.integral_finsetSum fun μ _ => hint2 μ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [intervalIntegral.integral_finsetSum fun j _ => hint μ j, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [intervalIntegral.integral_const_mul, J]
    ring

theorem LMRep.continuousOn {Λ : Finset ℝ} {K : ℕ} {B : ℝ} {H : ℝ → ℝ} (h : LMRep Λ K B H) :
    ContinuousOn H (Ioc 0 1) := by
  obtain ⟨a, -, hH⟩ := h
  refine (continuousOn_finsetSum _ fun μ _ => continuousOn_finsetSum _ fun j _ =>
    continuousOn_const.mul fun r hr => ?_).congr hH
  exact (((continuousAt_log hr.1.ne').neg.pow j).mul
    (continuousAt_id.rpow_const (Or.inl hr.1.ne'))).continuousWithinAt

end SemialgMoments.LogMono
