module

public import SemialgMoments.Families.ExactCore
public import SemialgMoments.Families.GridSeries

/-!
# The monomial core when the unit does not involve the monomial coordinates

`goodW_vert`: if `u = x^d U` with `U` between positive constants and depending only on the
coordinates where `d = 0`, and the weight is locally analytic on the closed cube, then `(u, w)`
is good. Proof: subdivide into a grid fine enough for uniform monomial expansions of the weight
(`anaL_cells`) and apply the exact case on every cell.
-/

@[expose] public section
noncomputable section

open Complex Filter Topology Set MeasureTheory
open OAI.NumberTheory.Transcendence Geo Rect Problem26

namespace SemialgMoments.ArithVar

variable {N : ℕ}

theorem GoodW.congr_box {u u' : BoxSpace N → ℝ} {w w' : BoxSpace N → ℂ} (h : GoodW u w)
    (hu : ∀ x ∈ box, u x = u' x) (hw : ∀ x ∈ box, w x = w' x) : GoodW u' w' :=
  GoodI.congr h ⟨1, one_pos, fun φ _ => setIntegral_congr_fun Ana.measurableSet_box
    fun x hx => by simp only [hu x hx, hw x hx]⟩

/-- Splitting the coordinates according to the vanishing of `d`. -/
theorem exists_split (d : Fin N → ℕ) (hd : d ≠ 0) :
    ∃ m k : ℕ, ∃ e : Fin N ≃ Fin m ⊕ Fin (k + 1),
      (∀ a, d (e.symm (.inl a)) = 0) ∧ ∀ b, 0 < d (e.symm (.inr b)) := by
  classical
  set p : Fin N → Prop := fun i => d i = 0
  have hpos : 0 < Fintype.card {i // ¬ p i} := by
    obtain ⟨i, hi⟩ : ∃ i, d i ≠ 0 := by
      by_contra h; push Not at h; exact hd (funext h)
    exact Fintype.card_pos_iff.2 ⟨⟨i, hi⟩⟩
  obtain ⟨k, hk⟩ : ∃ k, Fintype.card {i // ¬ p i} = k + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hpos).symm⟩
  let e : Fin N ≃ Fin (Fintype.card {i // p i}) ⊕ Fin (k + 1) :=
    (Equiv.sumCompl p).symm.trans (Equiv.sumCongr (Fintype.equivFin _) (Fintype.equivFinOfCardEq hk))
  refine ⟨_, k, e, fun a => ?_, fun b => ?_⟩
  · simp only [e, Equiv.symm_trans_apply, Equiv.sumCongr_symm, Equiv.sumCongr_apply,
      Sum.map_inl, Equiv.sumCompl_apply_inl]
    exact ((Fintype.equivFin _).symm a).2
  · simp only [e, Equiv.symm_trans_apply, Equiv.sumCongr_symm, Equiv.sumCongr_apply,
      Sum.map_inr, Equiv.sumCompl_apply_inr]
    exact Nat.pos_of_ne_zero ((Fintype.equivFinOfCardEq hk).symm b).2

theorem aff_mem_box {L : ℕ} (hL : 0 < L) (k : Fin N → Fin L) {x : BoxSpace N} (hx : x ∈ box) :
    Ana.aff L k x ∈ box :=
  Ana.cell_subset hL k ((Ana.mem_box_iff_aff hL k x).1 hx)

theorem aff_ge {L : ℕ} (hL : 0 < L) (k : Fin N → Fin L) {x : BoxSpace N} (hx : x ∈ box)
    (i : Fin N) (hk : (k i : ℕ) ≠ 0) : (L : ℝ)⁻¹ ≤ Ana.aff L k x i := by
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  have h1 : (1 : ℝ) ≤ (k i : ℕ) := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hk
  have h2 := ((mem_box.1 hx) i).1
  simp only [Ana.aff]
  rw [inv_eq_one_div]
  exact div_le_div_of_nonneg_right (by linarith) hL'.le

/-- **The vertical case of the monomial core.** -/
theorem goodW_vert (d : Fin N → ℕ) {U : BoxSpace N → ℝ} (hUm : Measurable U)
    (hUdep : ∀ x y : BoxSpace N, (∀ i, d i = 0 → x i = y i) → U x = U y)
    {c0 C0 : ℝ} (hc0 : 0 < c0) (hU : ∀ x ∈ box, c0 ≤ U x ∧ U x ≤ C0)
    {w : BoxSpace N → ℂ} (hw : Ana.AnaL w) :
    GoodW (fun x => (∏ i, x i ^ d i) * U x) w := by
  classical
  obtain ⟨L, hL, hcells⟩ := Ana.anaL_cells hw
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  have hwc : ContinuousOn w tile := hw.continuousOn
  obtain ⟨Cw, hCw⟩ := compact_tile.exists_bound_of_continuousOn hwc
  have hwm : AEStronglyMeasurable w (volume.restrict box) :=
    (hwc.mono box_tile).aestronglyMeasurable Ana.measurableSet_box
  have hfin : IsFiniteMeasure (volume.restrict (box : Set (BoxSpace N))) :=
    inferInstanceAs (IsFiniteMeasure (volume.restrict (MonoDens.cube N)))
  have hwi : IntegrableOn w box := Integrable.of_bound hwm Cw
    ((ae_restrict_iff' Ana.measurableSet_box).2 (Eventually.of_forall fun x hx => hCw x (box_tile hx)))
  have hu : Measurable fun x : BoxSpace N => (∏ i, x i ^ d i) * U x :=
    (Finset.measurable_prod _ fun i _ => (measurable_pi_apply i).pow_const _).mul hUm
  refine goodW_of_cells hL hu hwi fun k => ?_
  set d' : Fin N → ℕ := fun i => if (k i : ℕ) = 0 then d i else 0
  set Uk : BoxSpace N → ℝ := fun x =>
    (∏ i, if (k i : ℕ) = 0 then (L : ℝ)⁻¹ ^ d i else Ana.aff L k x i ^ d i) * U (Ana.aff L k x)
  have hsplit : ∀ x, (∏ i, Ana.aff L k x i ^ d i) * U (Ana.aff L k x) =
      (∏ i, x i ^ d' i) * Uk x := by
    intro x
    simp only [Uk, d', ← mul_assoc, ← Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    split_ifs with h
    · simp only [Ana.aff, h, Nat.cast_zero, zero_add]; rw [div_eq_mul_inv, mul_pow]
    · simp
  -- lower and upper bounds for the cell unit
  have hfac : ∀ x ∈ box, ∀ i, (L : ℝ)⁻¹ ^ d i ≤
      (if (k i : ℕ) = 0 then (L : ℝ)⁻¹ ^ d i else Ana.aff L k x i ^ d i) ∧
      (if (k i : ℕ) = 0 then (L : ℝ)⁻¹ ^ d i else Ana.aff L k x i ^ d i) ≤ 1 := by
    intro x hx i
    have hinv1 : (L : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hL)
    have hy := (mem_box.1 (aff_mem_box hL k hx)) i
    split_ifs with h
    · exact ⟨le_rfl, pow_le_one₀ (by positivity) hinv1⟩
    · exact ⟨pow_le_pow_left₀ (by positivity) (aff_ge hL k hx i h) _, pow_le_one₀ hy.1.le hy.2.le⟩
  have hUk : ∀ x ∈ box, (L : ℝ)⁻¹ ^ (∑ i, d i) * c0 ≤ Uk x ∧ Uk x ≤ C0 := by
    intro x hx
    have hUa := hU _ (aff_mem_box hL k hx)
    have hp1 : (L : ℝ)⁻¹ ^ (∑ i, d i) ≤
        ∏ i, (if (k i : ℕ) = 0 then (L : ℝ)⁻¹ ^ d i else Ana.aff L k x i ^ d i) := by
      rw [← Finset.prod_pow_eq_pow_sum]
      exact Finset.prod_le_prod₀ (fun i _ => by positivity) fun i _ => (hfac x hx i).1
    have hp2 : ∏ i, (if (k i : ℕ) = 0 then (L : ℝ)⁻¹ ^ d i else Ana.aff L k x i ^ d i) ≤ 1 :=
      Finset.prod_le_one₀ (fun i _ => le_trans (by positivity) (hfac x hx i).1)
        fun i _ => (hfac x hx i).2
    have hp0 : 0 ≤ ∏ i, (if (k i : ℕ) = 0 then (L : ℝ)⁻¹ ^ d i else Ana.aff L k x i ^ d i) :=
      le_trans (by positivity) hp1
    constructor
    · exact mul_le_mul hp1 hUa.1 hc0.le hp0
    · calc Uk x ≤ 1 * U (Ana.aff L k x) := mul_le_mul_of_nonneg_right hp2 (hc0.le.trans hUa.1)
        _ ≤ C0 := by rw [one_mul]; exact hUa.2
  have hc0' : 0 < (L : ℝ)⁻¹ ^ (∑ i, d i) * c0 := by positivity
  by_cases hd' : d' = 0
  · -- the cell stays away from the monomial locus
    refine goodW_of_avoid _ hc0' fun x hx hmem => ?_
    have h1 : (∏ i, x i ^ d' i) = 1 := by simp [hd']
    have := (hUk x hx).1
    rw [hsplit x, h1, one_mul] at hmem
    linarith [hmem.2]
  · obtain ⟨m, k', e, he0, hepos⟩ := exists_split d' hd'
    obtain ⟨a, R, hR, ha, hexp⟩ := hcells L le_rfl k
    have hUkm : Measurable Uk := by
      refine (Finset.measurable_prod _ fun i _ => ?_).mul (hUm.comp ?_)
      · split_ifs
        · exact measurable_const
        · exact ((measurable_pi_apply i).const_add _ |>.div_const _).pow_const _
      · exact measurable_pi_iff.2 fun i =>
          ((measurable_pi_apply i).const_add _).div_const _
    have hUkdep : ∀ x y : BoxSpace N, (∀ a, x (e.symm (.inl a)) = y (e.symm (.inl a))) →
        Uk x = Uk y := by
      intro x y hxy
      have hz : ∀ i, d' i = 0 → x i = y i := by
        intro i hi
        rcases h : e i with a | b
        · have := hxy a; rwa [← h, Equiv.symm_apply_apply] at this
        · have := hepos b; rw [← h, Equiv.symm_apply_apply] at this; omega
      simp only [Uk]
      congr 1
      · refine Finset.prod_congr rfl fun i _ => ?_
        split_ifs with h
        · rfl
        · simp only [Ana.aff, hz i (by simp [d', h])]
      · exact hUdep _ _ fun j hj => by simp only [Ana.aff, hz j (by simp [d', hj])]
    have hwk : AEStronglyMeasurable (fun x => w (Ana.aff L k x)) (volume.restrict box) := by
      refine ContinuousOn.aestronglyMeasurable ?_ Ana.measurableSet_box
      refine hwc.comp (Continuous.continuousOn (continuous_pi fun i =>
        ((continuous_apply i).const_add _).div_const _)) fun x hx => box_tile (aff_mem_box hL k hx)
    have := goodW_exact e d' he0 hepos hUkm hUkdep hc0' hUk hR ha hwk hexp
    exact this.congr_box (fun x _ => (hsplit x).symm) fun x _ => rfl

end SemialgMoments.ArithVar
