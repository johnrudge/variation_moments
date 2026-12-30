module

public import SemialgMoments.Families.Radial

/-!
# Radial filling between two graphs

Triangulation, stage T5i. One step of the recursive construction of the homeomorphism onto `S`.
The data are a set `D` (a closed simplex), its face `F` (where `s = 0`), a radial parameter `s` and
a radial projection `r : D → F`. Two continuous graphs `lo ≤ hi` on `D`, strictly ordered where
`s > 0`, bound everything. A continuous function `B` on `F` between them is the face data, and
`θ` with values in `[0, 1]` is the interior data.

`fill = lo + (1 - s) T + (gap - (1 - s) min gap (gap ∘ r)) θ`, where
`T = (B ∘ r - lo ∘ r) gap / max (gap ∘ r) gap`. On the face this is `B`, and where `s = 1` it is
`lo + θ gap`.

* `fill_face`: `fill = B` on `F`;
* `fill_mem`: `lo ≤ fill ≤ hi`;
* **`continuousOn_fill`**: `fill` is continuous on `D`;
* `fill_mono`: monotone in `B` and `θ`, strictly in `θ` where `s > 0`.
-/

@[expose] public section
noncomputable section

open Set Filter Topology

namespace SemialgMoments.Families.OMin

variable {E : Type*} [TopologicalSpace E]

/-- The radial filling. -/
def fill (s : E → ℝ) (r : E → E) (lo hi B θ : E → ℝ) (p : E) : ℝ :=
  lo p + (1 - s p) * ((B (r p) - lo (r p)) * (hi p - lo p) /
      max (hi (r p) - lo (r p)) (hi p - lo p)) +
    ((hi p - lo p) - (1 - s p) * min (hi p - lo p) (hi (r p) - lo (r p))) * θ p

/-- The hypotheses on the radial structure and the bounds. -/
structure FillData (D F : Set E) (s : E → ℝ) (r : E → E) (lo hi : E → ℝ) : Prop where
  sub : F ⊆ D
  cs : ContinuousOn s D
  s01 : ∀ p ∈ D, 0 ≤ s p ∧ s p ≤ 1
  sF : ∀ p ∈ D, s p = 0 ↔ p ∈ F
  cr : ContinuousOn r (D ∩ {p | s p ≠ 1})
  rF : ∀ p ∈ D, s p ≠ 1 → r p ∈ F
  rid : ∀ p ∈ F, r p = p
  clo : ContinuousOn lo D
  chi : ContinuousOn hi D
  le : ∀ p ∈ D, lo p ≤ hi p
  lt : ∀ p ∈ D, 0 < s p → lo p < hi p

theorem mul_div_max {a g : ℝ} (ha : 0 ≤ a) (hg : 0 ≤ g) : a * g / max a g = min a g := by
  rcases le_total a g with h | h
  · rw [max_eq_right h, min_eq_left h]
    rcases eq_or_lt_of_le hg with h0 | h0
    · rw [← h0] at h ⊢; simp; linarith
    · rw [mul_div_assoc, div_self h0.ne', mul_one]
  · rw [max_eq_left h, min_eq_right h]
    rcases eq_or_lt_of_le ha with h0 | h0
    · rw [← h0] at h ⊢; simp; linarith
    · rw [mul_comm, mul_div_assoc, div_self h0.ne', mul_one]

variable {D F : Set E} {s : E → ℝ} {r : E → E} {lo hi : E → ℝ}

section
variable (hd : FillData D F s r lo hi) {B θ : E → ℝ}
  (hBb : ∀ p ∈ F, lo p ≤ B p ∧ B p ≤ hi p)
include hd hBb

theorem fill_face (θ : E → ℝ) {p : E} (hp : p ∈ F) : fill s r lo hi B θ p = B p := by
  have hs : s p = 0 := (hd.sF p (hd.sub hp)).2 hp
  have hr : r p = p := hd.rid p hp
  unfold fill
  rw [hs, hr, max_self, min_self, sub_zero, one_mul, one_mul, sub_self, zero_mul, add_zero]
  rcases eq_or_lt_of_le (hd.le p (hd.sub hp)) with he | hlt
  · have : B p = lo p := le_antisymm (by rw [he]; exact (hBb p hp).2) (hBb p hp).1
    have hz : hi p - lo p = 0 := by rw [he]; ring
    rw [hz, this]; simp
  · have hg : hi p - lo p ≠ 0 := (sub_pos.2 hlt).ne'
    rw [mul_div_assoc, div_self hg, mul_one]; ring

/-- Bounds for the interpolated quantity. -/
theorem fill_T {p : E} (hp : p ∈ D) (hs1 : s p ≠ 1) :
    0 ≤ (B (r p) - lo (r p)) * (hi p - lo p) / max (hi (r p) - lo (r p)) (hi p - lo p) ∧
    (B (r p) - lo (r p)) * (hi p - lo p) / max (hi (r p) - lo (r p)) (hi p - lo p) ≤
      min (hi p - lo p) (hi (r p) - lo (r p)) ∧
    min (hi p - lo p) (hi (r p) - lo (r p)) ≤ hi p - lo p ∧
    0 ≤ min (hi p - lo p) (hi (r p) - lo (r p)) := by
  have hrF := hd.rF p hp hs1
  obtain ⟨hB1, hB2⟩ := hBb _ hrF
  have hg := sub_nonneg.2 (hd.le p hp)
  have hgr := sub_nonneg.2 (hd.le _ (hd.sub hrF))
  refine ⟨div_nonneg (mul_nonneg (by linarith) hg) (le_max_of_le_left hgr), ?_,
    min_le_left _ _, le_min hg hgr⟩
  rw [min_comm, ← mul_div_max hgr hg]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hg)
    (le_max_of_le_left hgr)

theorem fill_mem (hθb : ∀ p ∈ D, 0 ≤ θ p ∧ θ p ≤ 1) {p : E} (hp : p ∈ D) :
    lo p ≤ fill s r lo hi B θ p ∧ fill s r lo hi B θ p ≤ hi p := by
  have hg := sub_nonneg.2 (hd.le p hp)
  obtain ⟨hs0, hs1⟩ := hd.s01 p hp
  obtain ⟨hθ0, hθ1⟩ := hθb p hp
  unfold fill
  by_cases hs : s p = 1
  · rw [hs]; simp only [sub_self, zero_mul, add_zero, sub_zero]
    constructor <;> nlinarith
  · obtain ⟨hT0, hTm, hmg, hm0⟩ := fill_T hd hBb hp hs
    set T := (B (r p) - lo (r p)) * (hi p - lo p) / max (hi (r p) - lo (r p)) (hi p - lo p)
    set m := min (hi p - lo p) (hi (r p) - lo (r p))
    have h1 : 0 ≤ hi p - lo p - (1 - s p) * m := by nlinarith
    have hA := mul_nonneg (sub_nonneg.2 hs1) hT0
    have hB := mul_nonneg h1 hθ0
    have hC := mul_le_mul_of_nonneg_left hθ1 h1
    have hD := mul_le_mul_of_nonneg_left hTm (sub_nonneg.2 hs1)
    constructor <;> nlinarith

/-- **The filling is continuous.** -/
theorem continuousOn_fill (hB : ContinuousOn B F) (hθ : ContinuousOn θ (D ∩ {p | 0 < s p}))
    (hθb : ∀ p ∈ D, 0 ≤ θ p ∧ θ p ≤ 1) : ContinuousOn (fill s r lo hi B θ) D := by
  intro p hp
  -- notation
  set g : E → ℝ := fun q => hi q - lo q with hg_def
  set a : E → ℝ := fun q => hi (r q) - lo (r q) with ha_def
  set T : E → ℝ := fun q => (B (r q) - lo (r q)) * g q / max (a q) (g q) with hT_def
  set m : E → ℝ := fun q => min (g q) (a q) with hm_def
  have hfill : fill s r lo hi B θ = fun q => lo q + (1 - s q) * T q + (g q - (1 - s q) * m q) * θ q :=
    rfl
  have cs := hd.cs p hp
  have clo := hd.clo p hp
  have chi := hd.chi p hp
  have cg : ContinuousWithinAt g D p := chi.sub clo
  obtain ⟨hs0, hs1⟩ := hd.s01 p hp
  -- bounds valid everywhere on `D`
  have hbd : ∀ q ∈ D, |(1 - s q) * T q| ≤ (1 - s q) * g q ∧ |(1 - s q) * m q| ≤ (1 - s q) * g q := by
    intro q hq
    obtain ⟨hq0, hq1⟩ := hd.s01 q hq
    by_cases hsq : s q = 1
    · rw [hsq]; simp
    · obtain ⟨hT0, hTm, hmg, hm0⟩ := fill_T hd hBb hq hsq
      rw [abs_of_nonneg (mul_nonneg (sub_nonneg.2 hq1) hT0),
        abs_of_nonneg (mul_nonneg (sub_nonneg.2 hq1) hm0)]
      exact ⟨mul_le_mul_of_nonneg_left (hTm.trans hmg) (sub_nonneg.2 hq1),
        mul_le_mul_of_nonneg_left hmg (sub_nonneg.2 hq1)⟩
  -- continuity of the radial data where `s p ≠ 1`
  have hrad : s p ≠ 1 → ContinuousWithinAt (fun q => B (r q) - lo (r q)) D p ∧
      ContinuousWithinAt a D p ∧ ContinuousWithinAt m D p := by
    intro hs
    have hN : D ∩ {q | s q ≠ 1} ∈ 𝓝[D] p :=
      inter_mem self_mem_nhdsWithin (cs.eventually (isOpen_ne.mem_nhds hs))
    have cr : ContinuousWithinAt r (D ∩ {q | s q ≠ 1}) p := hd.cr p ⟨hp, hs⟩
    have hmap : MapsTo r (D ∩ {q | s q ≠ 1}) F := fun q hq => hd.rF q hq.1 hq.2
    have hrp := hd.rF p hp hs
    have c1 : ContinuousWithinAt (B ∘ r) D p := ((hB _ hrp).comp cr hmap).mono_of_mem_nhdsWithin hN
    have c2 : ContinuousWithinAt (lo ∘ r) D p :=
      (((hd.clo.mono hd.sub) _ hrp).comp cr hmap).mono_of_mem_nhdsWithin hN
    have c3 : ContinuousWithinAt (hi ∘ r) D p :=
      (((hd.chi.mono hd.sub) _ hrp).comp cr hmap).mono_of_mem_nhdsWithin hN
    have ca : ContinuousWithinAt a D p := c3.sub c2
    exact ⟨c1.sub c2, ca, cg.min ca⟩
  show Tendsto _ _ _
  rw [hfill]
  rcases eq_or_lt_of_le hs1 with hs | hs
  · -- apex: `s p = 1`
    have hθc : ContinuousWithinAt θ D p :=
      (hθ p ⟨hp, show 0 < s p by rw [hs]; norm_num⟩).mono_of_mem_nhdsWithin
        (inter_mem self_mem_nhdsWithin (cs.eventually (Ioi_mem_nhds (by rw [hs]; norm_num))))
    have hmain : Tendsto (fun q => lo q + g q * θ q) (𝓝[D] p) (𝓝 (lo p + g p * θ p)) :=
      clo.add (cg.mul hθc)
    have herr : Tendsto (fun q => (1 - s q) * T q - (1 - s q) * m q * θ q) (𝓝[D] p) (𝓝 0) := by
      refine squeeze_zero_norm' ?_ (?_ : Tendsto (fun q => (1 - s q) * g q * 2) _ _)
      · filter_upwards [self_mem_nhdsWithin] with q hq
        obtain ⟨h1, h2⟩ := hbd q hq
        obtain ⟨hθ0, hθ1⟩ := hθb q hq
        rw [Real.norm_eq_abs]
        have : |(1 - s q) * m q * θ q| ≤ (1 - s q) * g q := by
          rw [abs_mul, abs_of_nonneg hθ0]
          nlinarith [abs_nonneg ((1 - s q) * m q)]
        calc _ ≤ |(1 - s q) * T q| + |(1 - s q) * m q * θ q| := abs_sub _ _
          _ ≤ _ := by linarith
      · have := ((tendsto_const_nhds (x := (1 : ℝ))).sub cs).mul cg |>.mul_const 2
        simpa [hs] using this
    have := hmain.add herr
    convert this using 1
    · ext q; ring
    · congr 1; show _ + (1 - s p) * _ + _ = _; rw [hs]; ring
  rcases eq_or_lt_of_le hs0 with hs0' | hspos
  · -- face: `s p = 0`
    have hpF : p ∈ F := (hd.sF p hp).1 hs0'.symm
    obtain ⟨cBr, ca, cm⟩ := hrad (by rw [← hs0']; norm_num)
    have hrp : r p = p := hd.rid p hpF
    have hap : a p = g p := by simp only [ha_def, hg_def, hrp]
    -- the `θ`-term tends to `0`
    have hfac : Tendsto (fun q => g q - (1 - s q) * m q) (𝓝[D] p) (𝓝 0) := by
      have := cg.sub (((tendsto_const_nhds (x := (1 : ℝ))).sub cs).mul cm)
      have hmp : m p = g p := by show min (g p) (a p) = g p; rw [hap, min_self]
      have hval : g p - (1 - s p) * m p = 0 := by rw [hmp, ← hs0']; ring
      rw [← hval]; exact this
    have h3 : Tendsto (fun q => (g q - (1 - s q) * m q) * θ q) (𝓝[D] p) (𝓝 0) := by
      refine squeeze_zero_norm' ?_ (hfac.norm.trans_eq (by simp) : Tendsto (fun q => ‖g q - (1 - s q) * m q‖) _ _)
      filter_upwards [self_mem_nhdsWithin] with q hq
      obtain ⟨hθ0, hθ1⟩ := hθb q hq
      rw [norm_mul, Real.norm_eq_abs (θ q), abs_of_nonneg hθ0]
      exact mul_le_of_le_one_right (norm_nonneg _) hθ1
    -- the `T`-term tends to `B p - lo p`
    have h2 : Tendsto (fun q => (1 - s q) * T q) (𝓝[D] p) (𝓝 (B p - lo p)) := by
      rcases eq_or_lt_of_le (sub_nonneg.2 (hd.le p hp)) with hg0 | hgpos
      · have hBp : B p - lo p = 0 := by
          have := hBb p hpF; linarith
        rw [hBp]
        refine squeeze_zero_norm' ?_ (?_ : Tendsto (fun q => (1 - s q) * g q) _ _)
        · filter_upwards [self_mem_nhdsWithin] with q hq
          exact (hbd q hq).1
        · have := ((tendsto_const_nhds (x := (1 : ℝ))).sub cs).mul cg
          convert this using 2
          show (0 : ℝ) = (1 - s p) * g p
          rw [← hs0', show g p = 0 from hg0.symm]; ring
      · have hmax : max (a p) (g p) ≠ 0 := (lt_max_of_lt_right hgpos).ne'
        have := ((tendsto_const_nhds (x := (1 : ℝ))).sub cs).mul
          ((cBr.mul cg).div (ca.max cg) hmax)
        convert this using 2
        show B p - lo p = (1 - s p) * ((B (r p) - lo (r p)) * g p / max (a p) (g p))
        rw [← hs0', hap, max_self, hrp, sub_zero, one_mul, mul_div_assoc,
          div_self (show g p ≠ 0 from hgpos.ne'), mul_one]
    have := (Filter.Tendsto.add clo h2).add h3
    convert this using 2
    show fill s r lo hi B θ p = _
    rw [fill_face hd hBb θ hpF]; ring
  · -- interior: `0 < s p < 1`
    obtain ⟨cBr, ca, cm⟩ := hrad hs.ne
    have hθc : ContinuousWithinAt θ D p :=
      (hθ p ⟨hp, hspos⟩).mono_of_mem_nhdsWithin
        (inter_mem self_mem_nhdsWithin (cs.eventually (Ioi_mem_nhds hspos)))
    have hgpos : 0 < g p := sub_pos.2 (hd.lt p hp hspos)
    have hmax : max (a p) (g p) ≠ 0 := (lt_max_of_lt_right hgpos).ne'
    have cT : ContinuousWithinAt T D p := (cBr.mul cg).div (ca.max cg) hmax
    exact (clo.add ((continuousWithinAt_const.sub cs).mul cT)).add
      ((cg.sub ((continuousWithinAt_const.sub cs).mul cm)).mul hθc)

end

/-- **Monotonicity of the filling in the data**, strict where `s > 0` and `θ < θ'`. -/
theorem fill_mono (hd : FillData D F s r lo hi) {B B' θ θ' : E → ℝ} {p : E} (hp : p ∈ D)
    (hBB : B (r p) ≤ B' (r p)) (hθθ : θ p ≤ θ' p) :
    fill s r lo hi B θ p ≤ fill s r lo hi B' θ' p ∧
      (0 < s p → θ p < θ' p → fill s r lo hi B θ p < fill s r lo hi B' θ' p) := by
  have hg := sub_nonneg.2 (hd.le p hp)
  obtain ⟨hs0, hs1⟩ := hd.s01 p hp
  set g := hi p - lo p
  set M := max (hi (r p) - lo (r p)) g
  set m := min g (hi (r p) - lo (r p))
  have hM : 0 ≤ M := le_max_of_le_right hg
  have hmg : m ≤ g := min_le_left _ _
  have h1 : (B (r p) - lo (r p)) * g / M ≤ (B' (r p) - lo (r p)) * g / M :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hg) hM
  have hc : 0 ≤ g - (1 - s p) * m := by nlinarith
  have h2 := mul_le_mul_of_nonneg_left h1 (sub_nonneg.2 hs1)
  have h3 := mul_le_mul_of_nonneg_left hθθ hc
  unfold fill
  refine ⟨by linarith, fun hpos hlt => ?_⟩
  have hgpos : 0 < g := sub_pos.2 (hd.lt p hp hpos)
  have hc' : 0 < g - (1 - s p) * m := by nlinarith
  have h4 := mul_lt_mul_of_pos_left hlt hc'
  linarith

end SemialgMoments.Families.OMin
