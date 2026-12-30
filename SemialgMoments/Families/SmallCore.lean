module

public import SemialgMoments.Families.AbsorbStep

/-!
# The monomial core: induction over the coordinates

`goodW_smallU`: for a unit `g`, analytic and positive near the closed cube, with the smallness
`|x_i ∂_i g| ≤ g/2` in the monomial coordinates, and a locally analytic weight, `(x^d g, w)` is
good. Proof: absorb the dependence of the unit on the monomial coordinates one at a time
(`goodW_absorb`), then apply the vertical case `goodW_vert`.
-/

@[expose] public section
noncomputable section

open Complex Filter Topology Set MeasureTheory Function
open OAI.NumberTheory.Transcendence Geo Rect Problem26
open SemialgMoments.Ana

namespace SemialgMoments.ArithVar

variable {N : ℕ}

/-- Coordinatewise clamping into the closed cube. -/
def clampv (x : BoxSpace N) : BoxSpace N := fun i => clamp (x i)

theorem continuous_clamp : Continuous clamp :=
  continuous_const.max (continuous_const.min continuous_id)

theorem continuous_clampv : Continuous (clampv : BoxSpace N → BoxSpace N) :=
  continuous_pi fun i => continuous_clamp.comp (continuous_apply i)

theorem clampv_mem_tile (x : BoxSpace N) : clampv x ∈ tile :=
  mem_tile.2 fun i => ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

theorem clampv_of_mem_box {x : BoxSpace N} (hx : x ∈ box) : clampv x = x :=
  funext fun i => clamp_of_mem ((mem_box.1 hx) i)

theorem hasDerivAt_pd {g : BoxSpace N → ℝ} {x : BoxSpace N} (hg : DifferentiableAt ℝ g x)
    (j : Fin N) : HasDerivAt (fun t => g (update x j t)) (pd j g x) (x j) := by
  have h2 : HasFDerivAt g (fderiv ℝ g x) (update x j (x j)) := by
    rw [update_eq_self]; exact hg.hasFDerivAt
  exact h2.comp_hasDerivAt (x j) (hasDerivAt_update x j (x j))

/-- A unit with small logarithmic derivatives in the monomial coordinates. -/
structure SmallU (d : Fin N → ℕ) (g : BoxSpace N → ℝ) (O : Set (BoxSpace N)) : Prop where
  isOpen : IsOpen O
  sub : tile ⊆ O
  ana : AnalyticOnNhd ℝ g O
  pos : ∀ x ∈ O, 0 < g x
  small : ∀ x ∈ tile, ∀ i, 0 < d i →
    ∃ D, HasDerivAt (fun t => g (update x i t)) D (x i) ∧ |x i * D| ≤ g x / 2

theorem goodW_absorb' (d : Fin N → ℕ) (j : Fin N) {g : BoxSpace N → ℝ}
    {O : Set (BoxSpace N)} (H : AbsHyp j (d j : ℝ) g O) {w : BoxSpace N → ℂ} (hw : AnaL w) :
    ∃ w', AnaL w' ∧ (GoodW (fun z => (∏ i, z i ^ d i) * g (update z j 1)) w' →
      GoodW (fun x => (∏ i, x i ^ d i) * g x) w) := by
  cases N with
  | zero => exact j.elim0
  | succ n => exact goodW_absorb d j H hw

/-- The base case: the unit does not depend on the monomial coordinates. -/
theorem goodW_base (d : Fin N → ℕ) {g : BoxSpace N → ℝ} {O : Set (BoxSpace N)}
    (hS : SmallU d g O) (hdep : ∀ x y : BoxSpace N, (∀ i, d i = 0 → x i = y i) → g x = g y)
    {w : BoxSpace N → ℂ} (hw : AnaL w) : GoodW (fun x => (∏ i, x i ^ d i) * g x) w := by
  have hgc : ContinuousOn g tile := hS.ana.continuousOn.mono hS.sub
  have hUc : Continuous fun x => g (clampv x) :=
    hgc.comp_continuous continuous_clampv clampv_mem_tile
  obtain ⟨p, hp, hmin⟩ := compact_tile.exists_isMinOn ⟨_, box_tile half_box⟩ hgc
  obtain ⟨C0, hC0⟩ := compact_tile.exists_bound_of_continuousOn hgc
  have h := goodW_vert d hUc.measurable (fun x y hxy => hdep _ _ fun i hi => by
      simp only [clampv, hxy i hi]) (hS.pos p (hS.sub hp)) (C0 := C0)
    (fun x hx => by
      rw [clampv_of_mem_box hx]
      exact ⟨hmin (box_tile hx), le_trans (le_abs_self _) (hC0 x (box_tile hx))⟩) hw
  exact h.congr_box (fun x hx => by simp only [clampv_of_mem_box hx]) fun _ _ => rfl

theorem goodW_induct (d : Fin N → ℕ) (S : Finset (Fin N)) :
    ∀ (g : BoxSpace N → ℝ) (O : Set (BoxSpace N)), SmallU d g O →
      (∀ x y : BoxSpace N, (∀ i, (i ∈ S ∨ d i = 0) → x i = y i) → g x = g y) →
      ∀ w : BoxSpace N → ℂ, AnaL w → GoodW (fun x => (∏ i, x i ^ d i) * g x) w := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro g O hS hdep w hw
    exact goodW_base d hS (fun x y h => hdep x y fun i hi => h i (hi.resolve_left (by simp))) hw
  | @insert j S hj IH =>
    intro g O hS hdep w hw
    by_cases hdj : d j = 0
    · refine IH g O hS (fun x y h => hdep x y fun i hi => ?_) w hw
      rcases hi with hi | hi
      · rcases Finset.mem_insert.1 hi with rfl | hi
        · exact h _ (Or.inr hdj)
        · exact h i (Or.inl hi)
      · exact h i (Or.inr hi)
    · have H : AbsHyp j (d j : ℝ) g O := by
        refine ⟨hS.isOpen, hS.sub, hS.ana, hS.pos, ?_, fun x hx => ?_⟩
        · exact_mod_cast Nat.one_le_iff_ne_zero.2 hdj
        · obtain ⟨D, hD, hb⟩ := hS.small x hx j (Nat.pos_of_ne_zero hdj)
          have := hasDerivAt_pd (hS.ana x (hS.sub hx)).differentiableAt j
          rw [this.unique hD]; exact hb
      obtain ⟨w', hw', himp⟩ := goodW_absorb' d j H hw
      refine himp (IH (fun z => g (update z j 1)) (Odom j O) ⟨H.isOpen_Odom, H.sub_Odom,
        fun x hx => AnalyticAt.comp (f := fun y => update y j 1) (hS.ana _ hx.2)
          (analyticAt_update j 1 x), fun x hx => hS.pos _ hx.2, ?_⟩ ?_ w' hw')
      · intro x hx i hi
        have hx1 := update_mem_tile hx j (right_mem_Icc.2 zero_le_one)
        have hpos := hS.pos _ (hS.sub hx1)
        rcases eq_or_ne i j with rfl | hij
        · refine ⟨0, ?_, by simp; positivity⟩
          have : (fun t => g (update (update x i t) i 1)) = fun _ => g (update x i 1) := by
            funext t; rw [update_idem]
          rw [this]; exact hasDerivAt_const _ _
        · obtain ⟨D, hD, hb⟩ := hS.small _ hx1 i hi
          refine ⟨D, ?_, ?_⟩
          · have : (fun t => g (update (update x i t) j 1)) =
                fun t => g (update (update x j 1) i t) := by
              funext t; rw [update_comm hij]
            rw [this]
            have e : update x j 1 i = x i := update_of_ne hij _ _
            rw [e] at hD; exact hD
          · have e : update x j 1 i = x i := update_of_ne hij _ _
            rw [e] at hb; exact hb
      · intro x y h
        refine hdep _ _ fun i hi => ?_
        rcases eq_or_ne i j with rfl | hij
        · simp
        · rw [update_of_ne hij, update_of_ne hij]
          rcases hi with hi | hi
          · exact h i (Or.inl ((Finset.mem_insert.1 hi).resolve_left hij))
          · exact h i (Or.inr hi)

/-- **The small-unit core.** -/
theorem goodW_smallU (d : Fin N → ℕ) {g : BoxSpace N → ℝ} {O : Set (BoxSpace N)}
    (hS : SmallU d g O) {w : BoxSpace N → ℂ} (hw : AnaL w) :
    GoodW (fun x => (∏ i, x i ^ d i) * g x) w :=
  goodW_induct d Finset.univ g O hS
    (fun x y h => congrArg g (funext fun i => h i (Or.inl (Finset.mem_univ i)))) w hw

end SemialgMoments.ArithVar
