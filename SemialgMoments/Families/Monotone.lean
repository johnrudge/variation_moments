module

public import SemialgMoments.Families.OMin
public import Mathlib.Analysis.Calculus.Monotone
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# The monotonicity theorem (local form) and differentiable semialgebraic curves

For `f : ℝ → ℝ` semialgebraic (with arbitrary real parameters):

* `exists_Ioo_subset_of_infinite`: an infinite semialgebraic subset of `ℝ` contains an open
  interval.
* `exists_const_or_injOn`: on every open interval, `f` is constant or injective on a subinterval.
* `exists_strictMonoOn_of_injOn`: an injective semialgebraic function on an interval is strictly
  monotone on a subinterval (types of points, plus a countability argument which excludes strict
  local extrema everywhere).
* **`exists_monotoneOn_or_antitoneOn`**: `f` is monotone or antitone on a subinterval of every
  open interval.
* **`exists_differentiableAt`**: a semialgebraic curve `ℝ → (ι → ℝ)` (`ι` finite) is
  differentiable at some point of every open interval (Lebesgue's theorem for monotone functions
  applied to each coordinate).
-/

@[expose] public section
noncomputable section

open Set Topology Filter MeasureTheory

namespace SemialgMoments.Families.OMin

open OAI.NumberTheory.Transcendence.Geo

local notation "U" => (Set.univ : Set ℝ)

/-- An infinite semialgebraic subset of `ℝ` contains an open interval. -/
theorem exists_Ioo_subset_of_infinite {s : Set ℝ} (hs : SA U fun x : ℝ => x ∈ s)
    (hinf : s.Infinite) : ∃ c d, c < d ∧ Ioo c d ⊆ s := by
  have hi : (interior s).Nonempty := by
    by_contra h
    exact hinf (finite_of_interior_empty hs (not_nonempty_iff_eq_empty.1 h))
  obtain ⟨x, hx⟩ := hi
  obtain ⟨c, d, hxcd, hcd⟩ := mem_nhds_iff_exists_Ioo_subset.1 (mem_interior_iff_mem_nhds.1 hx)
  exact ⟨c, d, hxcd.1.trans hxcd.2, hcd⟩

theorem Ioo_infinite' {a b : ℝ} (h : a < b) : (Ioo a b).Infinite := Ioo_infinite h

/-- A nonempty open interval is not countable. -/
theorem not_countable_Ioo {a b : ℝ} (h : a < b) : ¬ (Ioo a b).Countable := fun hc => by
  have := hc.measure_zero volume
  rw [Real.volume_Ioo] at this
  simp only [ENNReal.ofReal_eq_zero, tsub_le_iff_right, zero_add] at this
  linarith

/-! ## Constant or injective -/

theorem exists_const_or_injOn {f : ℝ → ℝ} (hf : SA U f) {a b : ℝ} (hab : a < b) :
    ∃ c d, c < d ∧ Ioo c d ⊆ Ioo a b ∧
      ((∃ y, ∀ x ∈ Ioo c d, f x = y) ∨ InjOn f (Ioo c d)) := by
  by_cases hfib : ∃ y, {x | x ∈ Ioo a b ∧ f x = y}.Infinite
  · obtain ⟨y, hy⟩ := hfib
    have hsa : SA U fun x : ℝ => x ∈ {x | x ∈ Ioo a b ∧ f x = y} := by
      simp only [mem_ofPred_eq, mem_Ioo]; sadef
    obtain ⟨c, d, hcd, hsub⟩ := exists_Ioo_subset_of_infinite hsa hy
    exact ⟨c, d, hcd, fun x hx => (hsub hx).1, Or.inl ⟨y, fun x hx => (hsub hx).2⟩⟩
  push Not at hfib
  -- the image is infinite
  have himg : (f '' Ioo a b).Infinite := by
    intro hfin
    apply Ioo_infinite hab
    refine (hfin.biUnion fun y _ => hfib y).subset fun x hx => ?_
    exact mem_biUnion (mem_image_of_mem f hx) ⟨hx, rfl⟩
  have hsaI : SA U fun y : ℝ => y ∈ f '' Ioo a b := by
    simp only [mem_image, mem_Ioo]; sadef
  obtain ⟨c, d, hcd, hsub⟩ := exists_Ioo_subset_of_infinite hsaI himg
  -- the least points of the fibres over `(c, d)`
  set T : Set ℝ := {x | (a < x ∧ x < b) ∧ (c < f x ∧ f x < d) ∧
    ∀ x', (a < x' ∧ x' < b) → f x' = f x → x ≤ x'} with hT
  have hTsa : SA U fun x : ℝ => x ∈ T := by rw [hT]; simp only [mem_ofPred_eq]; sadef
  have hTinj : InjOn f T := fun x hx x' hx' he =>
    le_antisymm (hx.2.2 x' hx'.1 he.symm) (hx'.2.2 x hx.1 he)
  have hTinf : T.Infinite := by
    intro hfin
    apply Ioo_infinite hcd
    refine (hfin.image f).subset fun y hy => ?_
    obtain ⟨x0, hx0, hfx0⟩ := hsub hy
    have hfin' : {x | x ∈ Ioo a b ∧ f x = y}.Finite := Set.finite_coe_iff.1 (hfib y)
    obtain ⟨m, hm, hmin⟩ := Set.exists_min_image _ id hfin' ⟨x0, hx0, hfx0⟩
    refine ⟨m, ⟨hm.1, ?_, fun x' hx' he => ?_⟩, hm.2⟩
    · rw [hm.2]; exact hy
    · exact hmin x' ⟨hx', he.trans hm.2⟩
  obtain ⟨c', d', hcd', hsub'⟩ := exists_Ioo_subset_of_infinite hTsa hTinf
  exact ⟨c', d', hcd', fun x hx => (hsub' hx).1, Or.inr (hTinj.mono hsub')⟩

/-! ## Injective implies strictly monotone on a subinterval -/

/-- No function has a strict local minimum at every point of a nonempty open interval. -/
theorem not_forall_strictLocalMin {f : ℝ → ℝ} {c d : ℝ} (hcd : c < d)
    (h : ∀ x ∈ Ioo c d, ∃ ε > 0, ∀ y, |y - x| < ε → y ≠ x → f x < f y) : False := by
  apply not_countable_Ioo hcd
  have hq : ∀ x ∈ Ioo c d, ∃ pq : ℚ × ℚ, (pq.1 : ℝ) < x ∧ x < pq.2 ∧
      ∀ y, (pq.1 : ℝ) < y → y < pq.2 → y ≠ x → f x < f y := fun x hx => by
    obtain ⟨ε, hε, hx'⟩ := h x hx
    obtain ⟨p, hp1, hp2⟩ := exists_rat_btwn (show x - ε < x by linarith)
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show x < x + ε by linarith)
    refine ⟨(p, q), hp2, hq1, fun y hy1 hy2 hne => hx' y ?_ hne⟩
    rw [abs_lt]; constructor <;> linarith
  choose! g hg using hq
  have hinj : InjOn g (Ioo c d) := by
    intro x hx x' hx' he
    by_contra hne
    have h1 := (hg x hx).2.2 x' (by rw [he]; exact (hg x' hx').1)
      (by rw [he]; exact (hg x' hx').2.1) (Ne.symm hne)
    have h2 := (hg x' hx').2.2 x (by rw [← he]; exact (hg x hx).1)
      (by rw [← he]; exact (hg x hx).2.1) hne
    linarith
  exact MapsTo.countable_of_injOn (mapsTo_univ g _) hinj Set.countable_univ

/-- A function whose values are smaller on the left and larger on the right of every point of an
open interval is strictly increasing there. -/
theorem strictMonoOn_of_types {f : ℝ → ℝ} {c d : ℝ}
    (hL : ∀ x ∈ Ioo c d, ∃ ε > 0, ∀ y ∈ Ioo (x - ε) x, f y < f x)
    (hR : ∀ x ∈ Ioo c d, ∃ ε > 0, ∀ y ∈ Ioo x (x + ε), f x < f y) :
    StrictMonoOn f (Ioo c d) := by
  intro x hx y hy hxy
  by_contra hcon
  push Not at hcon
  set B : Set ℝ := {u | u ∈ Ioo x d ∧ f u ≤ f x} with hB
  have hyB : y ∈ B := ⟨⟨hxy, hy.2⟩, hcon⟩
  have hbdd : BddBelow B := ⟨x, fun u hu => hu.1.1.le⟩
  set m := sInf B with hm
  obtain ⟨ε, hε, hRx⟩ := hR x hx
  have hmx : x + ε ≤ m ∨ d ≤ x + ε := by
    by_cases hd : d ≤ x + ε
    · exact Or.inr hd
    · push Not at hd
      refine Or.inl (le_csInf ⟨y, hyB⟩ fun u hu => ?_)
      by_contra hlt; push Not at hlt
      have := hRx u ⟨hu.1.1, hlt⟩
      linarith [hu.2]
  have hm_le : m ≤ y := csInf_le hbdd hyB
  have hxm : x < m := by
    rcases hmx with h | h
    · linarith
    · -- `B ⊆ (x, d) ⊆ (x, x + ε)`, which contains no point of `B`
      exfalso
      have := hRx y ⟨hxy, by linarith [hy.2]⟩
      linarith
  have hmI : m ∈ Ioo c d := ⟨by linarith [hx.1], by linarith [hy.2]⟩
  -- points of `(x, m)` are not in `B`
  have hbelow : ∀ u ∈ Ioo x m, f x < f u := fun u hu => by
    by_contra hle; push Not at hle
    have := csInf_le hbdd (show u ∈ B from ⟨⟨hu.1, by linarith [hu.2, hmI.2]⟩, hle⟩)
    linarith [hu.2]
  obtain ⟨δ, hδ, hLm⟩ := hL m hmI
  obtain ⟨δ', hδ', hRm⟩ := hR m hmI
  have hfm : f x < f m := by
    set u := max x (m - δ) + (m - max x (m - δ)) / 2
    have hu1 : max x (m - δ) < u := by
      have : max x (m - δ) < m := max_lt hxm (by linarith)
      simp only [u]; linarith
    have hu2 : u < m := by
      have : max x (m - δ) < m := max_lt hxm (by linarith)
      simp only [u]; linarith
    have h1 := hbelow u ⟨lt_of_le_of_lt (le_max_left _ _) hu1, hu2⟩
    have h2 := hLm u ⟨lt_of_le_of_lt (le_max_right _ _) hu1, hu2⟩
    linarith
  -- no point of `B` in `[m, m + δ')`
  have hgap : m + min δ' (d - m) / 2 ≤ m := by
    refine le_csInf ⟨y, hyB⟩ fun u hu => ?_
    by_contra hlt; push Not at hlt
    have hmu : m ≤ u := csInf_le hbdd hu
    rcases hmu.lt_or_eq with hmu | hmu
    · have := hRm u ⟨hmu, by
        have : min δ' (d - m) / 2 < δ' := by
          have := min_le_left δ' (d - m)
          have : 0 < min δ' (d - m) := lt_min hδ' (by linarith [hmI.2])
          linarith
        linarith⟩
      linarith [hu.2]
    · subst hmu; linarith [hu.2]
  have : 0 < min δ' (d - m) := lt_min hδ' (by linarith [hmI.2])
  linarith

/-- Near a point, a set with finite frontier is on each side either everything or nothing. -/
theorem sides_of_frontier_finite {s : Set ℝ} (hs : (frontier s).Finite) (x : ℝ) :
    ∃ ε > 0, (Ioo x (x + ε) ⊆ s ∨ Ioo x (x + ε) ⊆ sᶜ) ∧
      (Ioo (x - ε) x ⊆ s ∨ Ioo (x - ε) x ⊆ sᶜ) := by
  have hF : (frontier s \ {x}).Finite := hs.sdiff
  have hmem : (frontier s \ {x})ᶜ ∈ 𝓝 x :=
    hF.isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hmem
  refine ⟨ε, hε, ?_, ?_⟩
  all_goals
    refine IsPreconnected.subset_or_subset isOpen_interior
      (show IsOpen (interior sᶜ) from isOpen_interior) ?_ ?_ isPreconnected_Ioo |>.imp
      (fun h => h.trans interior_subset) (fun h => h.trans interior_subset)
    · exact (disjoint_compl_right (a := s)).mono interior_subset interior_subset
    · intro z hz
      have hzb : z ∈ Metric.ball x ε := by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        constructor <;> linarith [hz.1, hz.2]
      have hzx : z ≠ x := by intro h; rw [h] at hz; linarith [hz.1, hz.2]
      have hnf : z ∉ frontier s := fun h => hball hzb ⟨h, hzx⟩
      rw [frontier, Set.mem_sdiff, not_and_or, not_not] at hnf
      rcases hnf with h | h
      · right; rw [interior_compl]; exact h
      · left; exact h

/-- **An injective semialgebraic function is strictly monotone on a subinterval.** -/
theorem exists_strictMonoOn_of_injOn {f : ℝ → ℝ} (hf : SA U f) {a b : ℝ} (hab : a < b)
    (hinj : InjOn f (Ioo a b)) :
    ∃ c d, c < d ∧ Ioo c d ⊆ Ioo a b ∧ (StrictMonoOn f (Ioo c d) ∨ StrictAntiOn f (Ioo c d)) := by
  -- the four one-sided types
  let RP : ℝ → Prop := fun x => ∃ ε > 0, ∀ y, x < y → y < x + ε → f x < f y
  let RM : ℝ → Prop := fun x => ∃ ε > 0, ∀ y, x < y → y < x + ε → f y < f x
  let LP : ℝ → Prop := fun x => ∃ ε > 0, ∀ y, x - ε < y → y < x → f x < f y
  let LM : ℝ → Prop := fun x => ∃ ε > 0, ∀ y, x - ε < y → y < x → f y < f x
  have htype : ∀ x ∈ Ioo a b, (LP x ∨ LM x) ∧ (RP x ∨ RM x) := fun x hx => by
    have hsa : SA U fun y : ℝ => y ∈ {y | f x < f y} := by simp only [mem_ofPred_eq]; sadef
    obtain ⟨ε, hε, hR, hL⟩ := sides_of_frontier_finite (frontier_finite hsa) x
    set δ := min ε (min (b - x) (x - a)) with hδ
    have hδ0 : 0 < δ := lt_min hε (lt_min (by linarith [hx.2]) (by linarith [hx.1]))
    have hδε : δ ≤ ε := min_le_left _ _
    have hδb : δ ≤ b - x := (min_le_right _ _).trans (min_le_left _ _)
    have hδa : δ ≤ x - a := (min_le_right _ _).trans (min_le_right _ _)
    have hne : ∀ y ∈ Ioo a b, y ≠ x → f y ≠ f x := fun y hy hyx he => hyx (hinj hy hx he)
    constructor
    · rcases hL with h | h
      · exact Or.inl ⟨δ, hδ0, fun y h1 h2 => h ⟨by linarith, h2⟩⟩
      · refine Or.inr ⟨δ, hδ0, fun y h1 h2 => ?_⟩
        have hy : y ∈ Ioo a b := ⟨by linarith, by linarith [hx.2]⟩
        have := h ⟨by linarith, h2⟩
        simp only [mem_compl_iff, mem_ofPred_eq, not_lt] at this
        exact lt_of_le_of_ne this (hne y hy h2.ne)
    · rcases hR with h | h
      · exact Or.inl ⟨δ, hδ0, fun y h1 h2 => h ⟨h1, by linarith⟩⟩
      · refine Or.inr ⟨δ, hδ0, fun y h1 h2 => ?_⟩
        have hy : y ∈ Ioo a b := ⟨by linarith [hx.1], by linarith⟩
        have := h ⟨h1, by linarith⟩
        simp only [mem_compl_iff, mem_ofPred_eq, not_lt] at this
        exact lt_of_le_of_ne this (hne y hy h1.ne')
  -- one of the four type sets contains an interval
  let A : (ℝ → Prop) → (ℝ → Prop) → Set ℝ := fun L R => {x | (a < x ∧ x < b) ∧ L x ∧ R x}
  have hcover : Ioo a b ⊆ (A LP RP ∪ A LM RM) ∪ (A LM RP ∪ A LP RM) := fun x hx => by
    obtain ⟨h1, h2⟩ := htype x hx
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · exact Or.inl (Or.inl ⟨hx, h1, h2⟩)
    · exact Or.inr (Or.inr ⟨hx, h1, h2⟩)
    · exact Or.inr (Or.inl ⟨hx, h1, h2⟩)
    · exact Or.inl (Or.inr ⟨hx, h1, h2⟩)
  have hinf := (Ioo_infinite hab).mono hcover
  have hsaA : ∀ {L R : ℝ → Prop}, SA U L → SA U R → SA U fun x : ℝ => x ∈ A L R :=
    fun hL hR => by simp only [A, mem_ofPred_eq]; sadef
  have hRP : SA U RP := by simp only [RP]; sadef
  have hRM : SA U RM := by simp only [RM]; sadef
  have hLP : SA U LP := by simp only [LP]; sadef
  have hLM : SA U LM := by simp only [LM]; sadef
  have hsub : ∀ {L R : ℝ → Prop}, A L R ⊆ Ioo a b := fun hx => hx.1
  rw [infinite_union, infinite_union, infinite_union] at hinf
  rcases hinf with (h | h) | (h | h)
  · -- strict local minima everywhere: impossible
    exfalso
    obtain ⟨c, d, hcd, hJ⟩ := exists_Ioo_subset_of_infinite (hsaA hLP hRP) h
    refine not_forall_strictLocalMin (f := f) hcd fun x hx => ?_
    obtain ⟨_, ⟨ε1, h1, hl⟩, ⟨ε2, h2, hr⟩⟩ := hJ hx
    refine ⟨min ε1 ε2, lt_min h1 h2, fun y hy hyx => ?_⟩
    rw [abs_lt] at hy
    rcases lt_or_gt_of_ne hyx with hlt | hgt
    · exact hl y (by linarith [min_le_left ε1 ε2]) hlt
    · exact hr y hgt (by linarith [min_le_right ε1 ε2])
  · -- strict local maxima everywhere: impossible
    exfalso
    obtain ⟨c, d, hcd, hJ⟩ := exists_Ioo_subset_of_infinite (hsaA hLM hRM) h
    refine not_forall_strictLocalMin (f := fun x => -f x) hcd fun x hx => ?_
    obtain ⟨_, ⟨ε1, h1, hl⟩, ⟨ε2, h2, hr⟩⟩ := hJ hx
    refine ⟨min ε1 ε2, lt_min h1 h2, fun y hy hyx => ?_⟩
    rw [abs_lt] at hy
    rcases lt_or_gt_of_ne hyx with hlt | hgt
    · exact neg_lt_neg (hl y (by linarith [min_le_left ε1 ε2]) hlt)
    · exact neg_lt_neg (hr y hgt (by linarith [min_le_right ε1 ε2]))
  · obtain ⟨c, d, hcd, hJ⟩ := exists_Ioo_subset_of_infinite (hsaA hLM hRP) h
    refine ⟨c, d, hcd, hJ.trans hsub, Or.inl (strictMonoOn_of_types (fun x hx => ?_)
      (fun x hx => ?_))⟩
    · obtain ⟨_, ⟨ε, hε, hl⟩, _⟩ := hJ hx
      exact ⟨ε, hε, fun y hy => hl y hy.1 hy.2⟩
    · obtain ⟨_, _, ⟨ε, hε, hr⟩⟩ := hJ hx
      exact ⟨ε, hε, fun y hy => hr y hy.1 hy.2⟩
  · obtain ⟨c, d, hcd, hJ⟩ := exists_Ioo_subset_of_infinite (hsaA hLP hRM) h
    have hm : StrictMonoOn (fun x => -f x) (Ioo c d) := strictMonoOn_of_types
      (fun x hx => by
        obtain ⟨_, ⟨ε, hε, hl⟩, _⟩ := hJ hx
        exact ⟨ε, hε, fun y hy => neg_lt_neg (hl y hy.1 hy.2)⟩)
      (fun x hx => by
        obtain ⟨_, _, ⟨ε, hε, hr⟩⟩ := hJ hx
        exact ⟨ε, hε, fun y hy => neg_lt_neg (hr y hy.1 hy.2)⟩)
    exact ⟨c, d, hcd, hJ.trans hsub, Or.inr fun x hx y hy hxy => by
      have := hm hx hy hxy; simp only at this; linarith⟩

/-- **Monotonicity theorem (local form)**: a semialgebraic function is monotone or antitone on a
subinterval of every nonempty open interval. -/
theorem exists_monotoneOn_or_antitoneOn {f : ℝ → ℝ} (hf : SA U f) {a b : ℝ} (hab : a < b) :
    ∃ c d, c < d ∧ Ioo c d ⊆ Ioo a b ∧ (MonotoneOn f (Ioo c d) ∨ AntitoneOn f (Ioo c d)) := by
  obtain ⟨c, d, hcd, hsub, h | h⟩ := exists_const_or_injOn hf hab
  · obtain ⟨y, hy⟩ := h
    exact ⟨c, d, hcd, hsub, Or.inl fun x hx x' hx' _ => by rw [hy x hx, hy x' hx']⟩
  · obtain ⟨c', d', hcd', hsub', h' | h'⟩ :=
      exists_strictMonoOn_of_injOn hf hcd h
    · exact ⟨c', d', hcd', hsub'.trans hsub, Or.inl h'.monotoneOn⟩
    · exact ⟨c', d', hcd', hsub'.trans hsub, Or.inr h'.antitoneOn⟩

/-- A semialgebraic function is differentiable at almost every point of a subinterval of every
nonempty open interval. -/
theorem exists_Ioo_ae_differentiableAt {f : ℝ → ℝ} (hf : SA U f) {a b : ℝ} (hab : a < b) :
    ∃ c d, c < d ∧ Ioo c d ⊆ Ioo a b ∧
      ∀ᵐ x ∂volume.restrict (Ioo c d), DifferentiableAt ℝ f x := by
  obtain ⟨c, d, hcd, hsub, h⟩ := exists_monotoneOn_or_antitoneOn hf hab
  refine ⟨c, d, hcd, hsub, ?_⟩
  have key : ∀ g : ℝ → ℝ, MonotoneOn g (Ioo c d) →
      ∀ᵐ x ∂volume.restrict (Ioo c d), DifferentiableAt ℝ g x := fun g hg => by
    filter_upwards [hg.ae_differentiableWithinAt measurableSet_Ioo,
      ae_restrict_mem measurableSet_Ioo] with x hx hxI
    exact hx.differentiableAt (isOpen_Ioo.mem_nhds hxI)
  rcases h with h | h
  · exact key f h
  · filter_upwards [key (fun x => -f x) h.neg] with x hx
    simpa using hx.neg

/-- **A semialgebraic curve in `ι → ℝ` (`ι` finite) is differentiable at some point of every
nonempty open interval.** -/
theorem exists_differentiableAt {ι : Type} [Fintype ι] {γ : ℝ → ι → ℝ}
    (hγ : ∀ i, SA U fun t => γ t i) {a b : ℝ} (hab : a < b) :
    ∃ t ∈ Ioo a b, DifferentiableAt ℝ γ t := by
  classical
  -- shrink the interval coordinate by coordinate
  have key : ∀ s : Finset ι, ∃ c d, c < d ∧ Ioo c d ⊆ Ioo a b ∧
      ∀ i ∈ s, ∀ᵐ x ∂volume.restrict (Ioo c d), DifferentiableAt ℝ (fun t => γ t i) x := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨a, b, hab, subset_rfl, by simp⟩
    | insert j s hj ih =>
      obtain ⟨c, d, hcd, hsub, h⟩ := ih
      obtain ⟨c', d', hcd', hsub', h'⟩ := exists_Ioo_ae_differentiableAt (hγ j) hcd
      refine ⟨c', d', hcd', hsub'.trans hsub, fun i hi => ?_⟩
      rcases Finset.mem_insert.1 hi with rfl | hi
      · exact h'
      · exact ae_restrict_of_ae_restrict_of_subset hsub' (h i hi)
  obtain ⟨c, d, hcd, hsub, h⟩ := key Finset.univ
  have hall : ∀ᵐ x ∂volume.restrict (Ioo c d), x ∈ Ioo c d ∧
      ∀ i, DifferentiableAt ℝ (fun t => γ t i) x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo,
      (ae_all_iff.2 fun i => h i (Finset.mem_univ i))] with x hx hd
    exact ⟨hx, hd⟩
  have hne : (volume.restrict (Ioo c d)) ≠ 0 := by
    rw [Ne, Measure.restrict_eq_zero, Real.volume_Ioo]
    simpa using hcd
  have : (ae (volume.restrict (Ioo c d))).NeBot := ae_neBot.2 hne
  obtain ⟨t, ht, hd⟩ := hall.exists
  exact ⟨t, hsub ht, differentiableAt_pi.2 hd⟩

end SemialgMoments.Families.OMin
