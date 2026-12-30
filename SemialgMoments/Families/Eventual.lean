module

public import SemialgMoments.Families.CurveSelection
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Topology.Instances.EReal.Lemmas
public import Mathlib.Order.Monotone.Union

/-!
# Behaviour of semialgebraic functions at infinity

* `final_ray`: a semialgebraic subset of `ℝ` contains or misses a whole ray `(R, ∞)`.
* `monotoneOn_of_locally`: a function which is monotone near every point of `(R, ∞)` is monotone on
  `(R, ∞)`.
* **`eventually_monotone`**: a semialgebraic function is monotone or antitone on some ray
  `(R, ∞)` (the monotonicity theorem at infinity).
* `exists_tendsto_atTop`: a semialgebraic function has a limit at `+∞` in `EReal`.
* `eventually_differentiable`: a semialgebraic function is differentiable on some ray `(R, ∞)`.
* **`tendsto_mul_deriv_zero`**: if a semialgebraic `φ` converges at `+∞`, then
  `ρ φ'(ρ) → 0`. If not, `φ' ≥ c/ρ` (or `≤ -c/ρ`) on a ray, and `φ` would diverge like `c log ρ`.
  This is the asymptotic estimate in Durfee's comparison of the Milnor and Malgrange conditions
  at infinity.
-/

@[expose] public section
noncomputable section

open Set Topology Filter

namespace SemialgMoments.Families.OMin

open OAI.NumberTheory.Transcendence.Geo

local notation "U" => (Set.univ : Set ℝ)

/-- A semialgebraic subset of `ℝ` contains or misses a final ray. -/
theorem final_ray {S : Set ℝ} (hS : SA U fun x : ℝ => x ∈ S) :
    ∃ R, Ioi R ⊆ S ∨ Ioi R ⊆ Sᶜ := by
  have hF := frontier_finite hS
  obtain ⟨R, hR⟩ : ∃ R, ∀ z ∈ frontier S, z ≤ R := hF.bddAbove
  refine ⟨R, ?_⟩
  have hno : ∀ z ∈ Ioi R, z ∉ frontier S := fun z hz hzF => absurd (hR z hzF) (not_le.2 hz)
  by_cases h : ∃ x ∈ Ioi R, x ∈ S
  · obtain ⟨x, hx, hxS⟩ := h
    exact Or.inl (subset_of_preconnected isPreconnected_Ioi hno hx hxS)
  · push Not at h
    exact Or.inr fun x hx => h x hx

/-- Local monotonicity on a ray gives monotonicity. -/
theorem monotoneOn_of_locally {f : ℝ → ℝ} {R : ℝ}
    (h : ∀ x ∈ Ioi R, ∃ δ > 0, MonotoneOn f (Ioo (x - δ) (x + δ))) : MonotoneOn f (Ioi R) := by
  intro x hx y hy hxy
  set S : Set ℝ := {z | z ∈ Icc x y ∧ MonotoneOn f (Icc x z)}
  have hxS : x ∈ S := ⟨⟨le_rfl, hxy⟩, fun a ha b hb _ => by
    rw [le_antisymm ha.2 ha.1, le_antisymm hb.2 hb.1]⟩
  have hbdd : BddAbove S := ⟨y, fun z hz => hz.1.2⟩
  set m := sSup S
  have hxm : x ≤ m := le_csSup hbdd hxS
  have hmy : m ≤ y := csSup_le ⟨x, hxS⟩ fun z hz => hz.1.2
  have hmR : m ∈ Ioi R := lt_of_lt_of_le hx hxm
  obtain ⟨δ, hδ, hmono⟩ := h m hmR
  -- a point of `S` close to `m`
  obtain ⟨z, hzS, hz⟩ : ∃ z ∈ S, m - δ < z := by
    by_contra hc; push Not at hc
    have := csSup_le ⟨x, hxS⟩ hc
    linarith
  -- extend to `w = min (m + δ/2) y`
  set w := min (m + δ / 2) y
  have hzm : z ≤ m := le_csSup hbdd hzS
  have hzw : z ≤ w := le_min (by linarith) hzS.1.2
  have hwS : w ∈ S := by
    refine ⟨⟨hzS.1.1.trans hzw, min_le_right _ _⟩, ?_⟩
    have h2 : MonotoneOn f (Icc z w) := hmono.mono fun u hu =>
      ⟨by linarith [hu.1], by linarith [hu.2, min_le_left (m + δ / 2) y]⟩
    have := MonotoneOn.union_right (hzS.2 : MonotoneOn f (Icc x z)) h2 (isGreatest_Icc hzS.1.1)
      (isLeast_Icc hzw)
    rwa [Icc_union_Icc_eq_Icc hzS.1.1 hzw] at this
  have hwm : w ≤ m := le_csSup hbdd hwS
  have hmy' : m = y := by
    by_contra hne
    have hlt : m < y := lt_of_le_of_ne hmy hne
    have : m < w := lt_min (by linarith) hlt
    linarith
  have hwy : w = y := by
    show min (m + δ / 2) y = y
    rw [min_eq_right]; linarith
  have hyS : y ∈ S := hwy ▸ hwS
  exact hyS.2 ⟨le_rfl, hxy⟩ ⟨hxy, le_rfl⟩ hxy

theorem antitoneOn_of_locally {f : ℝ → ℝ} {R : ℝ}
    (h : ∀ x ∈ Ioi R, ∃ δ > 0, AntitoneOn f (Ioo (x - δ) (x + δ))) : AntitoneOn f (Ioi R) := by
  have := monotoneOn_of_locally (f := fun x => -f x) (R := R) fun x hx => by
    obtain ⟨δ, hδ, h'⟩ := h x hx
    exact ⟨δ, hδ, fun a ha b hb hab => neg_le_neg (h' ha hb hab)⟩
  exact fun a ha b hb hab => by simpa using this ha hb hab

/-- **Monotonicity at infinity.** -/
theorem eventually_monotone {f : ℝ → ℝ} (hf : SA U f) :
    ∃ R, MonotoneOn f (Ioi R) ∨ AntitoneOn f (Ioi R) := by
  let Mo : ℝ → ℝ → Prop := fun x δ => ∀ a b, x - δ < a → a < x + δ → x - δ < b → b < x + δ →
    a ≤ b → f a ≤ f b
  let An : ℝ → ℝ → Prop := fun x δ => ∀ a b, x - δ < a → a < x + δ → x - δ < b → b < x + δ →
    a ≤ b → f b ≤ f a
  have hMo : ∀ x δ, Mo x δ ↔ MonotoneOn f (Ioo (x - δ) (x + δ)) := fun x δ =>
    ⟨fun h a ha b hb hab => h a b ha.1 ha.2 hb.1 hb.2 hab,
      fun h a b h1 h2 h3 h4 hab => h ⟨h1, h2⟩ ⟨h3, h4⟩ hab⟩
  have hAn : ∀ x δ, An x δ ↔ AntitoneOn f (Ioo (x - δ) (x + δ)) := fun x δ =>
    ⟨fun h a ha b hb hab => h a b ha.1 ha.2 hb.1 hb.2 hab,
      fun h a b h1 h2 h3 h4 hab => h ⟨h1, h2⟩ ⟨h3, h4⟩ hab⟩
  -- bad points are finitely many
  set Bd : Set ℝ := {x | ¬ ∃ δ > 0, Mo x δ ∨ An x δ}
  have hBd : SA U fun x : ℝ => x ∈ Bd := by
    show SA U fun x : ℝ => ¬ ∃ δ > 0, Mo x δ ∨ An x δ
    simp only [Mo, An]; sadef
  have hBdf : Bd.Finite := by
    refine finite_of_interior_empty hBd ?_
    by_contra hne
    obtain ⟨x, hx⟩ := nonempty_iff_ne_empty.2 hne
    obtain ⟨c, d, hxcd, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.1 (mem_interior_iff_mem_nhds.1 hx)
    obtain ⟨c', d', hcd', hsub', hm⟩ := exists_monotoneOn_or_antitoneOn hf (hxcd.1.trans hxcd.2)
    have huBd : (c' + d') / 2 ∈ Bd := hsub (hsub' ⟨by linarith, by linarith⟩)
    apply huBd
    refine ⟨(d' - c') / 2, by linarith, ?_⟩
    have hI : Ioo ((c' + d') / 2 - (d' - c') / 2) ((c' + d') / 2 + (d' - c') / 2) = Ioo c' d' := by
      congr 1 <;> ring
    rcases hm with hm | hm
    · exact Or.inl ((hMo _ _).2 (hI ▸ hm))
    · exact Or.inr ((hAn _ _).2 (hI ▸ hm))
  obtain ⟨R₀, hR₀⟩ : ∃ R₀, ∀ z ∈ Bd, z ≤ R₀ := hBdf.bddAbove
  -- not locally monotone points
  set Dc : Set ℝ := {x | ¬ ∃ δ > 0, Mo x δ}
  have hDc : SA U fun x : ℝ => x ∈ Dc := by
    show SA U fun x : ℝ => ¬ ∃ δ > 0, Mo x δ
    simp only [Mo]; sadef
  obtain ⟨R₁, hR₁ | hR₁⟩ := final_ray hDc
  · refine ⟨max R₀ R₁, Or.inr (antitoneOn_of_locally fun x hx => ?_)⟩
    have hx0 : x ∉ Bd := fun h => absurd (hR₀ x h) (not_le.2 (lt_of_le_of_lt (le_max_left _ _) hx))
    have hx1 : x ∈ Dc := hR₁ (lt_of_le_of_lt (le_max_right _ _) hx)
    simp only [Bd, mem_ofPred_eq, not_not] at hx0
    obtain ⟨δ, hδ, h | h⟩ := hx0
    · exact absurd ⟨δ, hδ, h⟩ hx1
    · exact ⟨δ, hδ, (hAn _ _).1 h⟩
  · refine ⟨R₁, Or.inl (monotoneOn_of_locally fun x hx => ?_)⟩
    have := hR₁ hx
    simp only [Dc, mem_compl_iff, mem_ofPred_eq, not_not] at this
    obtain ⟨δ, hδ, h⟩ := this
    exact ⟨δ, hδ, (hMo _ _).1 h⟩

/-- **A semialgebraic function has a limit at `+∞` in `EReal`.** -/
theorem exists_tendsto_atTop {f : ℝ → ℝ} (hf : SA U f) :
    ∃ L : EReal, Tendsto (fun x => (f x : EReal)) atTop (𝓝 L) := by
  obtain ⟨R, hm | hm⟩ := eventually_monotone hf
  · let g : ℝ → EReal := fun x => (f (max x (R + 1)) : EReal)
    have hg : Monotone g := fun a b hab => EReal.coe_le_coe_iff.2 (hm
      (show R < max a (R + 1) from lt_of_lt_of_le (by linarith) (le_max_right _ _))
      (show R < max b (R + 1) from lt_of_lt_of_le (by linarith) (le_max_right _ _))
      (max_le_max hab le_rfl))
    refine ⟨_, (tendsto_atTop_iSup hg).congr' ?_⟩
    filter_upwards [eventually_ge_atTop (R + 1)] with x hx
    simp [g, max_eq_left hx]
  · let g : ℝ → EReal := fun x => (f (max x (R + 1)) : EReal)
    have hg : Antitone g := fun a b hab => EReal.coe_le_coe_iff.2 (hm
      (show R < max a (R + 1) from lt_of_lt_of_le (by linarith) (le_max_right _ _))
      (show R < max b (R + 1) from lt_of_lt_of_le (by linarith) (le_max_right _ _))
      (max_le_max hab le_rfl))
    refine ⟨_, (tendsto_atTop_iInf hg).congr' ?_⟩
    filter_upwards [eventually_ge_atTop (R + 1)] with x hx
    simp [g, max_eq_left hx]

/-- A semialgebraic function is differentiable on a ray. -/
theorem eventually_differentiable {f : ℝ → ℝ} (hf : SA U f) :
    ∃ R, ∀ x ∈ Ioi R, DifferentiableAt ℝ f x := by
  have hiff : ∀ x, DifferentiableAt ℝ f x ↔ ∃ L, HD f x L := fun x =>
    ⟨fun h => ⟨_, hasDerivAt_iff_HD.1 h.hasDerivAt⟩,
      fun ⟨L, h⟩ => (hasDerivAt_iff_HD.2 h).differentiableAt⟩
  have hsa : SA U fun x : ℝ => x ∈ {x | ¬ DifferentiableAt ℝ f x} := by
    simp only [mem_ofPred_eq, hiff]
    have := sa_HD hf
    sadef
  obtain ⟨R, hR | hR⟩ := final_ray hsa
  · exfalso
    have hfin := nondiff_finite hf (R + 1) (R + 2)
    exact (Ioo_infinite (show R + 1 < R + 2 by linarith))
      (hfin.subset fun x hx => ⟨hx, hR (show R < x by linarith [hx.1])⟩)
  · exact ⟨R, fun x hx => by simpa using hR hx⟩

/-- If `φ' ≥ c/ρ` with `c > 0` on a ray, then `φ` tends to `+∞`. -/
theorem tendsto_atTop_of_deriv_ge {φ : ℝ → ℝ} {R c : ℝ} (hR : 0 < R) (hc : 0 < c)
    (hd : ∀ x ∈ Ioi R, DifferentiableAt ℝ φ x) (hge : ∀ x ∈ Ioi R, c / x ≤ deriv φ x) :
    Tendsto φ atTop atTop := by
  -- `φ - c log` is monotone on the ray
  set ψ : ℝ → ℝ := fun x => φ x - c * Real.log x
  have hψd : ∀ x ∈ Ioi R, HasDerivAt ψ (deriv φ x - c * x⁻¹) x := fun x hx =>
    (hd x hx).hasDerivAt.sub ((Real.hasDerivAt_log (by linarith [hx.out] : x ≠ 0)).const_mul c)
  have hmono : MonotoneOn ψ (Ioi R) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioi R) ?_ ?_ ?_
    · exact fun x hx => (hψd x hx).continuousAt.continuousWithinAt
    · intro x hx; rw [interior_Ioi] at hx; exact (hψd x hx).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ioi] at hx
      rw [(hψd x hx).deriv]
      have := hge x hx
      rw [div_eq_mul_inv] at this
      linarith
  have hx0 : R + 1 ∈ Ioi R := by simp
  have hlow : ∀ x ≥ R + 1, ψ (R + 1) + c * Real.log x ≤ φ x := fun x hx => by
    have := hmono hx0 (show R < x by linarith) hx
    simp only [ψ] at this
    linarith
  refine tendsto_atTop_mono' atTop ?_
    (tendsto_atTop_add_const_left atTop (ψ (R + 1)) (Real.tendsto_log_atTop.const_mul_atTop hc))
  filter_upwards [eventually_ge_atTop (R + 1)] with x hx
  exact hlow x hx

/-- **If a semialgebraic function converges at `+∞`, then `ρ φ'(ρ) → 0`.** -/
theorem tendsto_mul_deriv_zero {φ : ℝ → ℝ} (hφ : SA U φ) {t : ℝ}
    (ht : Tendsto φ atTop (𝓝 t)) : Tendsto (fun ρ => ρ * deriv φ ρ) atTop (𝓝 0) := by
  have hψ : SA U fun ρ => ρ * deriv φ ρ := by have := sa_deriv hφ; sadef
  obtain ⟨L, hL⟩ := exists_tendsto_atTop hψ
  obtain ⟨R₀, hR₀⟩ := eventually_differentiable hφ
  set R := max R₀ 1
  have hd : ∀ x ∈ Ioi R, DifferentiableAt ℝ φ x := fun x hx =>
    hR₀ x (lt_of_le_of_lt (le_max_left _ _) hx)
  have hRpos : 0 < R := lt_of_lt_of_le one_pos (le_max_right _ _)
  -- `L = 0`
  have hL0 : L = 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hneg | hpos
    · -- `ρ φ' ≤ -c` eventually: `-φ` diverges
      obtain ⟨c, hcL, hc0⟩ : ∃ c : ℝ, L < (-c : ℝ) ∧ 0 < c := by
        obtain ⟨c, hc1, hc2⟩ := EReal.lt_iff_exists_real_btwn.1 hneg
        exact ⟨-c, by simpa using hc1, by exact_mod_cast (neg_pos.2 (EReal.coe_lt_coe_iff.1 hc2))⟩
      have hev := hL.eventually (gt_mem_nhds hcL)
      obtain ⟨R₁, hR₁⟩ := eventually_atTop.1 hev
      set R' := max R R₁
      have hR'pos : 0 < R' := lt_of_lt_of_le hRpos (le_max_left _ _)
      have hdiv : Tendsto (fun x => -φ x) atTop atTop := by
        refine tendsto_atTop_of_deriv_ge hR'pos hc0 (fun x hx => (hd x
          (lt_of_le_of_lt (le_max_left _ _) hx)).neg) fun x hx => ?_
        have hxp : 0 < x := lt_trans hR'pos hx
        have h1 := hR₁ x (le_of_lt (lt_of_le_of_lt (le_max_right _ _) hx))
        have h1' : x * deriv φ x < -c := EReal.coe_lt_coe_iff.1 h1
        have hdn : deriv (fun y => -φ y) x = -deriv φ x :=
          ((hd x (lt_of_le_of_lt (le_max_left _ _) hx)).hasDerivAt.neg).deriv
        rw [hdn, div_le_iff₀' hxp]
        linarith
      exact not_tendsto_nhds_of_tendsto_atTop hdiv (-t) ht.neg
    · obtain ⟨c, hcL, hc0⟩ : ∃ c : ℝ, (c : EReal) < L ∧ 0 < c := by
        obtain ⟨c, hc1, hc2⟩ := EReal.lt_iff_exists_real_btwn.1 hpos
        exact ⟨c, hc2, EReal.coe_pos.1 hc1⟩
      have hev := hL.eventually (lt_mem_nhds hcL)
      obtain ⟨R₁, hR₁⟩ := eventually_atTop.1 hev
      set R' := max R R₁
      have hR'pos : 0 < R' := lt_of_lt_of_le hRpos (le_max_left _ _)
      have hdiv : Tendsto φ atTop atTop := by
        refine tendsto_atTop_of_deriv_ge hR'pos hc0 (fun x hx => hd x
          (lt_of_le_of_lt (le_max_left _ _) hx)) fun x hx => ?_
        have hxp : 0 < x := lt_trans hR'pos hx
        have h1 := hR₁ x (le_of_lt (lt_of_le_of_lt (le_max_right _ _) hx))
        have h1' : c < x * deriv φ x := EReal.coe_lt_coe_iff.1 h1
        rw [div_le_iff₀' hxp]
        linarith
      exact not_tendsto_nhds_of_tendsto_atTop hdiv t ht
  rw [hL0] at hL
  exact (EReal.tendsto_coe.1 (by simpa using hL))

end SemialgMoments.Families.OMin
