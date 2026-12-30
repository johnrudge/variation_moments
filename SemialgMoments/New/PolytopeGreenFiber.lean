module

public import SemialgMoments.New.PolytopeGreenDefs

/-!
# The divergence theorem on a bounded polyhedral set, one coordinate direction

`integral_pderiv_polyhedral`: for a bounded polyhedral `Ω ⊆ ℝⁿ⁺¹` and a coordinate `i` there are
finitely many real algebraic affine forms `a k` on `ℝⁿ` and bounded polyhedral sets
`AL k, AR k ⊆ ℝⁿ` with

`∫_Ω ∂_i h = ∑ k, (∫_{AL k} h(x, a k x) dx − ∫_{AR k} h(x, a k x) dx)`

for every `h` (here `(x, t)` stands for `i.insertNth t x`).  The fibres of `Ω` in the direction
`e_i` are locally constant off the roots `a k x` of the defining forms, and the conditions "`Ω_x`
contains a left (right) punctured neighbourhood of `a k x`" are again sign conditions on affine
forms in `x`.
-/

open MeasureTheory Set Filter Topology
open OAI.NumberTheory.Transcendence

@[expose] public section
noncomputable section

namespace SemialgMoments.Polytope

open Problem26 Planar

/-! ## Signs of an affine function of one variable -/

/-- the sign just to the left of a point where the sign is `s`, for slope `d`. -/
def limL (s : SignType) (d : ℝ) : SignType := if s = 0 then SignType.sign (-d) else s

/-- the sign just to the right of a point where the sign is `s`, for slope `d`. -/
def limR (s : SignType) (d : ℝ) : SignType := if s = 0 then SignType.sign d else s

theorem sign_eventually_nhds {M d t : ℝ} (h : d ≠ 0 → M + d * t ≠ 0) :
    ∀ᶠ u in 𝓝 t, SignType.sign (M + d * u) = SignType.sign (M + d * t) := by
  have hc : Continuous fun u : ℝ => M + d * u := by fun_prop
  rcases lt_trichotomy (M + d * t) 0 with h0 | h0 | h0
  · filter_upwards [(hc.tendsto t).eventually (gt_mem_nhds h0)] with u hu
    rw [sign_neg hu, sign_neg h0]
  · have hd : d = 0 := by_contra fun hd => h hd h0
    subst hd
    exact Eventually.of_forall fun u => by simp
  · filter_upwards [(hc.tendsto t).eventually (lt_mem_nhds h0)] with u hu
    rw [sign_pos hu, sign_pos h0]

theorem sign_eventually_left (M d t : ℝ) :
    ∀ᶠ u in 𝓝[<] t, SignType.sign (M + d * u) = limL (SignType.sign (M + d * t)) d := by
  by_cases h0 : M + d * t = 0
  · filter_upwards [self_mem_nhdsWithin] with u hu
    have hu' : (0 : ℝ) < t - u := sub_pos.2 hu
    have e : M + d * u = (-d) * (t - u) := by linear_combination h0
    rw [limL, h0, sign_zero, ite_eq_left rfl, e, sign_mul, sign_pos hu', mul_one]
  · have := sign_eventually_nhds (M := M) (d := d) (t := t) (fun _ => h0)
    filter_upwards [nhdsWithin_le_nhds this] with u hu
    rw [hu, limL, ite_eq_right (by rwa [sign_eq_zero_iff])]

theorem sign_eventually_right (M d t : ℝ) :
    ∀ᶠ u in 𝓝[>] t, SignType.sign (M + d * u) = limR (SignType.sign (M + d * t)) d := by
  by_cases h0 : M + d * t = 0
  · filter_upwards [self_mem_nhdsWithin] with u hu
    have hu' : (0 : ℝ) < u - t := sub_pos.2 hu
    have e : M + d * u = d * (u - t) := by linear_combination h0
    rw [limR, h0, sign_zero, ite_eq_left rfl, e, sign_mul, sign_pos hu', mul_one]
  · have := sign_eventually_nhds (M := M) (d := d) (t := t) (fun _ => h0)
    filter_upwards [nhdsWithin_le_nhds this] with u hu
    rw [hu, limR, ite_eq_right (by rwa [sign_eq_zero_iff])]

/-! ## Sets of reals given by sign conditions -/

section Fib

variable {K : ℕ} (g d : Fin K → ℝ) (b : (Fin K → SignType) → Prop)

/-- a subset of `ℝ` given by a condition on the signs of the `g k + d k * t`. -/
def sfib : Set ℝ := {t | b fun k => SignType.sign (g k + d k * t)}

theorem leftFull_sfib (t : ℝ) : LeftFull (sfib g d b) t ↔
    b fun k => limL (SignType.sign (g k + d k * t)) (d k) := by
  have ev : ∀ᶠ u in 𝓝[<] t, (fun k => SignType.sign (g k + d k * u)) =
      fun k => limL (SignType.sign (g k + d k * t)) (d k) :=
    (eventually_all.2 fun k => sign_eventually_left (g k) (d k) t).mono fun u hu => funext hu
  have hL : LeftFull (sfib g d b) t ↔ ∀ᶠ u in 𝓝[<] t, u ∈ sfib g d b := by
    rw [Filter.Eventually, mem_nhdsLT_iff_exists_Ioo_subset]
    constructor
    · rintro ⟨ε, hε, h⟩
      exact ⟨t - ε, by simpa using hε, fun u hu => h u hu.1 hu.2⟩
    · rintro ⟨l, hl, h⟩
      exact ⟨t - l, sub_pos.2 hl, fun u h1 h2 => h ⟨by linarith, h2⟩⟩
  rw [hL]
  constructor
  · intro h
    obtain ⟨u, h1, h2⟩ := (h.and ev).exists
    rw [← h2]; exact h1
  · intro h
    exact ev.mono fun u hu => by
      show b _
      rw [hu]; exact h

theorem rightFull_sfib (t : ℝ) : RightFull (sfib g d b) t ↔
    b fun k => limR (SignType.sign (g k + d k * t)) (d k) := by
  have ev : ∀ᶠ u in 𝓝[>] t, (fun k => SignType.sign (g k + d k * u)) =
      fun k => limR (SignType.sign (g k + d k * t)) (d k) :=
    (eventually_all.2 fun k => sign_eventually_right (g k) (d k) t).mono fun u hu => funext hu
  have hL : RightFull (sfib g d b) t ↔ ∀ᶠ u in 𝓝[>] t, u ∈ sfib g d b := by
    rw [Filter.Eventually, mem_nhdsGT_iff_exists_Ioo_subset]
    constructor
    · rintro ⟨ε, hε, h⟩
      exact ⟨t + ε, by simpa using hε, fun u hu => h u hu.1 hu.2⟩
    · rintro ⟨l, hl, h⟩
      exact ⟨l - t, sub_pos.2 hl, fun u h1 h2 => h ⟨h1, by linarith⟩⟩
  rw [hL]
  constructor
  · intro h
    obtain ⟨u, h1, h2⟩ := (h.and ev).exists
    rw [← h2]; exact h1
  · intro h
    exact ev.mono fun u hu => by
      show b _
      rw [hu]; exact h

theorem brk_sfib {t : ℝ} (h : Brk (sfib g d b) t) : ∃ k, d k ≠ 0 ∧ g k + d k * t = 0 := by
  by_contra hne
  push Not at hne
  apply h
  have ev : ∀ᶠ u in 𝓝 t, (fun k => SignType.sign (g k + d k * u)) =
      fun k => SignType.sign (g k + d k * t) :=
    (eventually_all.2 fun k => sign_eventually_nhds (hne k)).mono fun u hu => funext hu
  obtain ⟨ε, hε, he⟩ := Metric.eventually_nhds_iff.1 ev
  refine ⟨ε, hε, fun u hu => ?_⟩
  have := he (show dist u t < ε from hu)
  show b _ ↔ b _
  rw [this]

end Fib

/-- A sum over the image of a finite family is the sum over the first representatives. -/
theorem sum_image_first {K : ℕ} (S : Finset (Fin K)) (a : Fin K → ℝ) (w : ℝ → ℂ) :
    ∑ t ∈ S.image a, w t = ∑ k ∈ S, if (∀ l ∈ S, l < k → a l ≠ a k) then w (a k) else 0 := by
  classical
  set S' := S.filter fun k => ∀ l ∈ S, l < k → a l ≠ a k with hS'
  have himg : S.image a = S'.image a := by
    apply Finset.Subset.antisymm
    · intro t ht
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 ht
      have hne : (S.filter fun l => a l = a k).Nonempty := ⟨k, Finset.mem_filter.2 ⟨hk, rfl⟩⟩
      have hlm := Finset.min'_mem _ hne
      obtain ⟨hlS, hla⟩ := Finset.mem_filter.1 hlm
      refine Finset.mem_image.2 ⟨_, Finset.mem_filter.2 ⟨hlS, fun l' hl'S hlt heq => ?_⟩, hla⟩
      have hl'm : l' ∈ S.filter fun l => a l = a k := Finset.mem_filter.2 ⟨hl'S, heq.trans hla⟩
      have := Finset.min'_le _ _ hl'm
      exact absurd hlt (not_lt.2 this)
    · exact Finset.image_subset_image (Finset.filter_subset _ _)
  have hinj : Set.InjOn a (S' : Set (Fin K)) := by
    intro k hk l hl hkl
    obtain ⟨hkS, hk'⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hk)
    obtain ⟨hlS, hl'⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hl)
    rcases lt_trichotomy k l with h | h | h
    · exact absurd hkl (hl' k hkS h)
    · exact h
    · exact absurd hkl.symm (hk' l hlS h)
  rw [himg, Finset.sum_image hinj, hS', Finset.sum_filter]

theorem continuous_insertNth {n : ℕ} (i : Fin (n + 1)) (x : Fin n → ℝ) :
    Continuous fun t : ℝ => (i.insertNth t x : Fin (n + 1) → ℝ) :=
  Continuous.finInsertNth i continuous_id continuous_const

/-- A continuous function is integrable on a bounded measurable set. -/
theorem integrableOn_of_bounded {n : ℕ} {A : Set (Fin n → ℝ)} (hb : Bornology.IsBounded A)
    {h : (Fin n → ℝ) → ℂ} (hh : Continuous h) : IntegrableOn h A := by
  obtain ⟨R, hR⟩ := hb.subset_closedBall (0 : Fin n → ℝ)
  exact (hh.continuousOn.integrableOn_compact (isCompact_closedBall 0 R)).mono_set hR

/-- **The divergence theorem on a bounded polyhedral set, in one coordinate direction.** -/
theorem integral_pderiv_polyhedral {n : ℕ} {Ω : Set (Fin (n + 1) → ℝ)} (hΩ : IsPolyhedral Ω)
    (hb : Bornology.IsBounded Ω) (i : Fin (n + 1)) :
    ∃ (K : ℕ) (a : Fin K → (Fin n → ℝ) → ℝ) (AL AR : Fin K → Set (Fin n → ℝ)),
      (∀ k, RAff (a k)) ∧ (∀ k, IsPolyhedral (AL k) ∧ Bornology.IsBounded (AL k)) ∧
      (∀ k, IsPolyhedral (AR k) ∧ Bornology.IsBounded (AR k)) ∧
      ∀ h h' : (Fin (n + 1) → ℝ) → ℂ, Continuous h → Continuous h' →
        (∀ (x : Fin n → ℝ) (t : ℝ),
          HasDerivAt (fun t => h (i.insertNth t x)) (h' (i.insertNth t x)) t) →
        ∫ y in Ω, h' y = ∑ k, ((∫ x in AL k, h (i.insertNth (a k x) x)) -
          ∫ x in AR k, h (i.insertNth (a k x) x)) := by
  classical
  have hΩm : MeasurableSet Ω := hΩ.measurableSet
  obtain ⟨K, f, b, hf, hmem⟩ := hΩ
  choose d g hd hg hfg using fun k => (hf k).insertNth i
  obtain ⟨R, hR⟩ := hb.subset_closedBall (0 : Fin (n + 1) → ℝ)
  set a : Fin K → (Fin n → ℝ) → ℝ := fun k x => (-(d k)⁻¹) * g k x with ha
  have haff : ∀ k, RAff (a k) := fun k =>
    (hg k).const_mul (by push_cast; exact neg_mem (inv_mem (hd k)))
  set N : Fin K → Fin K → (Fin n → ℝ) → ℝ := fun k l x => g l x + d l * a k x with hN
  have hNaff : ∀ k l, RAff (N k l) := fun k l => (hg l).add ((haff k).const_mul (hd l))
  set first : Fin K → (Fin K → SignType) → Prop :=
    fun k σ => d k ≠ 0 ∧ ∀ l, l < k → d l ≠ 0 → σ l ≠ 0 with hfirst
  set AL : Fin K → Set (Fin n → ℝ) := fun k =>
    {x | first k (fun l => SignType.sign (N k l x)) ∧
      b fun l => limL (SignType.sign (N k l x)) (d l)} with hAL
  set AR : Fin K → Set (Fin n → ℝ) := fun k =>
    {x | first k (fun l => SignType.sign (N k l x)) ∧
      b fun l => limR (SignType.sign (N k l x)) (d l)} with hAR
  set fib : (Fin n → ℝ) → Set ℝ := fun x => sfib (fun k => g k x) d b with hfibdef
  have hfib : ∀ x t, i.insertNth t x ∈ Ω ↔ t ∈ fib x := fun x t => by
    rw [hmem]; simp only [hfg]; rfl
  have hnorm : ∀ u x, i.insertNth u x ∈ Ω → ‖x‖ ≤ R ∧ |u| ≤ R := by
    intro u x h
    have h1 : ‖(i.insertNth u x : Fin (n + 1) → ℝ)‖ ≤ R := mem_closedBall_zero_iff.1 (hR h)
    have hR0 : 0 ≤ R := (norm_nonneg _).trans h1
    refine ⟨(pi_norm_le_iff_of_nonneg hR0).2 fun j => ?_, ?_⟩
    · have := (norm_le_pi_norm (i.insertNth u x : Fin (n + 1) → ℝ) (i.succAbove j)).trans h1
      simpa using this
    · have := (norm_le_pi_norm (i.insertNth u x : Fin (n + 1) → ℝ) i).trans h1
      simpa using this
  have hLF : ∀ k x, LeftFull (fib x) (a k x) ↔
      b fun l => limL (SignType.sign (N k l x)) (d l) := fun k x => leftFull_sfib _ _ _ _
  have hRF : ∀ k x, RightFull (fib x) (a k x) ↔
      b fun l => limR (SignType.sign (N k l x)) (d l) := fun k x => rightFull_sfib _ _ _ _
  have hALb : ∀ k, Bornology.IsBounded (AL k) := fun k =>
    (Metric.isBounded_closedBall (x := (0 : Fin n → ℝ)) (r := R)).subset fun x hx => by
      obtain ⟨ε, hε, h⟩ := (hLF k x).2 hx.2
      have := h (a k x - ε / 2) (by linarith) (by linarith)
      exact mem_closedBall_zero_iff.2 (hnorm _ x ((hfib x _).2 this)).1
  have hARb : ∀ k, Bornology.IsBounded (AR k) := fun k =>
    (Metric.isBounded_closedBall (x := (0 : Fin n → ℝ)) (r := R)).subset fun x hx => by
      obtain ⟨ε, hε, h⟩ := (hRF k x).2 hx.2
      have := h (a k x + ε / 2) (by linarith) (by linarith)
      exact mem_closedBall_zero_iff.2 (hnorm _ x ((hfib x _).2 this)).1
  have hALp : ∀ k, IsPolyhedral (AL k) := fun k =>
    ⟨K, N k, fun σ => first k σ ∧ b fun l => limL (σ l) (d l), hNaff k, fun x => Iff.rfl⟩
  have hARp : ∀ k, IsPolyhedral (AR k) := fun k =>
    ⟨K, N k, fun σ => first k σ ∧ b fun l => limR (σ l) (d l), hNaff k, fun x => Iff.rfl⟩
  refine ⟨K, a, AL, AR, haff, fun k => ⟨hALp k, hALb k⟩, fun k => ⟨hARp k, hARb k⟩, ?_⟩
  intro h h' hh hh' hder
  set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i with he
  have mp := volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i
  have hes : ∀ (t : ℝ) (x : Fin n → ℝ), e.symm (t, x) = i.insertNth t x := fun t x => rfl
  have hfm : ∀ x, MeasurableSet (fib x) := fun x => by
    have : fib x = (fun t : ℝ => e.symm (t, x)) ⁻¹' Ω := by
      ext t; exact (hfib x t).symm
    rw [this]
    exact hΩm.preimage (e.symm.measurable.comp measurable_prodMk_right)
  have hfb : ∀ x, Bornology.IsBounded (fib x) := fun x =>
    (Metric.isBounded_closedBall (x := (0 : ℝ)) (r := R)).subset fun t ht => by
      rw [mem_closedBall_zero_iff]; exact (hnorm t x ((hfib x t).2 ht)).2
  -- Fubini
  have fub : ∫ y in Ω, h' y = ∫ x, ∫ t in fib x, h' (i.insertNth t x) := by
    have hint : Integrable (Ω.indicator h') := by
      rw [integrable_indicator_iff hΩm]
      exact integrableOn_of_bounded hb hh'
    have hint2 : Integrable (fun p : ℝ × (Fin n → ℝ) => Ω.indicator h' (e.symm p))
        ((volume : Measure ℝ).prod (volume : Measure (Fin n → ℝ))) :=
      (mp.symm.integrable_comp_emb e.symm.measurableEmbedding).2 hint
    have e1 : ∫ y, Ω.indicator h' y = ∫ p, Ω.indicator h' (e.symm p)
        ∂((volume : Measure ℝ).prod (volume : Measure (Fin n → ℝ))) :=
      (mp.symm.integral_comp' (Ω.indicator h')).symm
    rw [← integral_indicator hΩm, e1, integral_prod_symm _ hint2]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    show ∫ t, Ω.indicator h' (e.symm (t, x)) = ∫ t in fib x, h' (i.insertNth t x)
    rw [← integral_indicator (hfm x)]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    simp only [hes, Set.indicator]
    by_cases ht : t ∈ fib x
    · rw [ite_eq_left ht, ite_eq_left ((hfib x t).2 ht)]
    · rw [ite_eq_right ht, ite_eq_right (fun hc => ht ((hfib x t).1 hc))]
  -- the fibrewise formula
  set S : Finset (Fin K) := Finset.univ.filter fun k => d k ≠ 0 with hS
  have hda : ∀ k x, d k ≠ 0 → d k * a k x = -g k x := fun k x hk => by
    simp only [ha]; field_simp
  have hD : ∀ x t, Brk (fib x) t → t ∈ S.image fun k => a k x := by
    intro x t ht
    obtain ⟨k, hk0, hk⟩ := brk_sfib _ _ _ ht
    refine Finset.mem_image.2 ⟨k, Finset.mem_filter.2 ⟨Finset.mem_univ _, hk0⟩, ?_⟩
    have := hda k x hk0
    have hk' : g k x + d k * t = 0 := hk
    exact mul_left_cancel₀ hk0 (by linarith)
  have hfst : ∀ k x, d k ≠ 0 → ((∀ l ∈ S, l < k → a l x ≠ a k x) ↔
      first k fun l => SignType.sign (N k l x)) := by
    intro k x hk0
    have hN0 : ∀ l, d l ≠ 0 → (SignType.sign (N k l x) ≠ 0 ↔ a l x ≠ a k x) := by
      intro l hl
      have e1 : N k l x = d l * (a k x - a l x) := by
        simp only [hN]; rw [mul_sub, hda l x hl]; ring
      rw [Ne, sign_eq_zero_iff, e1, mul_eq_zero, not_or, sub_eq_zero]
      exact ⟨fun h => fun h' => h.2 h'.symm, fun h => ⟨hl, fun h' => h h'.symm⟩⟩
    constructor
    · intro hh
      exact ⟨hk0, fun l hlk hl => (hN0 l hl).2
        (hh l (Finset.mem_filter.2 ⟨Finset.mem_univ _, hl⟩) hlk)⟩
    · rintro ⟨-, hh⟩ l hl hlk
      have hl0 := (Finset.mem_filter.1 hl).2
      exact (hN0 l hl0).1 (hh l hlk hl0)
  have key : ∀ x, ∫ t in fib x, h' (i.insertNth t x) =
      ∑ k, ((AL k).indicator (fun x => h (i.insertNth (a k x) x)) x -
        (AR k).indicator (fun x => h (i.insertNth (a k x) x)) x) := by
    intro x
    rw [integral_deriv_eq_sum_jump (hfm x) (hfb x) (hD x) (hder x)
      (hh'.comp (continuous_insertNth i x)),
      sum_image_first S (fun k => a k x) (fun t => Planar.jump (fib x) t * h (i.insertNth t x)),
      hS, Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ => ?_
    have mL : x ∈ AL k ↔ first k (fun l => SignType.sign (N k l x)) ∧ LeftFull (fib x) (a k x) :=
      and_congr Iff.rfl (hLF k x).symm
    have mR : x ∈ AR k ↔ first k (fun l => SignType.sign (N k l x)) ∧ RightFull (fib x) (a k x) :=
      and_congr Iff.rfl (hRF k x).symm
    by_cases hk0 : d k ≠ 0
    · rw [ite_eq_left hk0]
      rw [← hS]
      by_cases hF : first k (fun l => SignType.sign (N k l x))
      · rw [ite_eq_left ((hfst k x hk0).2 hF)]
        by_cases hL : LeftFull (fib x) (a k x) <;> by_cases hRt : RightFull (fib x) (a k x) <;>
          simp [Set.indicator, mL, mR, hF, hL, hRt, Planar.jump]
      · rw [ite_eq_right (fun hc => hF ((hfst k x hk0).1 hc))]
        simp [Set.indicator, mL, mR, hF]
    · rw [ite_eq_right hk0]
      have hF : ¬ first k (fun l => SignType.sign (N k l x)) := fun hc => hk0 hc.1
      simp [Set.indicator, mL, mR, hF]
  have hcont : ∀ k, Continuous fun x : Fin n → ℝ => h (i.insertNth (a k x) x) := fun k =>
    hh.comp (Continuous.finInsertNth i (haff k).continuous continuous_id)
  have hIL : ∀ k, Integrable ((AL k).indicator fun x => h (i.insertNth (a k x) x)) := fun k =>
    (integrable_indicator_iff (hALp k).measurableSet).2 (integrableOn_of_bounded (hALb k) (hcont k))
  have hIR : ∀ k, Integrable ((AR k).indicator fun x => h (i.insertNth (a k x) x)) := fun k =>
    (integrable_indicator_iff (hARp k).measurableSet).2 (integrableOn_of_bounded (hARb k) (hcont k))
  have key2 : ∫ x, ∫ t in fib x, h' (i.insertNth t x) =
      ∫ x, ∑ k, ((AL k).indicator (fun x => h (i.insertNth (a k x) x)) x -
        (AR k).indicator (fun x => h (i.insertNth (a k x) x)) x) :=
    integral_congr_ae (Eventually.of_forall key)
  have hI : ∀ k, Integrable fun x => (AL k).indicator (fun x => h (i.insertNth (a k x) x)) x -
      (AR k).indicator (fun x => h (i.insertNth (a k x) x)) x := fun k => (hIL k).sub (hIR k)
  rw [fub, key2, integral_finsetSum _ fun k _ => hI k]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_sub (hIL k) (hIR k), integral_indicator (hALp k).measurableSet,
    integral_indicator (hARp k).measurableSet]

end SemialgMoments.Polytope

end
end
