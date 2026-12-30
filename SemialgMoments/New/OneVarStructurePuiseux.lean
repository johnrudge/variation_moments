module

public import SemialgMoments.New.OneVarStructureDefs
public import SemialgMoments.Monodromy.Singular
public import Mathlib.Analysis.SpecialFunctions.NonIntegrable

/-!
# Real branches of algebraic functions are meromorphic in a Puiseux parameter

* `puiseux_right`: a continuous root `h` of `P(x, ·)` on a right neighbourhood of `c` is of the
  form `h (c + u ^ N) = F u` with `F` meromorphic at `0`.
* `puiseux_top`: the same at `+∞`, with `x = u ^ (-N)`.
* `meromorphicAt_comp_pow`: change of ramification index.
* `analytic_of_meromorphic_integrable`: a meromorphic germ which is integrable along `(0, δ)` has
  a removable singularity.
-/

@[expose] public section
noncomputable section

open Polynomial Filter Topology Set
open scoped LaurentSeries

namespace SemialgMoments.OneVar

open Monodromy

/-- The inclusion `ℝ → ℂ` maps right neighbourhoods of `0` to punctured neighbourhoods. -/
lemma partE_tendsto_ofReal :
    Tendsto (fun u : ℝ => (u : ℂ)) (𝓝[>] 0) (𝓝[≠] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · exact (Complex.continuous_ofReal.tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with u hu
    simpa using (ne_of_gt hu)

/-- The common argument: a continuous selection of roots along the positive real axis of the
Puiseux parameter is the sum of a single Puiseux root. -/
theorem partE_core {P : ℂ[X][X]} {ι : ℂ[X] →+* ℂ⸨X⸩} {γ : ℂ → ℂ} (D : PuiseuxData P ι γ)
    {g : ℝ → ℂ}
    (hroot : ∀ᶠ u : ℝ in 𝓝[>] 0, (spec P (γ ((u : ℂ) ^ (D.e : ℕ)))).eval (g u) = 0)
    (hlead : ∀ᶠ u : ℝ in 𝓝[>] 0, P.leadingCoeff.eval (γ ((u : ℂ) ^ (D.e : ℕ))) ≠ 0)
    (hcont : ∀ᶠ u : ℝ in 𝓝[>] 0, ContinuousAt g u) :
    ∃ F : ℂ → ℂ, MeromorphicAt F 0 ∧ ∀ᶠ u : ℝ in 𝓝[>] 0, F (u : ℂ) = g u := by
  classical
  set S := (puiseuxRoots P ι D.e).toFinset with hS
  have hmem : ∀ s, s ∈ S ↔ s ∈ puiseuxRoots P ι D.e := fun s => Multiset.mem_toFinset
  have hdist : ∀ᶠ u : ℝ in 𝓝[>] 0, ∀ s ∈ S, ∀ s' ∈ S, s ≠ s' →
      s.sumAt (u : ℂ) ≠ s'.sumAt (u : ℂ) := by
    rw [Filter.eventually_all_finset]
    intro s hs
    rw [Filter.eventually_all_finset]
    intro s' hs'
    by_cases hne : s = s'
    · simp [hne]
    have h1 := ((D.represents s ((hmem s).mp hs)).sub
      (D.represents s' ((hmem s').mp hs'))).atZero D.pos
    have h2 := h1.eventually_ne (sub_ne_zero.mpr hne)
    filter_upwards [partE_tendsto_ofReal.eventually h2] with u hu _
    simpa [sub_eq_zero] using hu
  have hsmall : ∀ᶠ u : ℝ in 𝓝[>] 0, u < D.r :=
    (eventually_lt_nhds D.pos).filter_mono nhdsWithin_le_nhds
  obtain ⟨δ, hδ, H⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (hroot.and (hlead.and (hcont.and (hdist.and hsmall))))
  rw [mem_Ioi] at hδ
  -- facts on `(0, δ)`
  have hin : ∀ u ∈ Ioo (0 : ℝ) δ, (u : ℂ) ≠ 0 ∧ ‖(u : ℂ)‖ < D.r := fun u hu =>
    ⟨by simpa using hu.1.ne', by
      rw [Complex.norm_real, Real.norm_of_nonneg hu.1.le]; exact (H hu).2.2.2.2⟩
  have hex : ∀ u ∈ Ioo (0 : ℝ) δ, ∃ s ∈ S, g u = s.sumAt (u : ℂ) := fun u hu => by
    obtain ⟨s, hs, e⟩ := D.exists_eq_sumAt (hin u hu).1 (hin u hu).2 (H hu).2.1 (H hu).1
    exact ⟨s, (hmem s).mpr hs, e⟩
  have hsc : ∀ s ∈ S, ∀ u ∈ Ioo (0 : ℝ) δ, ContinuousAt (fun v : ℝ => s.sumAt (v : ℂ)) u :=
    fun s hs u hu =>
      ContinuousAt.comp (f := fun v : ℝ => (v : ℂ)) (g := s.sumAt)
        ((D.represents s ((hmem s).mp hs)).analyticOnNhd _ (hin u hu)).continuousAt
        Complex.continuous_ofReal.continuousAt
  have hu0 : δ / 2 ∈ Ioo (0 : ℝ) δ := ⟨by linarith, by linarith⟩
  obtain ⟨s0, hs0, e0⟩ := hex _ hu0
  set U : Set ℝ := {v | v ∈ Ioo (0 : ℝ) δ ∧ g v = s0.sumAt (v : ℂ)} with hU
  have hUo : IsOpen U := by
    rw [isOpen_iff_mem_nhds]
    rintro u ⟨hu, hgu⟩
    have h1 : ∀ᶠ v in 𝓝 u, ∀ s ∈ S, s ≠ s0 → g v ≠ s.sumAt (v : ℂ) := by
      rw [Filter.eventually_all_finset]
      intro s hs
      by_cases hne : s = s0
      · simp [hne]
      have hc : ContinuousAt (fun v : ℝ => g v - s.sumAt (v : ℂ)) u :=
        (H hu).2.2.1.sub (hsc s hs u hu)
      have hnz : g u - s.sumAt (u : ℂ) ≠ 0 := by
        rw [hgu]
        exact sub_ne_zero.mpr ((H hu).2.2.2.1 s0 hs0 s hs (Ne.symm hne))
      filter_upwards [hc.eventually_ne hnz] with v hv _
      exact sub_ne_zero.mp hv
    filter_upwards [h1, isOpen_Ioo.mem_nhds hu] with v hv hvI
    refine ⟨hvI, ?_⟩
    obtain ⟨s, hs, e⟩ := hex v hvI
    by_cases hne : s = s0
    · rw [e, hne]
    · exact absurd e (hv s hs hne)
  have hsub : Ioo (0 : ℝ) δ ⊆ U := by
    refine isPreconnected_Ioo.subset_of_closure_inter_subset hUo ⟨δ / 2, hu0, hu0, e0⟩ ?_
    rintro v ⟨hvc, hvI⟩
    refine ⟨hvI, ?_⟩
    have hc : ContinuousAt (fun v : ℝ => g v - s0.sumAt (v : ℂ)) v :=
      (H hvI).2.2.1.sub (hsc s0 hs0 v hvI)
    have hfr : ∃ᶠ x in 𝓝 v, g x - s0.sumAt (x : ℂ) = (0 : ℂ) :=
      (mem_closure_iff_frequently.mp hvc).mono fun x hx => sub_eq_zero.mpr hx.2
    exact sub_eq_zero.mp
      (tendsto_nhds_unique_of_frequently_eq hc.tendsto tendsto_const_nhds hfr)
  refine ⟨s0.sumAt, ((D.represents s0 ((hmem s0).mp hs0)).atZero D.pos).meromorphicAt, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT hδ] with u hu
  exact (hsub hu).2.symm

/-- A nonzero complex polynomial has finitely many real roots. -/
lemma partE_eventually_cofinite {q : ℂ[X]} (hq : q ≠ 0) :
    ∀ᶠ x : ℝ in cofinite, q.eval (x : ℂ) ≠ 0 := by
  have hfin : {x : ℝ | q.eval (x : ℂ) = 0}.Finite := by
    refine Set.Finite.subset ((q.roots.toFinset.finite_toSet).preimage
      (Complex.ofReal_injective.injOn (s := _))) fun x hx => ?_
    simpa [hq] using hx
  simpa [Filter.eventually_cofinite] using hfin

/-- finite right-sided endpoint: `x = c + u^N` -/
theorem puiseux_right {h : ℝ → ℂ} {c : ℝ} {P : ℂ[X][X]} (hP : P ≠ 0)
    (hroot : ∀ᶠ x : ℝ in 𝓝[>] c, (spec P (x : ℂ)).eval (h x) = 0)
    (hcont : ∀ᶠ x : ℝ in 𝓝[>] c, ContinuousAt h x) :
    ∃ (N : ℕ) (F : ℂ → ℂ), 0 < N ∧ MeromorphicAt F 0 ∧
      ∀ᶠ u : ℝ in 𝓝[>] 0, F (u : ℂ) = h (c + u ^ N) := by
  obtain ⟨D⟩ := nonempty_puiseuxData_at P (c : ℂ)
  have hN : (D.e : ℕ) ≠ 0 := D.e.pos.ne'
  have htend : Tendsto (fun u : ℝ => c + u ^ (D.e : ℕ)) (𝓝[>] 0) (𝓝[>] c) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have : Continuous fun u : ℝ => c + u ^ (D.e : ℕ) := by fun_prop
      exact (this.tendsto' 0 c (by simp [hN])).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with u hu
      have : 0 < u ^ (D.e : ℕ) := pow_pos hu _
      simp only [mem_Ioi]; linarith
  have hlead0 : ∀ᶠ x : ℝ in 𝓝[>] c, P.leadingCoeff.eval (x : ℂ) ≠ 0 :=
    (partE_eventually_cofinite (leadingCoeff_ne_zero.mpr hP)).filter_mono
      ((nhdsWithin_mono c fun x (hx : c < x) => hx.ne').trans (nhdsNE_le_cofinite c))
  obtain ⟨F, hF, hFg⟩ := partE_core D (g := fun u => h (c + u ^ (D.e : ℕ)))
    (by
      filter_upwards [htend.eventually hroot] with u hu
      simpa using hu)
    (by
      filter_upwards [htend.eventually hlead0] with u hu
      simpa using hu)
    (by
      filter_upwards [htend.eventually hcont] with u hu
      exact ContinuousAt.comp (g := h) hu (by fun_prop))
  exact ⟨D.e, F, D.e.pos, hF, hFg⟩

/-- the end at `+∞`: `x = u^(-N)` -/
theorem puiseux_top {h : ℝ → ℂ} {P : ℂ[X][X]} (hP : P ≠ 0)
    (hroot : ∀ᶠ x : ℝ in atTop, (spec P (x : ℂ)).eval (h x) = 0)
    (hcont : ∀ᶠ x : ℝ in atTop, ContinuousAt h x) :
    ∃ (N : ℕ) (F : ℂ → ℂ), 0 < N ∧ MeromorphicAt F 0 ∧
      ∀ᶠ u : ℝ in 𝓝[>] 0, F (u : ℂ) = h ((u ^ N)⁻¹) := by
  obtain ⟨D⟩ := nonempty_puiseuxData_infty P
  have hN : (D.e : ℕ) ≠ 0 := D.e.pos.ne'
  have htend0 : Tendsto (fun u : ℝ => u ^ (D.e : ℕ)) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have : Continuous fun u : ℝ => u ^ (D.e : ℕ) := by fun_prop
      exact (this.tendsto' 0 0 (by simp [hN])).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with u hu
      exact pow_pos hu _
  have htend : Tendsto (fun u : ℝ => (u ^ (D.e : ℕ))⁻¹) (𝓝[>] 0) atTop :=
    tendsto_inv_nhdsGT_zero.comp htend0
  have hlead0 : ∀ᶠ x : ℝ in atTop, P.leadingCoeff.eval (x : ℂ) ≠ 0 :=
    (partE_eventually_cofinite (leadingCoeff_ne_zero.mpr hP)).filter_mono atTop_le_cofinite
  obtain ⟨F, hF, hFg⟩ := partE_core D (g := fun u => h ((u ^ (D.e : ℕ))⁻¹))
    (by
      filter_upwards [htend.eventually hroot] with u hu
      simpa using hu)
    (by
      filter_upwards [htend.eventually hlead0] with u hu
      simpa using hu)
    (by
      filter_upwards [htend.eventually hcont, self_mem_nhdsWithin] with u hu hu0
      have hne : u ^ (D.e : ℕ) ≠ 0 := (pow_pos hu0 _).ne'
      exact ContinuousAt.comp (g := h) hu
        ((continuousAt_id.pow _).inv₀ hne))
  exact ⟨D.e, F, D.e.pos, hF, hFg⟩

/-- change of ramification index -/
theorem meromorphicAt_comp_pow {F : ℂ → ℂ} (hF : MeromorphicAt F 0) {k : ℕ} (hk : 0 < k) :
    MeromorphicAt (fun u => F (u ^ k)) 0 := by
  have h0 : ((0 : ℂ)) ^ k = 0 := by simp [hk.ne']
  have := MeromorphicAt.comp_analyticAt (f := F) (g := fun u : ℂ => u ^ k) (x := 0)
    (by rw [h0]; exact hF) (by fun_prop)
  exact this

/-- a function meromorphic at `0` and integrable on a right neighbourhood `(0, δ)` of `0` along
the real axis has a removable singularity: it agrees near `0` (off `0`) with a function analytic
at `0` -/
theorem analytic_of_meromorphic_integrable {F : ℂ → ℂ} (hF : MeromorphicAt F 0) {δ : ℝ}
    (hδ : 0 < δ)
    (hint : MeasureTheory.IntegrableOn (fun u : ℝ => F (u : ℂ)) (Set.Ioo 0 δ)) :
    ∃ G : ℂ → ℂ, AnalyticAt ℂ G 0 ∧ ∀ᶠ z in 𝓝[≠] (0 : ℂ), G z = F z := by
  rcases hord : meromorphicOrderAt F 0 with _ | n
  · refine ⟨fun _ => 0, analyticAt_const, ?_⟩
    filter_upwards [meromorphicOrderAt_eq_top_iff.mp hord] with z hz
    exact hz.symm
  obtain ⟨g, hg, hg0, hFg⟩ := (meromorphicOrderAt_eq_int_iff hF).mp hord
  simp only [sub_zero, smul_eq_mul] at hFg
  by_cases hn : 0 ≤ n
  · refine ⟨fun z => z ^ n.toNat * g z, by fun_prop, ?_⟩
    filter_upwards [hFg] with z hz
    rw [hz, ← zpow_natCast, Int.toNat_of_nonneg hn]
  exfalso
  have hn1 : (1 : ℤ) ≤ -n := by omega
  set m : ℝ := ‖g 0‖ / 2 with hm
  have hmpos : 0 < m := by positivity
  have hgm : ∀ᶠ z in 𝓝[≠] (0 : ℂ), m ≤ ‖g z‖ := by
    have : ∀ᶠ z in 𝓝 (0 : ℂ), m < ‖g z‖ :=
      hg.continuousAt.norm.eventually_const_lt (by rw [hm]; linarith [norm_pos_iff.mpr hg0])
    exact (this.filter_mono nhdsWithin_le_nhds).mono fun z hz => hz.le
  obtain ⟨ε, hε, H⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (partE_tendsto_ofReal.eventually (hFg.and hgm))
  rw [mem_Ioi] at hε
  set η : ℝ := min (min ε δ) 1 with hη
  have hηpos : 0 < η := by positivity
  have hbound : ∀ u ∈ Ioo (0 : ℝ) η, ‖u⁻¹‖ ≤ m⁻¹ * ‖F (u : ℂ)‖ := by
    intro u hu
    have huε : u ∈ Ioo (0 : ℝ) ε := ⟨hu.1, hu.2.trans_le ((min_le_left _ _).trans (min_le_left _ _))⟩
    have hu1 : u ≤ 1 := (hu.2.trans_le (min_le_right _ _)).le
    obtain ⟨hFu, hgu⟩ := H huε
    have h1 : u⁻¹ ≤ u ^ n := by
      have : (u⁻¹) ^ (1 : ℤ) ≤ (u⁻¹) ^ (-n) :=
        zpow_le_zpow_right₀ ((one_le_inv₀ hu.1).mpr hu1) hn1
      simpa [inv_zpow'] using this
    have h2 : ‖F (u : ℂ)‖ = u ^ n * ‖g (u : ℂ)‖ := by
      rw [hFu, norm_mul, norm_zpow, Complex.norm_real, Real.norm_of_nonneg hu.1.le]
    rw [h2, Real.norm_of_nonneg (inv_nonneg.mpr hu.1.le)]
    have h3 : u⁻¹ * m ≤ u ^ n * ‖g (u : ℂ)‖ :=
      mul_le_mul h1 hgu hmpos.le (zpow_nonneg hu.1.le _)
    rw [inv_mul_eq_div, le_div_iff₀ hmpos]
    exact h3
  have hI : MeasureTheory.IntegrableOn (fun u : ℝ => u⁻¹) (Ioo 0 η) := by
    have hsub : Ioo (0 : ℝ) η ⊆ Ioo 0 δ :=
      Ioo_subset_Ioo_right ((min_le_left _ _).trans (min_le_right _ _))
    refine MeasureTheory.Integrable.mono' (((hint.mono_set hsub).norm).const_mul m⁻¹)
      measurable_inv.aestronglyMeasurable ?_
    exact (MeasureTheory.ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall hbound)
  have hI2 : IntervalIntegrable (fun u : ℝ => u⁻¹) MeasureTheory.volume 0 η :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hηpos.le).mpr hI
  rcases intervalIntegrable_inv_iff.mp hI2 with h | h
  · exact hηpos.ne h
  · exact h ⟨by simp [hηpos.le], by simp [hηpos.le]⟩

end SemialgMoments.OneVar
