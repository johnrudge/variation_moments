module

public import SemialgMoments.Families.RayTop5

/-!
# Transport on rays, VI: the identity theorem along the ray, and small bridges

* `connect_identity`: a function on `(0, b')` which vanishes near one point and which, near every
  point `r₀`, vanishes exactly where a function analytic near `1/r₀` vanishes at `1/r`, vanishes
  on all of `(0, b')`.
* `analyticAt_of_afib`: germs of fibre periods are analytic off the exceptional set.
* `perVc_push_enum`: the semialgebraic period of a pushed chain as a finite sum.
* `trPer_eq_fibPerC`: the transported period is the period of the pushed fibre cycle.
-/

@[expose] public section
noncomputable section

open Set Filter Topology Metric

namespace SemialgMoments.ArithVar.VarN.RayTop

open CubeDatum TrivChains TrivHyp Collapse

/-- **The identity theorem along the ray.** -/
theorem connect_identity {b' : ℝ} (F : ℝ → ℂ)
    (hloc : ∀ r₀ ∈ Ioo 0 b', ∃ D : ℂ → ℂ, ∃ ε > 0, AnalyticOnNhd ℂ D (ball ((r₀ : ℂ))⁻¹ ε) ∧
      ∀ᶠ r in 𝓝 r₀, (F r = 0 ↔ D ((r : ℂ))⁻¹ = 0))
    {rs : ℝ} (hrs : rs ∈ Ioo 0 b') (hbase : ∀ᶠ r in 𝓝 rs, F r = 0) :
    ∀ r ∈ Ioo 0 b', F r = 0 := by
  set A : Set ℝ := {r | r ∈ Ioo 0 b' ∧ ∀ᶠ r' in 𝓝 r, F r' = 0} with hA
  have hAo : IsOpen A := by
    rw [isOpen_iff_mem_nhds]
    rintro r ⟨hr, hev⟩
    filter_upwards [isOpen_Ioo.mem_nhds hr, hev.eventually_nhds] with r' h1 h2 using ⟨h1, h2⟩
  have hsub : Ioo 0 b' ⊆ A := by
    refine isPreconnected_Ioo.subset_of_closure_inter_subset hAo ⟨rs, hrs, hrs, hbase⟩ ?_
    rintro r₀ ⟨hcl, hr₀⟩
    obtain ⟨D, ε, hε, hD, hev⟩ := hloc r₀ hr₀
    have hinvc : ContinuousAt (fun t : ℝ => ((t : ℂ))⁻¹) r₀ :=
      (Complex.continuous_ofReal.continuousAt).inv₀ (Complex.ofReal_ne_zero.2 hr₀.1.ne')
    have hball : ∀ᶠ r : ℝ in 𝓝 r₀, ((r : ℂ))⁻¹ ∈ ball ((r₀ : ℂ))⁻¹ ε :=
      hinvc.eventually (isOpen_ball.mem_nhds (mem_ball_self hε))
    obtain ⟨U, hU, hUo, hr₀U⟩ := _root_.mem_nhds_iff.1 (hev.and (hball.and (isOpen_Ioo.mem_nhds hr₀)))
    obtain ⟨r₁, hr₁U, hr₁A⟩ := mem_closure_iff.1 hcl U hUo hr₀U
    -- `D` vanishes near `1/r₁`
    have hD0 : ∀ᶠ r : ℝ in 𝓝 r₁, D ((r : ℂ))⁻¹ = 0 := by
      filter_upwards [hr₁A.2, hUo.mem_nhds hr₁U] with r h1 h2
      exact (hU h2).1.1 h1
    have hr₁0 : r₁ ≠ 0 := (hU hr₁U).2.2.1.ne'
    have htend : Tendsto (fun r : ℝ => ((r : ℂ))⁻¹) (𝓝[≠] r₁) (𝓝[≠] ((r₁ : ℂ))⁻¹) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · exact ((Complex.continuous_ofReal.continuousAt).inv₀
          (Complex.ofReal_ne_zero.2 hr₁0)).tendsto.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with r hr
        simp only [mem_compl_iff, mem_singleton_iff, inv_inj, Complex.ofReal_inj]
        exact hr
    have hfreq : ∃ᶠ z in 𝓝[≠] ((r₁ : ℂ))⁻¹, D z = 0 :=
      htend.frequently (hD0.filter_mono nhdsWithin_le_nhds).frequently
    have hzero := hD.eqOn_zero_of_preconnected_of_frequently_eq_zero
      (convex_ball _ _).isPreconnected (hU hr₁U).2.1 hfreq
    refine ⟨hr₀, ?_⟩
    filter_upwards [hUo.mem_nhds hr₀U] with r hr
    exact (hU hr).1.2 (hzero (hU hr).2.1)
  exact fun r hr => (hsub hr).2.self_of_nhds

/-- Germs of fibre periods are analytic off the exceptional set. -/
theorem analyticAt_of_afib {𝔇 : CubeDatum} {E : Set ℂ} (hB : BranchSys Eᶜ 𝔇.Afib) {s : ℂ}
    (hs : s ∉ E) {f : ℂ → ℂ} (hf : 𝔇.Afib s f) : AnalyticAt ℂ f s := by
  obtain ⟨r, hr, hloc⟩ := hB.loc s hs
  obtain ⟨f', hf', hff', -⟩ := hloc s (mem_ball_self hr) f hf
  exact (hf' s (mem_ball_self hr)).congr hff'

variable (𝔇 : CubeDatum)

/-- The semialgebraic period of a pushed chain, as a finite sum. -/
theorem perVc_push_enum (f : (Fin 𝔇.N → ℂ) → (Fin 𝔇.N → ℂ)) (Z : Chain 𝔇.q 𝔇.N) :
    perVc 𝔇 (TrivChains.push f Z) = ∑ j : Fin Z.support.card,
      (Z (Z.support.equivFin.symm j) : ℂ) *
        ∫ x in Vc, resDens 𝔇 (f ∘ (Z.support.equivFin.symm j : Cub 𝔇.q 𝔇.N)) x := by
  classical
  unfold perVc
  simp only [TrivChains.push, Finsupp.mapDomain.addMonoidHom_apply]
  rw [Finsupp.sum_mapDomain_index (by simp) (by intro c m n; push_cast; ring), Finsupp.sum,
    ← Finset.sum_coe_sort Z.support]
  exact Fintype.sum_equiv Z.support.equivFin _ _ fun c => by simp

variable {𝔇}

/-- The transported period is the period of the pushed fibre cycle. -/
theorem trPer_eq_fibPerC {s₀ : ℂ} {ρ : ℝ} {K : Set (Fin 𝔇.N → ℂ)} (I : Iso 𝔇 s₀ ρ K)
    (hρ : 0 < ρ) (Φ : 𝔇.FibFam s₀) (hK : ∀ j, ∀ x ∈ cube 𝔇.q, Φ.Ψ j s₀ x ∈ K) {u : ℂ}
    (hu : u ∈ ball s₀ ρ)
    (hg : ∀ j, ∀ x ∈ cube 𝔇.q, gradSq 𝔇 (I.φ u (Φ.Ψ j s₀ x)) ≠ 0) :
    FibLoc.trPer I Φ u = fibPerC 𝔇 (TrivChains.push (I.φ u) (Φ.cyc s₀)) := by
  have hs : s₀ ∈ ball s₀ ρ := mem_ball_self hρ
  have hu' : u ∈ ball s₀ ρ := hu
  rw [← FibLoc.fibPer_trFam I Φ hs hK u hu']
  have h := (fibPer_eq_fibPerC 𝔇 (FibLoc.trFam I Φ hs hK u hu')).self_of_nhds
  have hΨ : ∀ j, (FibLoc.trFam I Φ hs hK u hu').Ψ j u = I.φ u ∘ Φ.Ψ j s₀ := fun j => by
    funext x
    show I.φ (u - s₀ + s₀) (Φ.Ψ j s₀ x) = _
    rw [sub_add_cancel]; rfl
  rw [h fun j x hx => by rw [hΨ j]; exact hg j x hx]
  rw [CubeDatum.FibFam.cyc, CubeDatum.FibFam.cyc, FibLoc.push_chain]
  congr 1
  exact Finset.sum_congr rfl fun j _ => by rw [hΨ j]; rfl

end SemialgMoments.ArithVar.VarN.RayTop
