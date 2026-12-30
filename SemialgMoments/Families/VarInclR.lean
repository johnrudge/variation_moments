module

public import SemialgMoments.Families.TubeFinal
public import SemialgMoments.Families.LiftQR

/-!
# The variation inclusion over `ℝ`

`varInclusionR`: for a presentation over `ℝ` of dimension at most `n` (`HasPresR n M`), every
difference of two branches of the moment series is in `2πi ℐ_{n-1}` over the parameters `ℝ`
(`InTwoPiIK univ n`).

* `rayFibHypK_univ`: the transport lemma for one fibre period, for every cube datum.
* `varInclusion_of_dataK`: `varInclusion_of_hyps` for explicit cube data, over `k`.
-/

@[expose] public section
noncomputable section

open Filter Topology Metric Set MeasureTheory Problem26

namespace SemialgMoments.ArithVar.VarN

open CubeDatum

/-- **The transport lemma for every cube datum**, over `ℝ`. -/
theorem rayFibHypK_univ (𝔇 : CubeDatum) : RayFibHypK Set.univ 𝔇 :=
  rayFibHyp_of_cube' (kp := Set.univ) (RayTop.rayCubeHyp_of_compS 𝔇
    (RayTop.chainCompHypS_of_core 𝔇 (RayTop.coreHyp 𝔇) (RayTop.triHypS 𝔇)))

theorem varInclusion_of_dataK {k : Set ℝ} {n J : ℕ} {M : ℕ → ℂ} (𝔇 : Fin J → CubeDatum)
    (Pn Pd : Polynomial ℂ) (hPd : Pd ≠ 0) (hdim : ∀ j, (𝔇 j).q + 1 ≤ n)
    (hser : ∀ᶠ t in 𝓝[≠] (0 : ℂ), ∑' m, M m * t ^ m =
        Pn.eval t / Pd.eval t + ∑ j, t⁻¹ * (𝔇 j).per (𝔇 j).σc t⁻¹)
    (hLoc : ∀ j, LocSysHyp (𝔇 j)) (hLer : ∀ j, LerayHyp (𝔇 j))
    (hT : ∃ E : Set ℂ, E.Finite ∧ ∀ (x₁ : ℝ) (g : ℂ → ℂ) (a : Fin J → ℂ → ℂ), 0 < x₁ →
      ((x₁ : ℂ)⁻¹ ∉ E) → (∀ j, (𝔇 j).Afib (x₁ : ℂ)⁻¹ (a j)) →
      g =ᶠ[𝓝 (x₁ : ℂ)] (fun z => ∑ j, z⁻¹ * a j z⁻¹) →
      (∀ x : ℝ, 0 < x → x ≤ x₁ → AnalyticAt ℂ g x) → InTwoPiIK k n fun r => g r)
    {Δ : ℝ → ℂ} (hV : VarOf M Δ) : InTwoPiIK k n Δ := by
  have hLoc' := hLoc
  have hLer' := hLer
  choose E₁ hE₁ hB using hLoc'
  choose E₂ hE₂ hLe using hLer'
  obtain ⟨ET, hET, hTr⟩ := hT
  set R : ℂ → ℂ := fun z => Pn.eval z / Pd.eval z with hRdef
  set Ω : Set ℂ := {t | t ≠ 0 ∧ Pd.eval t ≠ 0 ∧ t⁻¹ ∉ ET ∧ ∀ j, t⁻¹ ∉ E₁ j ∪ E₂ j} with hΩ
  have hroots : {t : ℂ | Pd.eval t = 0}.Finite := Polynomial.finite_setOfPred_isRoot hPd
  have hinvfin : ∀ S : Set ℂ, S.Finite → {t : ℂ | t⁻¹ ∈ S}.Finite := fun S hS => by
    refine (hS.image fun w => w⁻¹).subset fun t ht => ⟨t⁻¹, ht, inv_inv t⟩
  have hfin : Ωᶜ.Finite := by
    refine ((((finite_singleton (0 : ℂ)).union hroots).union (hinvfin ET hET)).union
      (finite_iUnion fun j => hinvfin _ ((hE₁ j).union (hE₂ j)))).subset ?_
    intro t ht
    simp only [hΩ, mem_compl_iff, mem_ofPred_eq, not_and_or, not_not, not_forall] at ht
    rcases ht with h | h | h | ⟨j, h⟩
    · exact Or.inl (Or.inl (Or.inl h))
    · exact Or.inl (Or.inl (Or.inr h))
    · exact Or.inl (Or.inr h)
    · exact Or.inr (mem_iUnion.2 ⟨j, h⟩)
  have hΩo : IsOpen Ω := by
    have : Ω = (Ωᶜ)ᶜ := (compl_compl Ω).symm
    rw [this]; exact hfin.isClosed.isOpen_compl
  have hR : ∀ z, z ∈ Ω → AnalyticAt ℂ R z := fun z hz =>
    (Polynomial.differentiable Pn).analyticAt z |>.div
      ((Polynomial.differentiable Pd).analyticAt z) hz.2.1
  have hBt : BranchSys Ω (tB 𝔇 R) :=
    tB_branchSys (E := fun j => E₁ j ∪ E₂ j)
      (fun j => (hB j).mono (compl_subset_compl.2 subset_union_left)) hR hΩo
      fun t ht => ⟨ht.1, ht.2.2.2⟩
  -- the seed
  have hfar := fun j => bper_σc_far (𝔇 j)
  choose K hK using hfar
  have hseed : ∀ᶠ t in 𝓝[≠] (0 : ℂ), tB 𝔇 R t fun t => ∑' m, M m * t ^ m := by
    set K' : ℝ := ∑ j, |K j| + 1 with hK'
    have hK'p : 0 < K' := by positivity
    have hKj : ∀ j, K j < K' := fun j => by
      have : |K j| ≤ ∑ j, |K j| :=
        Finset.single_le_sum (f := fun j => |K j|) (fun j _ => abs_nonneg _) (Finset.mem_univ j)
      linarith [le_abs_self (K j)]
    have hsmall : ∀ᶠ t in 𝓝[≠] (0 : ℂ), ‖t‖ < K'⁻¹ := nhdsWithin_le_nhds
      (continuous_norm.continuousAt.eventually_lt continuousAt_const (by simpa using hK'p))
    filter_upwards [eventually_nhdsNE_germ hser, hsmall, self_mem_nhdsWithin] with t ht hts ht0
    refine ⟨fun j => (𝔇 j).per (𝔇 j).σc, fun j => hK j _ ?_, ht⟩
    have ht0' : t ≠ 0 := ht0
    have hnt : 0 < ‖t‖ := norm_pos_iff.2 ht0'
    rw [norm_inv]
    calc K j < K' := hKj j
      _ = (K'⁻¹)⁻¹ := (inv_inv K').symm
      _ < ‖t‖⁻¹ := (inv_lt_inv₀ (inv_pos.2 hK'p) hnt).2 hts
  -- the comparison of two branches
  have hdiff : ∀ s ∈ Ω, ∀ f g : ℂ → ℂ, tB 𝔇 R s f → tB 𝔇 R s g → tA 𝔇 s fun z => f z - g z :=
    fun s hs f g hf hg => tB_diff (E := fun j => E₁ j ∪ E₂ j)
      (fun j s' hs' => hLe j s' fun h => hs' (Or.inr h)) hs.1 hs.2.2.2 hf hg
  have hAc : ∀ {s : ℂ} {g g' : ℂ → ℂ}, tA 𝔇 s g → g =ᶠ[𝓝 s] g' → tA 𝔇 s g' := by
    rintro s g g' ⟨a, ha, hg⟩ he
    exact ⟨a, ha, he.symm.trans hg⟩
  -- the ray
  have hray : ∀ (g : ℂ → ℂ) (x₁ : ℝ), 0 < x₁ → (x₁ : ℂ) ∈ Ω → tA 𝔇 (x₁ : ℂ) g →
      (∀ x : ℝ, 0 < x → x ≤ x₁ → AnalyticAt ℂ g x) → InTwoPiIK k n fun r => g r := by
    rintro g x₁ hx₁ hxΩ ⟨a, ha, hg⟩ han
    exact hTr x₁ g a hx₁ hxΩ.2.2.1 ha hg han
  exact inTwoPiIK_of_branchSys hV hfin hBt hseed hAc hdiff hray


/-- A finite sum `Σ c_k / (1 - u_k t)` is a rational function regular at `0`. -/
theorem rat_sum {ι : Type*} (s : Finset ι) (c u : ι → ℂ) :
    ∃ Pn Pd : Polynomial ℂ, Pd.eval 0 ≠ 0 ∧ ∀ᶠ t in 𝓝 (0 : ℂ),
      ∑ i ∈ s, c i / (1 - u i * t) = Pn.eval t / Pd.eval t := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, 1, by simp, Eventually.of_forall fun t => by simp⟩
  | insert a s ha ih =>
    obtain ⟨Pn, Pd, h0, hev⟩ := ih
    set D : Polynomial ℂ := 1 - Polynomial.C (u a) * Polynomial.X with hD
    have hD0 : D.eval 0 ≠ 0 := by simp [hD]
    refine ⟨Polynomial.C (c a) * Pd + Pn * D, D * Pd, by simp [hD0, h0], ?_⟩
    have h1 : ∀ᶠ t in 𝓝 (0 : ℂ), Pd.eval t ≠ 0 :=
      (Polynomial.continuous Pd).continuousAt.eventually_ne h0
    have h2 : ∀ᶠ t in 𝓝 (0 : ℂ), D.eval t ≠ 0 :=
      (Polynomial.continuous D).continuousAt.eventually_ne hD0
    filter_upwards [hev, h1, h2] with t ht h1 h2
    have hDt : D.eval t = 1 - u a * t := by simp [hD]
    rw [Finset.sum_insert ha, ht]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
    rw [hDt] at h2 ⊢
    field_simp

/-- **The variation inclusion over `ℝ`.** -/
theorem varInclusionR {n : ℕ} {M : ℕ → ℂ} (hM : HasPresR n M) {Δ : ℝ → ℂ} (hV : VarOf M Δ) :
    InTwoPiIK Set.univ n Δ := by
  obtain ⟨J, 𝔇, K, c, u, hdim, hser⟩ := LiftProof.liftHypR n M hM
  obtain ⟨Pn, Pd, h0, hrat⟩ := rat_sum Finset.univ c u
  refine varInclusion_of_dataK 𝔇 Pn Pd (fun h => h0 (by simp [h])) hdim ?_
    (fun j => TrivHyp.locSysHyp_of_locTriv (WKOS.locTrivHyp (𝔇 j)))
    (fun j => lerayHyp_of_tubeHypAtW (TubeOps.tubeHypAtW (𝔇 j)))
    (transport_of_fibK 𝔇 hdim (fun j => fibLocSysHyp_of_locTriv (WKOS.locTrivHyp (𝔇 j)))
      fun j => rayFibHypK_univ (𝔇 j)) hV
  filter_upwards [hser, hrat.filter_mono nhdsWithin_le_nhds] with t h1 h2
  rw [h1, h2]

end SemialgMoments.ArithVar.VarN
