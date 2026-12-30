module

public import SemialgMoments.Families.MG1R
public import SemialgMoments.Families.AtomAlg

/-!
# The data of Lemma complexdata over `ℝ`

* `MG.fibPerFin`: the fibre periods of every cube datum span finite dimensional `ℚ`-spaces
  outside a countable set.
* `MG.ptFin_of_fibPerR`, `MG.mk_mem_CR_R`: Lemma lattice and Lemma mg(1) inputs for presentations
  over `ℝ`.
* **`atomData_presR`**: the generating function of a presentation over `ℝ` has the data of Lemma
  complexdata.
-/

@[expose] public section
noncomputable section

open Filter Topology Set Metric unitInterval Complex MeasureTheory Problem26 MvPolynomial
open OAI.NumberTheory.Transcendence
open scoped PowerSeries
open SemialgMoments.ArithVar SemialgMoments.ArithVar.VarN SemialgMoments.Monodromy
open SemialgMoments.ThmE.Analytic SemialgMoments.PSEval SemialgMoments.ThmE.Concrete

namespace SemialgMoments.MG

/-- **Finiteness of fibre periods**, for every cube datum. -/
theorem fibPerFin : FibPerFinHyp :=
  fibPerFin_of_CF (fun 𝔇 => RayTop.triGenHyp 𝔇)
    (fun 𝔇 => ⟨∅, countable_empty, fun s _ => RayTop.finCF 𝔇 s⟩)

theorem pres_branch_tAR {n : ℕ} {M : ℕ → ℂ} (hM : HasPresR n M) :
    ∃ (S : Set ℂ) (J : ℕ) (𝔇' : Fin J → CubeDatum), S.Finite ∧ (0 : ℂ) ∈ S ∧
      BranchSys Sᶜ (fun s f => tA 𝔇' s fun z => 2 * Real.pi * Complex.I * f z) ∧
      ∀ᶠ t in 𝓝[≠] (0 : ℂ),
        tA 𝔇' t fun z => 2 * Real.pi * Complex.I * ∑' m, M m * z ^ m := by
  obtain ⟨J, 𝔇, K, c, u, hq, hser⟩ := LiftProof.liftHypR n M hM
  have hbd : ∀ j, ∃ c₀ : ℕ, ∀ x ∈ cube ((𝔇 j).q + 1),
      ‖eval ((𝔇 j).σ x) (𝔇 j).U‖ + 1 ≤ c₀ := fun j => by
    obtain ⟨R, hR⟩ := (isCompact_Icc (a := (0 : Fin ((𝔇 j).q + 1) → ℝ)) (b := 1)).exists_bound_of_continuousOn
      ((contDiff_evalR (𝔇 j).U).continuous.comp (𝔇 j).σ_smooth.continuous).continuousOn
    refine ⟨⌈R⌉₊ + 1, fun x hx => ?_⟩
    have h1 : ‖eval ((𝔇 j).σ x) (𝔇 j).U‖ ≤ R := hR x hx
    push_cast
    linarith [Nat.le_ceil R]
  choose cs hcs using hbd
  have hbu : ∀ k, ∃ c₀ : ℕ, ‖u k‖ + 1 ≤ c₀ := fun k =>
    ⟨⌈‖u k‖⌉₊ + 1, by push_cast; linarith [Nat.le_ceil ‖u k‖]⟩
  choose cu hcu using hbu
  set 𝔇' : Fin (K + J) → CubeDatum := Fin.append
    (fun k => ratDatum (c k) (u k) (cu k) (hcu k))
    (fun j => CubeDatum.susp (𝔇 j) (cs j) (hcs j)) with h𝔇'
  have hL := fun i => fibLocSys (𝔇' i)
  choose E₁ hE₁ hB using hL
  set Ω : Set ℂ := {t | t ≠ 0 ∧ ∀ i, t⁻¹ ∉ E₁ i} with hΩ
  have hinvfin : ∀ S : Set ℂ, S.Finite → {t : ℂ | t⁻¹ ∈ S}.Finite := fun S hS =>
    (hS.image fun w => w⁻¹).subset fun t ht => ⟨t⁻¹, ht, inv_inv t⟩
  have hfin : Ωᶜ.Finite := by
    refine ((finite_singleton (0 : ℂ)).union
      (finite_iUnion fun i => hinvfin _ (hE₁ i))).subset ?_
    intro t ht
    simp only [hΩ, mem_compl_iff, mem_ofPred_eq, not_and_or, not_not, not_forall] at ht
    rcases ht with h | ⟨i, h⟩
    · exact Or.inl h
    · exact Or.inr (mem_iUnion.2 ⟨i, h⟩)
  have hΩo : IsOpen Ω := by
    have : Ω = (Ωᶜ)ᶜ := (compl_compl Ω).symm
    rw [this]; exact hfin.isClosed.isOpen_compl
  have hBt : BranchSys Ω (tA 𝔇') := tA_branchSys hB hΩo fun t ht => ⟨ht.1, ht.2⟩
  have h2pi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  have hBB : BranchSys Ω fun s f => tA 𝔇' s fun z => 2 * Real.pi * Complex.I * f z :=
    hBt.const_mul h2pi
  refine ⟨Ωᶜ, K + J, 𝔇', hfin, ?_, by rw [compl_compl]; exact hBB, ?_⟩
  · simp [hΩ]
  -- the seed
  set C : ℝ := ∑ j, (cs j : ℝ) + ∑ k, (cu k : ℝ) + 1 with hC
  have hCp : 0 < C := by positivity
  have hcsC : ∀ j, (cs j : ℝ) < C := fun j => by
    have h1 : (cs j : ℝ) ≤ ∑ j, (cs j : ℝ) :=
      Finset.single_le_sum (f := fun j => (cs j : ℝ)) (fun j _ => by positivity)
        (Finset.mem_univ j)
    have h2 : (0 : ℝ) ≤ ∑ k, (cu k : ℝ) := Finset.sum_nonneg fun k _ => by positivity
    linarith
  have hcuC : ∀ k, (cu k : ℝ) < C := fun k => by
    have h1 : (cu k : ℝ) ≤ ∑ k, (cu k : ℝ) :=
      Finset.single_le_sum (f := fun k => (cu k : ℝ)) (fun k _ => by positivity)
        (Finset.mem_univ k)
    have h2 : (0 : ℝ) ≤ ∑ j, (cs j : ℝ) := Finset.sum_nonneg fun j _ => by positivity
    linarith
  have hsmall : ∀ᶠ t in 𝓝[≠] (0 : ℂ), ‖t‖ < C⁻¹ := nhdsWithin_le_nhds
    (continuous_norm.continuousAt.eventually_lt continuousAt_const (by simpa using hCp))
  filter_upwards [eventually_nhdsNE_germ hser, hsmall, self_mem_nhdsWithin] with t ht hts ht0
  have ht0' : t ≠ 0 := ht0
  have hbig : C < ‖t⁻¹‖ := by
    have hnt : 0 < ‖t‖ := norm_pos_iff.2 ht0'
    rw [norm_inv]
    calc C = (C⁻¹)⁻¹ := (inv_inv C).symm
      _ < ‖t‖⁻¹ := (inv_lt_inv₀ (inv_pos.2 hCp) hnt).2 hts
  refine ⟨Fin.append (fun k s => 2 * Real.pi * Complex.I * (c k / (s - u k)))
    (fun j s => 2 * Real.pi * Complex.I * (𝔇 j).per (𝔇 j).σc s), fun i => ?_, ?_⟩
  · induction i using Fin.addCases with
    | left k =>
      simp only [h𝔇', Fin.append_left]
      refine ratDatum_afib fun h => ?_
      have := hcu k
      rw [h] at hbig
      linarith [hcuC k]
    | right j =>
      simp only [h𝔇', Fin.append_right]
      refine CubeDatum.susp_afib _ _ fun x hx h => ?_
      have := hcs j x hx
      rw [← h] at this
      linarith [hcsC j]
  · filter_upwards [ht, continuousAt_id.eventually_ne ht0'] with z hz hz0
    have hz0' : z ≠ 0 := hz0
    rw [hz, Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right, mul_add, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [rat_term hz0']; ring
    · exact Finset.sum_congr rfl fun j _ => by ring

theorem ptFin_of_fibPerR (hF : FibPerFinHyp) {n : ℕ} {M : ℕ → ℂ} (hM : HasPresR n M) :
    LatticeRed.PtFinBranch M := by
  obtain ⟨S, J, 𝔇', hS, -, hB, hseed⟩ := pres_branch_tAR hM
  choose E hE hfin using fun j => hF (𝔇' j)
  refine ⟨S, _, hS, hB, hseed, {0} ∪ ⋃ j, (fun w => w⁻¹) '' E j,
    (countable_singleton 0).union (countable_iUnion fun j => (hE j).image _), fun t ht => ?_⟩
  have ht0 : t ≠ 0 := fun h => ht (Or.inl h)
  have htE : ∀ j, t⁻¹ ∉ E j := fun j h => ht (Or.inr (mem_iUnion.2 ⟨j, t⁻¹, h, inv_inv t⟩))
  set V : Fin J → Submodule ℚ ℂ := fun j =>
    Submodule.span ℚ (range fun Φ : (𝔇' j).FibFam t⁻¹ => (𝔇' j).fibPer Φ t⁻¹) with hV
  haveI : ∀ j, FiniteDimensional ℚ (V j) := fun j => hfin j t⁻¹ (htE j)
  set W : Submodule ℚ ℂ := (⨆ j, V j).map (LinearMap.mulLeft ℚ t⁻¹) with hW
  refine Submodule.finiteDimensional_of_le (S₂ := W) (Submodule.span_le.2 ?_)
  rintro _ ⟨f, ⟨a, ha, hfa⟩, rfl⟩
  choose Φ hΦ using ha
  have h1 := hfa.eq_of_nhds
  have h2 : ∀ j, a j t⁻¹ = 2 * Real.pi * Complex.I * (𝔇' j).fibPer (Φ j) t⁻¹ :=
    fun j => (hΦ j).eq_of_nhds
  simp only [h2] at h1
  have h2pi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  have hft : f t = t⁻¹ * ∑ j, (𝔇' j).fibPer (Φ j) t⁻¹ := by
    apply mul_left_cancel₀ h2pi
    rw [h1, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [SetLike.mem_coe, hft]
  refine Submodule.mem_map_of_mem (f := LinearMap.mulLeft ℚ t⁻¹) ?_
  exact Submodule.sum_mem _ fun j _ =>
    Submodule.mem_iSup_of_mem j (Submodule.subset_span ⟨Φ j, rfl⟩)

theorem mk_mem_CR_R {n : ℕ} {M : ℕ → ℂ} (hM : HasPresR n M) :
    ∃ (S : Set ℂ) (hS : S.Finite) (ρ₀ : ℝ), (0 : ℂ) ∈ S ∧
      0 < ρ₀ ∧ ∀ t₀ : ℂ, t₀ ≠ 0 → ‖t₀‖ < ρ₀ → t₀ ∉ S ∧
        ∀ (ρ : ℝ) (hρ : ‖t₀‖ < ρ), ρ < ρ₀ → PowerSeries.mk M ∈ CR t₀ hS ρ hρ := by
  obtain ⟨S, hS, ρ₀, h0, hρ₀, hG, hN⟩ := mg1R hM
  refine ⟨S, hS, ρ₀, h0, hρ₀, fun t₀ ht₀ ht₀ρ => ?_⟩
  obtain ⟨hnS, φ, hφ⟩ := hN t₀ ht₀ ht₀ρ
  refine ⟨hnS, fun ρ hρ hρρ₀ => ⟨absConv_of_hasSum ((norm_nonneg _).trans hρ.le) hρρ₀ hG, φ, ?_⟩⟩
  refine hφ.trans (Eventually.of_forall fun t => ?_)
  exact (eval_mk M t).symm

end SemialgMoments.MG

namespace SemialgMoments.ThmE.Analytic

/-- **Presentation series have the data of Lemma complexdata.** -/
theorem atomData_presR {n : ℕ} {M : ℕ → ℂ} (hM : ArithVar.HasPresR n M) :
    AtomData (PowerSeries.mk M) := by
  obtain ⟨S, hS, ρ₀, h0, hρ₀, hN⟩ := MG.mk_mem_CR_R hM
  have hnorm : ∀ s : ℝ, 0 < s → ‖(s : ℂ)‖ = s := fun s hs => by
    rw [Complex.norm_real, Real.norm_of_nonneg hs.le]
  have hne : ∀ s : ℝ, 0 < s → (s : ℂ) ≠ 0 := fun s hs => by exact_mod_cast hs.ne'
  refine ⟨S, hS, ρ₀, hρ₀, fun s hs0 hs1 => (hN s (hne s hs0) (by rw [hnorm s hs0]; exact hs1)).1,
    fun t₀ h0' h1' => ?_⟩
  set ρ := (t₀ + ρ₀) / 2 with hρdef
  have hρ : ‖(t₀ : ℂ)‖ < ρ := by rw [hnorm t₀ h0', hρdef]; linarith
  have hρρ : ρ < ρ₀ := by rw [hρdef]; linarith
  have hmem := (hN t₀ (hne t₀ h0') (by rw [hnorm t₀ h0']; exact h1')).2 ρ hρ hρρ
  have hfd := LatticeRed.lattice_of_ptFin hS (hN t₀ (hne t₀ h0') (by rw [hnorm t₀ h0']; exact h1')).1
    hρ hmem (MG.ptFin_of_fibPerR MG.fibPerFin hM)
  obtain ⟨m, v, hx, hv⟩ := cSpan_of_fd hS _ hfd
  exact ⟨ρ, hρ, hmem, m, v, hx, hv⟩

end SemialgMoments.ThmE.Analytic

end
