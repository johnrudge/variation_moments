module

public import SemialgMoments.Families.LatticeRed
public import SemialgMoments.Families.ThmDLat

/-!
# Lemma lattice from finiteness of fibre periods

`latticeHyp_of_fibPer : FibPerFinHyp → LatticeHyp`. Here `FibPerFinHyp` says that for each
cube datum the fibre periods `∫_Φ ω_s` over smooth relative `q`-cycles `Φ` of `(F_s, F_s ∩ D)`
span a finite dimensional `ℚ`-space, for all `s` outside a countable set. This is the
topological input of Lemma lattice: `H_q(F_s, F_s ∩ D; ℤ)` is finitely generated, and the
period of a relative cycle only depends on its class (Stokes).

`pres_branch_tA` is `pres_branch` with the branch system made explicit.
-/

@[expose] public section
noncomputable section

open Filter Topology Set Metric unitInterval Complex MeasureTheory Problem26 MvPolynomial
open OAI.NumberTheory.Transcendence
open SemialgMoments.ArithVar SemialgMoments.ArithVar.VarN SemialgMoments.Monodromy
open SemialgMoments.ThmE.Analytic

namespace SemialgMoments.MG

/-- **Finiteness of fibre periods.** -/
def FibPerFinHyp : Prop :=
  ∀ 𝔇 : CubeDatum, ∃ E : Set ℂ, E.Countable ∧ ∀ s ∉ E,
    FiniteDimensional ℚ (Submodule.span ℚ (range fun Φ : 𝔇.FibFam s => 𝔇.fibPer Φ s))

/-- `pres_branch`, with the branch system `tA 𝔇'` made explicit. -/
theorem pres_branch_tA {n : ℕ} {M : ℕ → ℂ} (hM : HasPres n M) :
    ∃ (S : Set ℂ) (J : ℕ) (𝔇' : Fin J → CubeDatum), S.Finite ∧ (0 : ℂ) ∈ S ∧
      (∀ p ∈ S, IsAlgebraic ℚ p) ∧
      BranchSys Sᶜ (fun s f => tA 𝔇' s fun z => 2 * Real.pi * Complex.I * f z) ∧
      ∀ᶠ t in 𝓝[≠] (0 : ℂ),
        tA 𝔇' t fun z => 2 * Real.pi * Complex.I * ∑' m, M m * z ^ m := by
  obtain ⟨J, 𝔇, K, c, u, hc, hu, hq, halg, hser⟩ := LiftProof.liftHypQ n M hM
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
  have h𝔇'a : ∀ i, (𝔇' i).Alg := fun i => by
    induction i using Fin.addCases with
    | left k => rw [h𝔇', Fin.append_left]; exact ratDatum_alg (hc k) (hu k) _ _
    | right j => rw [h𝔇', Fin.append_right]; exact CubeDatum.susp_alg _ (halg j) _ _
  have hL := fun i => fibLocSysHyp_alg (𝔇' i) (h𝔇'a i)
  choose E₁ hE₁ hEa hB using hL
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
  refine ⟨Ωᶜ, K + J, 𝔇', hfin, ?_, ?_, by rw [compl_compl]; exact hBB, ?_⟩
  · simp [hΩ]
  · intro p hp
    simp only [hΩ, mem_compl_iff, mem_ofPred_eq, not_and_or, not_not, not_forall] at hp
    rcases hp with h | ⟨i, h⟩
    · rw [h]; exact isAlgebraic_zero
    · have := (hEa i _ h).inv
      rwa [inv_inv] at this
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

/-! ### Continuation into the logarithmic coordinate of a chart -/

/-- Branch values are fibre periods. -/
theorem ptFin_of_fibPer (hF : FibPerFinHyp) {n : ℕ} {M : ℕ → ℂ} (hM : HasPres n M) :
    LatticeRed.PtFinBranch M := by
  obtain ⟨S, J, 𝔇', hS, -, -, hB, hseed⟩ := pres_branch_tA hM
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

/-- **Lemma lattice, reduced to the finiteness of fibre periods.** -/
theorem latticeHyp_of_fibPer (hF : FibPerFinHyp) : LatticeHyp :=
  LatticeRed.latticeHyp_of_ptFin fun _ _ hM => ptFin_of_fibPer hF hM

/-- The analytic input of Theorem E from the finiteness of fibre periods. -/
theorem inputHyp_of_fibPer (hF : FibPerFinHyp) : InputHyp :=
  inputHyp_of_lattice (latticeHyp_of_fibPer hF)

end SemialgMoments.MG

namespace SemialgMoments.ThmE.Analytic

open SemialgMoments.MG SemialgMoments.DiffWr

variable {S : Set ℂ} (hS : S.Finite) {τ : ℝ}

local notation "FNτ" => FN (t₀ := (τ : ℂ)) hS
local notation "NRτ" => NR (τ : ℂ) hS
local notation "ιN" => algebraMap (NR (τ : ℂ) hS) (FN (t₀ := (τ : ℂ)) hS)

/-- **Lemma lattice** (ℚ-finiteness of the orbit) from `FibPerFinHyp`, for any germ of the
generating function of a presentation. -/
theorem orbit_fd_of_fibPer (hF : FibPerFinHyp) (hτ0 : 0 < τ) (hray : RayFree S τ) {n : ℕ}
    {M : ℕ → ℂ} (hM : HasPres n M) {ρ : ℝ} (hτρ : τ < ρ)
    (hg : PSEval.AbsConv (PowerSeries.mk M) ρ) (x : NRτ)
    (hx : rep (x : O S (τ : ℂ)) =ᶠ[𝓝 (τ : ℂ)] PSEval.eval (PowerSeries.mk M)) :
    FiniteDimensional ℚ (Submodule.span ℚ (Set.range fun γ : Γ S (τ : ℂ) => γ • ιN x)) :=
  LatticeRed.lattice_of_ptFin' hS (hray τ hτ0 le_rfl)
    (by rw [Complex.norm_real, Real.norm_of_nonneg hτ0.le]; exact hτρ) hg x hx
    (ptFin_of_fibPer hF hM)

/-- **Theorem D** from `FibPerFinHyp`. -/
theorem thmD_fib (hF : FibPerFinHyp) (h0S : (0 : ℂ) ∈ S) (hτ0 : 0 < τ) (hray : RayFree S τ)
    {q : ℕ} {M : ℕ → ℂ} (hM : HasPres (q + 1) M) (halg : ∀ m, M m ∈ KZ.Qbar)
    (hM0 : ∃ m, M m ≠ 0) {ρ : ℝ} (hτρ : τ < ρ) (hg : PSEval.AbsConv (PowerSeries.mk M) ρ)
    (x : NRτ) (hx : rep (x : O S (τ : ℂ)) =ᶠ[𝓝 (τ : ℂ)] PSEval.eval (PowerSeries.mk M))
    (V : Submodule ℂ FNτ)
    (hspan : V = Submodule.span ℂ (Set.range fun γ : Γ S (τ : ℂ) => γ • ιN x)) :
    Submodule.span ℂ (Set.range fun γ : Γ S (τ : ℂ) => γ • ιN x - ιN x) ≠ V ∧
      ∀ U : Submodule ℂ FNτ, DiffWr.Inv (Γ := Γ S (τ : ℂ)) V U → U ≠ V →
        U ≤ Submodule.span ℂ (Set.range fun γ : Γ S (τ : ℂ) => γ • ιN x - ιN x) :=
  thmD_fd hS h0S hτ0 hray hM halg hM0 hτρ hg x hx V hspan
    (orbit_fd_of_fibPer hS hF hτ0 hray hM hτρ hg x hx)

/-- **Corollary reducible** from `FibPerFinHyp`. -/
theorem cor_reducible_fib (hF : FibPerFinHyp) (h0S : (0 : ℂ) ∈ S) (hτ0 : 0 < τ)
    (hray : RayFree S τ) {q : ℕ} {M : ℕ → ℂ} (hM : HasPres (q + 1) M)
    (halg : ∀ m, M m ∈ KZ.Qbar) {ρ : ℝ} (hτρ : τ < ρ)
    (hg : PSEval.AbsConv (PowerSeries.mk M) ρ) (x : NRτ)
    (hx : rep (x : O S (τ : ℂ)) =ᶠ[𝓝 (τ : ℂ)] PSEval.eval (PowerSeries.mk M))
    (V : Submodule ℂ FNτ)
    (hspan : V = Submodule.span ℂ (Set.range fun γ : Γ S (τ : ℂ) => γ • ιN x))
    (hcr : ∀ U : Submodule ℂ FNτ, DiffWr.Inv (Γ := Γ S (τ : ℂ)) V U →
      ∃ C : Submodule ℂ FNτ, DiffWr.Inv (Γ := Γ S (τ : ℂ)) V C ∧ U ⊓ C = ⊥ ∧ U ⊔ C = V) :
    ιN x ∈ Set.range (ψ hS (τ := τ)) :=
  cor_reducible_fd hS h0S hτ0 hray hM halg hτρ hg x hx V hspan
    (orbit_fd_of_fibPer hS hF hτ0 hray hM hτρ hg x hx) hcr

end SemialgMoments.ThmE.Analytic
