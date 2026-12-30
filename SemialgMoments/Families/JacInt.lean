module

public import SemialgMoments.Families.Discrete
public import SemialgMoments.Families.IqOps
public import Mathlib.MeasureTheory.Function.Jacobian

/-!
# The Jacobian of a semialgebraic map is integrable

**`integrableOn_pJac`**: for `G : ℝ^q → ℝ^q` with semialgebraic components and bounded image of a
semialgebraic set `A`, the Jacobian determinant of partial derivatives `pJac G` is integrable on
`A`. The points of `A` where `G` is differentiable with invertible derivative are isolated in their
fibres, so the fibres are finite (`finite_of_isolated`), of bounded cardinality `B`
(`uniform_finite_pi`). Removing lexicographic minima of fibres `B` times splits that set into `B`
semialgebraic pieces on which `G` is injective, and on each piece the change of variables formula
bounds the integral by the measure of the (bounded) image.
-/

@[expose] public section
noncomputable section

open Set Filter Topology Metric MeasureTheory

namespace SemialgMoments.Families.OMin

open OAI.NumberTheory.Transcendence.Geo OAI.NumberTheory.Transcendence.Geo.SA

local notation "U" => (Set.univ : Set ℝ)

variable {q : ℕ}

/-- The Jacobian determinant of partial derivatives. -/
def pJac (G : (Fin q → ℝ) → (Fin q → ℝ)) (x : Fin q → ℝ) : ℝ :=
  Matrix.det (Matrix.of fun a j : Fin q => fderiv ℝ (fun x' => G x' a) x (Pi.single j 1))

theorem fderiv_component {G : (Fin q → ℝ) → (Fin q → ℝ)} {x : Fin q → ℝ}
    (hG : DifferentiableAt ℝ G x) (a : Fin q) (v : Fin q → ℝ) :
    fderiv ℝ (fun x' => G x' a) x v = fderiv ℝ G x v a := by
  have h := (hasFDerivAt_apply a (G x)).comp x hG.hasFDerivAt
  rw [show (fun x' => G x' a) = (fun y : Fin q → ℝ => y a) ∘ G from rfl, h.fderiv]
  rfl

theorem pJac_eq {G : (Fin q → ℝ) → (Fin q → ℝ)} {x : Fin q → ℝ} (hG : DifferentiableAt ℝ G x) :
    pJac G x = (fderiv ℝ G x).det := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix', pJac]
  congr 1
  ext a j
  rw [Matrix.of_apply, LinearMap.toMatrix'_apply, fderiv_component hG]
  rfl

theorem pJac_eq_zero {G : (Fin q → ℝ) → (Fin q → ℝ)} {x : Fin q → ℝ}
    (h : ¬ ∀ a, DifferentiableAt ℝ (fun x' => G x' a) x) : pJac G x = 0 := by
  push Not at h
  obtain ⟨a, ha⟩ := h
  exact Matrix.det_eq_zero_of_row_eq_zero a fun j => by
    simp [fderiv_zero_of_not_differentiableAt ha]

theorem measurable_pJac (G : (Fin q → ℝ) → (Fin q → ℝ)) : Measurable (pJac G) := by
  unfold pJac
  simp only [Matrix.det_apply, Matrix.of_apply, Units.smul_def, zsmul_eq_mul]
  exact Finset.measurable_sum _ fun σ _ => measurable_const.mul
    (Finset.measurable_prod _ fun i _ => measurable_fderiv_apply_const ℝ _ _)

theorem sa_pJac {G : (Fin q → ℝ) → (Fin q → ℝ)} (hG : ∀ a, SA U fun x => G x a) :
    SA U (pJac G) := by
  have hp : ∀ a j, SA U fun x => fderiv ℝ (fun x' => G x' a) x (Pi.single j 1) :=
    fun a j => sa_partial_k (hG a) j
  unfold pJac
  simp only [Matrix.det_apply, Matrix.of_apply, Units.smul_def, zsmul_eq_mul]
  sadef

theorem toLex_le_iff {x y : Fin q → ℝ} :
    toLex x ≤ toLex y ↔ x = y ∨ ∃ i, (∀ j, j < i → x j = y j) ∧ x i < y i := by
  rw [le_iff_eq_or_lt, toLex_inj]
  rfl

theorem sa_toLex_le : SA U fun p : (Fin q → ℝ) × (Fin q → ℝ) => toLex p.1 ≤ toLex p.2 := by
  simp only [toLex_le_iff]
  sadef

/-! ## Peeling lexicographic minima of fibres -/

variable (G : (Fin q → ℝ) → (Fin q → ℝ))

/-- The lexicographic minima of the fibres of `G` on `T`. -/
def lexStep (T : Set (Fin q → ℝ)) : Set (Fin q → ℝ) :=
  {x | x ∈ T ∧ ∀ x' ∈ T, G x' = G x → toLex x ≤ toLex x'}

/-- What remains after removing minima `m` times. -/
def remain (W : Set (Fin q → ℝ)) : ℕ → Set (Fin q → ℝ)
  | 0 => W
  | m + 1 => remain W m \ lexStep G (remain W m)

variable {G}

theorem injOn_lexStep (T : Set (Fin q → ℝ)) : InjOn G (lexStep G T) := by
  intro x hx y hy hxy
  exact toLex_inj.1 (le_antisymm (hx.2 y hy.1 hxy.symm) (hy.2 x hx.1 hxy))

theorem sa_remain {W : Set (Fin q → ℝ)} (hG : SA U G) (hW : SA U fun x => x ∈ W) :
    ∀ m, SA U fun x => x ∈ remain G W m
  | 0 => hW
  | m + 1 => by
    have ih := sa_remain hG hW m
    have hl := sa_toLex_le (q := q)
    show SA U fun x => x ∈ remain G W m ∧ ¬ (x ∈ remain G W m ∧
      ∀ x' ∈ remain G W m, G x' = G x → toLex x ≤ toLex x')
    sadef

theorem remain_antitone {W : Set (Fin q → ℝ)} : ∀ m, remain G W (m + 1) ⊆ remain G W m :=
  fun _ => Set.sdiff_subset

theorem remain_sub {W : Set (Fin q → ℝ)} : ∀ m, remain G W m ⊆ W
  | 0 => subset_rfl
  | m + 1 => (remain_antitone m).trans (remain_sub m)

theorem fibre_remain_ncard {W : Set (Fin q → ℝ)} {B : ℕ}
    (hfin : ∀ v, {x | x ∈ W ∧ G x = v}.Finite) (hB : ∀ v, {x | x ∈ W ∧ G x = v}.ncard ≤ B) :
    ∀ m v, {x | x ∈ remain G W m ∧ G x = v}.ncard ≤ B - m ∧
      {x | x ∈ remain G W m ∧ G x = v}.Finite
  | 0, v => ⟨by simp only [remain, Nat.sub_zero]; exact hB v, by simp only [remain]; exact hfin v⟩
  | m + 1, v => by
    obtain ⟨ih, hf⟩ := fibre_remain_ncard hfin hB m v
    set F := {x | x ∈ remain G W m ∧ G x = v} with hF
    have hsub : {x | x ∈ remain G W (m + 1) ∧ G x = v} ⊆ F := fun x hx =>
      ⟨remain_antitone m hx.1, hx.2⟩
    refine ⟨?_, hf.subset hsub⟩
    rcases F.eq_empty_or_nonempty with he | hne
    · have : {x | x ∈ remain G W (m + 1) ∧ G x = v} = ∅ := subset_empty_iff.1 (he ▸ hsub)
      rw [this, ncard_empty]
      exact Nat.zero_le _
    · obtain ⟨x₀, hx₀, hmin⟩ := exists_min_image F toLex hf hne
      have hsub' : {x | x ∈ remain G W (m + 1) ∧ G x = v} ⊆ F \ {x₀} := by
        intro x hx
        refine ⟨hsub hx, fun hxx => ?_⟩
        rw [mem_singleton_iff] at hxx
        subst hxx
        apply hx.1.2
        refine ⟨hx₀.1, fun x' hx' hG' => hmin x' ⟨hx', hG'.trans hx₀.2⟩⟩
      have h1 := ncard_le_ncard hsub' (hf.sdiff)
      rw [ncard_sdiff_singleton_of_mem hx₀] at h1
      have h2 : 0 < F.ncard := (ncard_pos hf).2 hne
      omega

theorem remain_eq_empty {W : Set (Fin q → ℝ)} {B : ℕ}
    (hfin : ∀ v, {x | x ∈ W ∧ G x = v}.Finite) (hB : ∀ v, {x | x ∈ W ∧ G x = v}.ncard ≤ B) :
    remain G W B = ∅ := by
  refine eq_empty_of_forall_notMem fun x hx => ?_
  obtain ⟨h1, h2⟩ := fibre_remain_ncard hfin hB B (G x)
  have : 0 < {y | y ∈ remain G W B ∧ G y = G x}.ncard := (ncard_pos h2).2 ⟨x, hx, rfl⟩
  omega

theorem mem_lexStep_of_mem {W : Set (Fin q → ℝ)} {x : Fin q → ℝ} :
    ∀ B, x ∈ W → x ∉ remain G W B → ∃ m < B, x ∈ lexStep G (remain G W m)
  | 0, hx, hn => absurd hx hn
  | B + 1, hx, hn => by
    by_cases h : x ∈ remain G W B
    · refine ⟨B, Nat.lt_succ_self B, ?_⟩
      by_contra hl
      exact hn ⟨h, hl⟩
    · obtain ⟨m, hm, hl⟩ := mem_lexStep_of_mem B hx h
      exact ⟨m, Nat.lt_succ_of_lt hm, hl⟩

/-! ## Integrability -/

/-- **The Jacobian of a semialgebraic map is integrable on a set with bounded image.** -/
theorem integrableOn_pJac (hG : ∀ a, SA U fun x => G x a) {A : Set (Fin q → ℝ)}
    (hA : SA U fun x => x ∈ A) (hb : Bornology.IsBounded (G '' A)) :
    IntegrableOn (pJac G) A := by
  have hGs : SA U G := SA.pi hG
  set W : Set (Fin q → ℝ) := {x | x ∈ A ∧ (∀ a, DifferentiableAt ℝ (fun x' => G x' a) x) ∧
    pJac G x ≠ 0} with hWdef
  have hdiff : ∀ a, SA U fun x => DifferentiableAt ℝ (fun x' => G x' a) x :=
    fun a => sa_diffAt_k (hG a)
  have hJ := sa_pJac hG
  have hWsa : SA U fun x => x ∈ W := by simp only [hWdef, Set.mem_ofPred_eq]; sadef
  have hGd : ∀ x ∈ W, DifferentiableAt ℝ G x := fun x hx => differentiableAt_pi.2 hx.2.1
  -- fibres are finite
  have hfin : ∀ v, {x | x ∈ W ∧ G x = v}.Finite := fun v => by
    refine finite_of_isolated (by sadef) fun x hx => ?_
    have hdet : (fderiv ℝ G x).det ≠ 0 := by rw [← pJac_eq (hGd x hx.1)]; exact hx.1.2.2
    set e := ((fderiv ℝ G x : (Fin q → ℝ) →ₗ[ℝ] (Fin q → ℝ)).equivOfDetNeZero
      hdet).toContinuousLinearEquiv
    have hne := (hGd x hx.1).hasFDerivAt.eventually_ne (f' := fderiv ℝ G x) (c := G x)
      ⟨_, e.antilipschitz⟩
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 hne)
    refine ⟨ε, hε, fun y hy hd => ?_⟩
    by_contra hyx
    exact hball hd hyx (hy.2.trans hx.2.symm)
  obtain ⟨B, hB⟩ := uniform_finite_pi (R := fun v x => x ∈ W ∧ G x = v) (by sadef)
  have hB' : ∀ v, {x | x ∈ W ∧ G x = v}.ncard ≤ B := fun v => hB v (hfin v)
  have hempty := remain_eq_empty hfin hB'
  -- the pieces
  set L : ℕ → Set (Fin q → ℝ) := fun m => lexStep G (remain G W m) with hL
  have hLsa : ∀ m, SA U fun x => x ∈ L m := fun m => by
    have := sa_remain hGs hWsa m
    have hl := sa_toLex_le (q := q)
    simp only [hL, lexStep, Set.mem_ofPred_eq]; sadef
  have hLW : ∀ m, L m ⊆ W := fun m x hx => remain_sub m hx.1
  have hcov : ∀ x ∈ W, ∃ m < B, x ∈ L m := fun x hx =>
    mem_lexStep_of_mem B hx (by rw [hempty]; exact notMem_empty x)
  -- each piece contributes at most the measure of the image
  have hpiece : ∀ m, ∫⁻ x in L m, ‖pJac G x‖ₑ ≤ volume (G '' A) := fun m => by
    have hnm : NullMeasurableSet (L m) volume := nullMeasurableSet_of_sa (hLsa m)
    have heq := lintegral_abs_det_fderiv_eq_addHaar_image₀ volume hnm
      (f' := fun x => fderiv ℝ G x) (fun x hx => (hGd x (hLW m hx)).hasFDerivAt.hasFDerivWithinAt)
      (injOn_lexStep _)
    calc ∫⁻ x in L m, ‖pJac G x‖ₑ = ∫⁻ x in L m, ENNReal.ofReal |(fderiv ℝ G x).det| := by
          refine lintegral_congr_ae ((ae_restrict_mem₀ hnm).mono fun x hx => ?_)
          show ‖pJac G x‖ₑ = ENNReal.ofReal |(fderiv ℝ G x).det|
          rw [pJac_eq (hGd x (hLW m hx)), Real.enorm_eq_ofReal_abs]
      _ = volume (G '' L m) := heq
      _ ≤ volume (G '' A) := measure_mono (image_mono fun x hx => (hLW m hx).1)
  have hfinA : volume (G '' A) < ⊤ := hb.measure_lt_top
  refine ⟨(measurable_pJac G).aestronglyMeasurable, ?_⟩
  -- pointwise bound by the sum of indicators
  have hpt : ∀ x ∈ A, ‖pJac G x‖ₑ ≤
      ∑ m ∈ Finset.range B, (L m).indicator (fun x => ‖pJac G x‖ₑ) x := by
    intro x hxA
    by_cases hx : x ∈ W
    · obtain ⟨m, hm, hxm⟩ := hcov x hx
      calc ‖pJac G x‖ₑ = (L m).indicator (fun x => ‖pJac G x‖ₑ) x := by
            rw [indicator_of_mem hxm]
        _ ≤ _ := Finset.single_le_sum (f := fun m => (L m).indicator (fun x => ‖pJac G x‖ₑ) x)
            (fun _ _ => zero_le) (Finset.mem_range.2 hm)
    · have h0 : pJac G x = 0 := by
        by_contra h0
        by_cases hd : ∀ a, DifferentiableAt ℝ (fun x' => G x' a) x
        · exact hx ⟨hxA, hd, h0⟩
        · exact h0 (pJac_eq_zero hd)
      simp [h0]
  have hAn : NullMeasurableSet A volume := nullMeasurableSet_of_sa hA
  have hmeas : Measurable fun x => ‖pJac G x‖ₑ := (measurable_pJac G).enorm
  calc ∫⁻ x in A, ‖pJac G x‖ₑ
      ≤ ∫⁻ x in A, ∑ m ∈ Finset.range B, (L m).indicator (fun x => ‖pJac G x‖ₑ) x :=
        lintegral_mono_ae ((ae_restrict_mem₀ hAn).mono fun x hx => hpt x hx)
    _ ≤ ∫⁻ x, ∑ m ∈ Finset.range B, (L m).indicator (fun x => ‖pJac G x‖ₑ) x :=
        setLIntegral_le_lintegral _ _
    _ = ∑ m ∈ Finset.range B, ∫⁻ x, (L m).indicator (fun x => ‖pJac G x‖ₑ) x :=
        lintegral_finsetSum' _ fun m _ =>
          hmeas.aemeasurable.indicator₀ (nullMeasurableSet_of_sa (hLsa m))
    _ ≤ ∑ m ∈ Finset.range B, volume (G '' A) :=
        Finset.sum_le_sum fun m _ => (lintegral_indicator_le _ _).trans (hpiece m)
    _ < ⊤ := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        exact ENNReal.mul_lt_top (ENNReal.natCast_lt_top B) hfinA

end SemialgMoments.Families.OMin
