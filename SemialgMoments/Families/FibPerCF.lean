module

public import SemialgMoments.Families.FibPerHom
public import SemialgMoments.Families.CoreProof
public import SemialgMoments.Families.SmoothF
public import SemialgMoments.Families.HomCS

/-!
# Finiteness of fibre periods from face-adapted continuous homology

`fibPerFin_of_CF : (∀ 𝔇, TriGenHyp 𝔇) → (∀ 𝔇, ∃ E countable, ∀ s ∉ E, FinCF 𝔇 s) →
FibPerFinHyp`.

* `TriGenHyp`: triangulation for all `s` off a countable set: a smooth relative cycle of
  `(F_s, D ∩ F_s)` is face-adapted homologous, up to subdivision (`HomCS`), to a continuous
  semialgebraic face-adapted relative cycle (`SAF`). This is `triHypS` (proved for `s = 1/r`,
  `r ∈ ℚ`) for general `s`, with real parameters.
* `FinCF`: the continuous semialgebraic face-adapted relative cycles are generated, up to
  nonzero integer multiples and face-adapted continuous homology (`HomCF`), by finitely many.

The period is invariant under `HomCF` on `SAF` cycles: smooth one of them (`smoothingF`), and
use the pairing of semialgebraic and smooth cycles (`pairing_of_coreS`, `coreHyp`), with
`perVc = fibPerC` (`perVc_eq_fibPerC`).
-/

@[expose] public section
noncomputable section

open Set Filter Topology MeasureTheory
open scoped Classical

namespace SemialgMoments.ArithVar.VarN

open RayTop
open OAI.NumberTheory.Transcendence.Geo OAI.NumberTheory.Transcendence.Geo.SA
open CubeDatum TrivChains TrivHyp FibStokes

local notation "Uℝ" => (Set.univ : Set ℝ)

section closure

variable {q N : ℕ}

theorem supp_add {P : Cub q N → Prop} {Z Z' : Chain q N} (h : ∀ c ∈ Z.support, P c)
    (h' : ∀ c ∈ Z'.support, P c) : ∀ c ∈ (Z + Z').support, P c := fun c hc =>
  (Finset.mem_union.1 (Finsupp.support_add hc)).elim (h c) (h' c)

theorem supp_zsmul {P : Cub q N → Prop} {Z : Chain q N} (h : ∀ c ∈ Z.support, P c) (n : ℤ) :
    ∀ c ∈ (n • Z).support, P c := fun c hc => h c (Finsupp.support_smul hc)

theorem relCycC_add {Z Z' : Chain q N} {S T : Set (Fin N → ℂ)} (h : RelCycC q Z S T)
    (h' : RelCycC q Z' S T) : RelCycC q (Z + Z') S T := by
  cases q with
  | zero => exact suppInC_add h h'
  | succ p => exact ⟨suppInC_add h.1 h'.1, by rw [map_add]; exact suppInC_add h.2 h'.2⟩

theorem relCycC_zsmul {Z : Chain q N} {S T : Set (Fin N → ℂ)} (h : RelCycC q Z S T) (n : ℤ) :
    RelCycC q (n • Z) S T := by
  cases q with
  | zero => exact suppInC_zsmul h n
  | succ p => exact ⟨suppInC_zsmul h.1 n, by rw [map_zsmul]; exact suppInC_zsmul h.2 n⟩

theorem relCycC_zero {S T : Set (Fin N → ℂ)} : RelCycC q (0 : Chain q N) S T := by
  cases q with
  | zero => exact suppInC_zero _
  | succ p => exact ⟨suppInC_zero _, by rw [map_zero]; exact suppInC_zero _⟩

end closure

section closureD

variable (𝔇 : CubeDatum) {q : ℕ}

theorem bdryInFaces_add {Z Z' : Chain q 𝔇.N} (h : BdryInFaces 𝔇 q Z) (h' : BdryInFaces 𝔇 q Z') :
    BdryInFaces 𝔇 q (Z + Z') := by
  cases q with
  | zero => trivial
  | succ p => show ∀ c ∈ (bdry (Z + Z')).support, InFace 𝔇 c
              rw [map_add]; exact supp_add h h'

theorem bdryInFaces_zsmul {Z : Chain q 𝔇.N} (h : BdryInFaces 𝔇 q Z) (n : ℤ) :
    BdryInFaces 𝔇 q (n • Z) := by
  cases q with
  | zero => trivial
  | succ p => show ∀ c ∈ (bdry (n • Z)).support, InFace 𝔇 c
              rw [map_zsmul]; exact supp_zsmul h n

theorem bdryInFaces_zero : BdryInFaces 𝔇 q (0 : Chain q 𝔇.N) := by
  cases q with
  | zero => trivial
  | succ p => intro c hc; simp at hc

/-- A continuous semialgebraic face-adapted relative cycle of `(F_s, D ∩ F_s)`. -/
def SAF (s : ℂ) (Z : Chain 𝔇.q 𝔇.N) : Prop :=
  RelCycC 𝔇.q Z (𝔇.F s) (𝔇.D ∩ 𝔇.F s) ∧ (∀ c ∈ Z.support, SA Uℝ c) ∧ BdryInFaces 𝔇 𝔇.q Z

variable {𝔇}

theorem SAF.add {s : ℂ} {Z Z' : Chain 𝔇.q 𝔇.N} (h : SAF 𝔇 s Z) (h' : SAF 𝔇 s Z') :
    SAF 𝔇 s (Z + Z') :=
  ⟨relCycC_add h.1 h'.1, supp_add h.2.1 h'.2.1, bdryInFaces_add 𝔇 h.2.2 h'.2.2⟩

theorem SAF.zsmul {s : ℂ} {Z : Chain 𝔇.q 𝔇.N} (h : SAF 𝔇 s Z) (n : ℤ) : SAF 𝔇 s (n • Z) :=
  ⟨relCycC_zsmul h.1 n, supp_zsmul h.2.1 n, bdryInFaces_zsmul 𝔇 h.2.2 n⟩

theorem SAF.zero {s : ℂ} : SAF 𝔇 s 0 :=
  ⟨relCycC_zero, fun c hc => by simp at hc, bdryInFaces_zero 𝔇⟩

theorem SAF.sum {s : ℂ} {r : ℕ} {G : Fin r → Chain 𝔇.q 𝔇.N} (hG : ∀ i, SAF 𝔇 s (G i))
    (a : Fin r → ℤ) : SAF 𝔇 s (∑ i, a i • G i) := by
  refine Finset.sum_induction _ (SAF 𝔇 s) (fun _ _ h h' => h.add h') SAF.zero
    fun i _ => (hG i).zsmul (a i)

theorem allGood_zsmul {d : Chain q 𝔇.N} (h : AllGood 𝔇 d) (n : ℤ) : AllGood 𝔇 (n • d) :=
  supp_zsmul h n

theorem HomCF.zsmul' {S T : Set (Fin 𝔇.N → ℂ)} {Z W : Chain q 𝔇.N} (h : HomCF 𝔇 S T Z W)
    (n : ℤ) : HomCF 𝔇 S T (n • Z) (n • W) := by
  obtain ⟨e, d, he, hd, hg, h⟩ := h
  refine ⟨n • e, n • d, suppInC_zsmul he n, suppInC_zsmul hd n, allGood_zsmul hg n, ?_⟩
  rw [← smul_sub, h, map_zsmul, smul_add]

end closureD

/-- **Triangulation**, for all `s` off a countable set. -/
def TriGenHyp (𝔇 : CubeDatum) : Prop :=
  ∃ E : Set ℂ, E.Countable ∧ ∀ s ∉ E, ∀ Z' : Chain 𝔇.q 𝔇.N, SuppIn Z' (𝔇.F s) →
    RelCycle 𝔇.q Z' (𝔇.D ∩ 𝔇.F s) →
      ∃ Z : Chain 𝔇.q 𝔇.N, SAF 𝔇 s Z ∧ HomCS 𝔇 (𝔇.F s) (𝔇.D ∩ 𝔇.F s) Z Z'

/-- A degenerate cube: independent of one coordinate. -/
def Degen {q N : ℕ} (c : Cub q N) : Prop :=
  ∃ j : Fin q, ∀ (x : Fin q → ℝ) (t : ℝ), c (Function.update x j t) = c x

/-- **Finite generation of face-adapted continuous relative homology** (semialgebraic cycles,
rational coefficients), modulo degenerate cycles: the cubical complex is not normalised. -/
def FinCF (𝔇 : CubeDatum) (s : ℂ) : Prop :=
  ∃ (r : ℕ) (G : Fin r → Chain 𝔇.q 𝔇.N), (∀ i, SAF 𝔇 s (G i)) ∧ ∀ Z, SAF 𝔇 s Z →
    ∃ n : ℤ, n ≠ 0 ∧ ∃ (a : Fin r → ℤ) (W : Chain 𝔇.q 𝔇.N), SAF 𝔇 s W ∧
      (∀ c ∈ W.support, Degen c) ∧
      HomCF 𝔇 (𝔇.F s) (𝔇.D ∩ 𝔇.F s) (n • Z) (∑ i, a i • G i + W)

theorem fderiv_degen {q : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : (Fin q → ℝ) → E} {j : Fin q} (hg : ∀ (x : Fin q → ℝ) (t : ℝ), g (Function.update x j t) = g x)
    (x : Fin q → ℝ) : fderiv ℝ g x (Pi.single j 1) = 0 := by
  by_cases hd : DifferentiableAt ℝ g x
  · rw [← hd.lineDeriv_eq_fderiv, lineDeriv]
    have : (fun t : ℝ => g (x + t • Pi.single j (1 : ℝ))) = fun _ => g x := by
      funext t
      have hx : x + t • Pi.single j (1 : ℝ) = Function.update x j (x j + t) := by
        funext i
        by_cases hi : i = j
        · subst hi; simp
        · simp [hi]
      rw [hx, hg]
    rw [this, deriv_const]
  · rw [fderiv_zero_of_not_differentiableAt hd]; rfl

theorem resDens_degen {𝔇 : CubeDatum} {c : Cub 𝔇.q 𝔇.N} (hc : Degen c) (x : Fin 𝔇.q → ℝ) :
    resDens 𝔇 c x = 0 := by
  obtain ⟨j, hj⟩ := hc
  unfold resDens
  rw [Matrix.det_eq_zero_of_column_eq_zero j.succ, mul_zero]
  intro i
  simp only [Matrix.of_apply, Fin.cases_succ]
  exact fderiv_degen (g := fun x' => 𝔇.z (c x') i) (fun x t => by simp only [hj]) x

theorem fibPerC_degen {𝔇 : CubeDatum} {W : Chain 𝔇.q 𝔇.N} (hW : ∀ c ∈ W.support, Degen c) :
    fibPerC 𝔇 W = 0 := by
  unfold fibPerC
  refine Finset.sum_eq_zero fun c hc => ?_
  simp [resDens_degen (hW c hc)]

theorem suppIn_cyc {𝔇 : CubeDatum} {s : ℂ} (Φ : 𝔇.FibFam s) : SuppIn (Φ.cyc s) (𝔇.F s) := by
  intro c hc
  have hsupp : (Φ.cyc s).support ⊆ Finset.univ.biUnion fun j => {Φ.Ψ j s} := by
    refine (Finsupp.support_finsetSum).trans (Finset.biUnion_mono fun j _ => ?_)
    exact (Finsupp.support_smul).trans Finsupp.support_single_subset
  obtain ⟨j, -, hj⟩ := Finset.mem_biUnion.1 (hsupp hc)
  rw [Finset.mem_singleton] at hj
  subst hj
  refine ⟨?_, fun x hx => Φ.mem.self_of_nhds j x hx⟩
  have h1 : ContDiff ℝ (⊤ : ℕ∞) fun x : Fin 𝔇.q → ℝ => (s, x) := contDiff_const.prodMk contDiff_id
  exact (Φ.smooth j).comp h1

/-- **Fibre periods from triangulation and face-adapted homology.** -/
theorem fibPerFin_of_CF (hT : ∀ 𝔇, TriGenHyp 𝔇)
    (hF : ∀ 𝔇 : CubeDatum, ∃ E : Set ℂ, E.Countable ∧ ∀ s ∉ E, FinCF 𝔇 s) :
    MG.FibPerFinHyp := by
  intro 𝔇
  obtain ⟨E₁, hE₁, hTr⟩ := hT 𝔇
  obtain ⟨E₂, hE₂, hFin⟩ := hF 𝔇
  obtain ⟨E₃, hE₃, hP⟩ := pairing_of_coreS (coreHyp 𝔇)
  obtain ⟨E₄, hE₄, hS⟩ := smoothingF 𝔇
  refine ⟨E₁ ∪ E₂ ∪ E₃ ∪ E₄ ∪ K₀ 𝔇, (((hE₁.union hE₂).union hE₃.countable).union
    hE₄.countable).union (K₀_finite 𝔇).countable, fun s hs => ?_⟩
  simp only [mem_union, not_or] at hs
  obtain ⟨⟨⟨⟨hs₁, hs₂⟩, hs₃⟩, hs₄⟩, hsK⟩ := hs
  obtain ⟨r, G, hG, hgen⟩ := hFin s hs₂
  have : FiniteDimensional ℚ (Submodule.span ℚ (range fun i => fibPerC 𝔇 (G i))) :=
    FiniteDimensional.span_of_finite ℚ (Set.finite_range _)
  refine Submodule.finiteDimensional_of_le
    (S₂ := Submodule.span ℚ (range fun i => fibPerC 𝔇 (G i))) (Submodule.span_le.2 ?_)
  rintro _ ⟨Φ, rfl⟩
  have hgrad : ∀ y ∈ 𝔇.F s, gradSq 𝔇 y ≠ 0 := fun y hy =>
    RayTop.gradSq_ne_zero_of 𝔇 hy.1 (by rw [show MvPolynomial.eval y 𝔇.U = s from hy.2]; exact hsK)
  have hper : 𝔇.fibPer Φ s = fibPerC 𝔇 (Φ.cyc s) :=
    (fibPer_eq_fibPerC 𝔇 Φ).self_of_nhds fun j x hx => hgrad _ (Φ.mem.self_of_nhds j x hx)
  obtain ⟨Z, hZ, hh⟩ := hTr s hs₁ _ (suppIn_cyc Φ) Φ.cycle.self_of_nhds
  have h1 : perVc 𝔇 Z = fibPerC 𝔇 (Φ.cyc s) :=
    hP s hs₃ Z _ hZ.1 hZ.2.1 hZ.2.2 (suppIn_cyc Φ) Φ.cycle.self_of_nhds hh
  obtain ⟨n, hn, a, W, hWs, hWd, hH⟩ := hgen Z hZ
  have hW := (SAF.sum hG a).add hWs
  obtain ⟨W', hW'1, hW'2, hWW'⟩ := hS s hs₄ _ hW.1 hW.2.2
  have h2 : perVc 𝔇 (n • Z) = fibPerC 𝔇 W' :=
    hP s hs₃ _ W' (hZ.zsmul n).1 (hZ.zsmul n).2.1 (hZ.zsmul n).2.2 hW'1 hW'2
      (hH.trans hWW').toHomCS
  have h3 : perVc 𝔇 (∑ i, a i • G i + W) = fibPerC 𝔇 W' :=
    hP s hs₃ _ W' hW.1 hW.2.1 hW.2.2 hW'1 hW'2 hWW'.toHomCS
  rw [perVc_eq_fibPerC] at h1 h2 h3
  rw [← h3, fibPerC_zsmul, fibPerC_add, fibPerC_degen hWd, add_zero, fibPerC_sum] at h2
  simp only [fibPerC_zsmul] at h2
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn
  have hval : fibPerC 𝔇 Z = ∑ i, (((a i : ℚ) / n : ℚ) : ℂ) * fibPerC 𝔇 (G i) := by
    apply mul_left_cancel₀ hn'
    rw [h2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    push_cast
    field_simp
  show 𝔇.fibPer Φ s ∈ _
  rw [hper, ← h1, hval]
  exact Submodule.sum_mem _ fun i _ => by
    rw [← Rat.smul_def]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- **Lemma lattice** from triangulation and finite generation of face-adapted homology. -/
theorem latticeHyp_of_CF (hT : ∀ 𝔇, TriGenHyp 𝔇)
    (hF : ∀ 𝔇 : CubeDatum, ∃ E : Set ℂ, E.Countable ∧ ∀ s ∉ E, FinCF 𝔇 s) :
    ThmE.Analytic.LatticeHyp :=
  MG.latticeHyp_of_fibPer (fibPerFin_of_CF hT hF)

end SemialgMoments.ArithVar.VarN
