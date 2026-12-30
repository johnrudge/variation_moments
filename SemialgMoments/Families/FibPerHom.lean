module

public import SemialgMoments.Families.LatticeFib
public import SemialgMoments.Families.FibPerC
public import SemialgMoments.Families.AeFace
public import SemialgMoments.Families.RayTop3

/-!
# Finiteness of fibre periods from finiteness of relative homology

`fibPerFin_of_relHom`: `FibPerFinHyp` follows from `RelHomFin`, the statement that the smooth
relative cycles of `(F_s, F_s ∩ D)` are generated, up to rational multiples and smooth relative
boundaries, by finitely many of them (for all `s` off a countable set). The period of a cycle is
`fibPerC` (`fibPer_eq_fibPerC`); it vanishes on smooth boundaries in `F_s` (fibre Stokes,
`fibPerC_bdry_eq_zero`) and on smooth chains in `D ∩ F_s` (`fibPerC_eq_zero_of_D`), off the
finite set `K₀` of stratified critical values.
-/

@[expose] public section
noncomputable section

open Set Filter Topology MeasureTheory
open scoped Classical

namespace SemialgMoments.ArithVar.VarN

variable (𝔇 : CubeDatum)

/-- A smooth relative `q`-cycle of `(F_s, F_s ∩ D)`. -/
def SmCyc (s : ℂ) (Z : Chain 𝔇.q 𝔇.N) : Prop :=
  (∀ c ∈ Z.support, ContDiff ℝ 2 c ∧ ∀ x ∈ cube 𝔇.q, c x ∈ 𝔇.F s) ∧
    RelCycle 𝔇.q Z (𝔇.D ∩ 𝔇.F s)

/-- **Finite generation of smooth relative homology with rational coefficients.** -/
def RelHomFin (s : ℂ) : Prop :=
  ∃ (r : ℕ) (G : Fin r → Chain 𝔇.q 𝔇.N), ∀ Z, SmCyc 𝔇 s Z →
    ∃ (n : ℤ) (a : Fin r → ℤ) (e : Chain (𝔇.q + 1) 𝔇.N) (R : Chain 𝔇.q 𝔇.N), n ≠ 0 ∧
      n • Z - ∑ i, a i • G i = bdry e + R ∧
      (∀ c ∈ e.support, ContDiff ℝ 2 c ∧ ∀ x ∈ cube (𝔇.q + 1), c x ∈ 𝔇.F s) ∧
      (∀ c ∈ R.support, ContDiff ℝ 2 c ∧ ∀ x ∈ cube 𝔇.q, c x ∈ 𝔇.D ∩ 𝔇.F s)

/-- The cycle of a family at its base point is a smooth relative cycle. -/
theorem smCyc_cyc {s : ℂ} (Φ : 𝔇.FibFam s) : SmCyc 𝔇 s (Φ.cyc s) := by
  refine ⟨fun c hc => ?_, Φ.cycle.self_of_nhds⟩
  have hsupp : (Φ.cyc s).support ⊆ Finset.univ.biUnion fun j => {Φ.Ψ j s} := by
    refine (Finsupp.support_finsetSum).trans (Finset.biUnion_mono fun j _ => ?_)
    exact (Finsupp.support_smul).trans Finsupp.support_single_subset
  obtain ⟨j, -, hj⟩ := Finset.mem_biUnion.1 (hsupp hc)
  rw [Finset.mem_singleton] at hj
  subst hj
  refine ⟨?_, fun x hx => Φ.mem.self_of_nhds j x hx⟩
  have h1 : ContDiff ℝ 2 fun x : Fin 𝔇.q → ℝ => (s, x) := contDiff_const.prodMk contDiff_id
  exact ((Φ.smooth j).of_le (by norm_cast)).comp h1

/-- **Fibre periods from relative homology.** -/
theorem fibPerFin_of_relHom
    (h : ∀ 𝔇 : CubeDatum, ∃ E : Set ℂ, E.Countable ∧ ∀ s ∉ E, RelHomFin 𝔇 s) :
    MG.FibPerFinHyp := by
  intro 𝔇
  obtain ⟨E, hE, hrel⟩ := h 𝔇
  refine ⟨E ∪ K₀ 𝔇, hE.union (K₀_finite 𝔇).countable, fun s hs => ?_⟩
  have hsE : s ∉ E := fun h' => hs (Or.inl h')
  have hsK : s ∉ K₀ 𝔇 := fun h' => hs (Or.inr h')
  obtain ⟨r, G, hG⟩ := hrel s hsE
  have hgrad : ∀ y ∈ 𝔇.F s, gradSq 𝔇 y ≠ 0 := fun y hy =>
    RayTop.gradSq_ne_zero_of 𝔇 hy.1 (by rw [show MvPolynomial.eval y 𝔇.U = s from hy.2]; exact hsK)
  have : FiniteDimensional ℚ (Submodule.span ℚ (range fun i => fibPerC 𝔇 (G i))) :=
    FiniteDimensional.span_of_finite ℚ (Set.finite_range _)
  refine Submodule.finiteDimensional_of_le
    (S₂ := Submodule.span ℚ (range fun i => fibPerC 𝔇 (G i))) (Submodule.span_le.2 ?_)
  rintro _ ⟨Φ, rfl⟩
  have hper : 𝔇.fibPer Φ s = fibPerC 𝔇 (Φ.cyc s) :=
    (fibPer_eq_fibPerC 𝔇 Φ).self_of_nhds fun j x hx => hgrad _ (Φ.mem.self_of_nhds j x hx)
  obtain ⟨n, a, e, R, hn, hZ, he, hR⟩ := hG _ (smCyc_cyc 𝔇 Φ)
  have h1 := congrArg (fibPerC 𝔇) hZ
  rw [fibPerC_add, fibPerC_bdry_eq_zero 𝔇 s e (fun c hc => ⟨(he c hc).1, fun x hx =>
      ⟨((he c hc).2 x hx).1, ((he c hc).2 x hx).2, hgrad _ ((he c hc).2 x hx)⟩⟩),
    fibPerC_eq_zero_of_D 𝔇 hsK R (fun c hc => ⟨(hR c hc).1, fun x hx =>
      ⟨((hR c hc).2 x hx).1, ((hR c hc).2 x hx).2.2⟩⟩),
    add_zero, sub_eq_add_neg, fibPerC_add, fibPerC_neg, fibPerC_zsmul, fibPerC_sum] at h1
  simp only [fibPerC_zsmul] at h1
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn
  have hval : fibPerC 𝔇 (Φ.cyc s) = ∑ i, (((a i : ℚ) / n : ℚ) : ℂ) * fibPerC 𝔇 (G i) := by
    have h2 : (n : ℂ) * fibPerC 𝔇 (Φ.cyc s) = ∑ i, (a i : ℂ) * fibPerC 𝔇 (G i) := by
      linear_combination h1
    apply mul_left_cancel₀ hn'
    rw [h2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    push_cast
    field_simp
  show 𝔇.fibPer Φ s ∈ _
  rw [hper, hval]
  exact Submodule.sum_mem _ fun i _ => by
    rw [← Rat.smul_def]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- **Lemma lattice, reduced to finite generation of smooth relative homology.** -/
theorem latticeHyp_of_relHom
    (h : ∀ 𝔇 : CubeDatum, ∃ E : Set ℂ, E.Countable ∧ ∀ s ∉ E, RelHomFin 𝔇 s) :
    ThmE.Analytic.LatticeHyp :=
  MG.latticeHyp_of_fibPer (fibPerFin_of_relHom h)

end SemialgMoments.ArithVar.VarN
