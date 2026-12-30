module

public import Mathlib.RingTheory.Etale.Locus
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.Complex.Basic

/-!
# Lemma lift, step 6: removing the non-étale locus

**`exists_etale_away`**: let `A` be a finitely presented noetherian `R`-algebra and `χᵢ : A → ℝ`
real points at which `A` is étale over `R`. Then there is `f ∈ A` with `χᵢ(f) ≠ 0` for all `i`
and `A_f` étale over `R`. As in the manuscript, `f = Σ g_j²` for generators `g_j` of the ideal of
the non-étale locus; the reality of the points makes `χᵢ(f) > 0`.
-/

@[expose] public section
noncomputable section

namespace SemialgMoments.Families.LiftEtale

open PrimeSpectrum

/-- The real point `χ` as a point of `Spec A`. -/
def ptR {A : Type*} [CommRing A] (χ : A →+* ℝ) : PrimeSpectrum A :=
  ⟨RingHom.ker χ, RingHom.ker_isPrime χ⟩

theorem exists_etale_away {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [Algebra.FinitePresentation R A] [IsNoetherianRing A] {ι : Type*} (χ : ι → A →+* ℝ)
    (hχ : ∀ i, ptR (χ i) ∈ Algebra.etaleLocus R A) :
    ∃ f : A, (∀ i, χ i f ≠ 0) ∧ Algebra.Etale R (Localization.Away f) := by
  classical
  set Z : Set (PrimeSpectrum A) := (Algebra.etaleLocus R A)ᶜ with hZ
  have hZc : IsClosed Z := Algebra.isOpen_etaleLocus.isClosed_compl
  set I : Ideal A := vanishingIdeal Z
  obtain ⟨s, hs⟩ := (IsNoetherian.noetherian I : I.FG)
  set f : A := ∑ g ∈ s, g * g
  have hfI : f ∈ I := Ideal.sum_mem _ fun g hg =>
    Ideal.mul_mem_left _ _ (hs ▸ Ideal.subset_span hg)
  have hzl : zeroLocus (I : Set A) = Z := by
    rw [zeroLocus_vanishingIdeal_eq_closure, hZc.closure_eq]
  refine ⟨f, fun i hi => ?_, ?_⟩
  · have h0 : ∀ g ∈ s, χ i g = 0 := by
      have : ∑ g ∈ s, χ i g * χ i g = 0 := by simpa [f, map_sum, map_mul] using hi
      intro g hg
      exact mul_self_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg
        fun g _ => mul_self_nonneg (χ i g)).1 this g hg)
    have hle : I ≤ RingHom.ker (χ i) := by
      rw [← hs, Ideal.span_le]
      intro g hg; exact h0 g hg
    have hmem : ptR (χ i) ∈ zeroLocus (I : Set A) := hle
    rw [hzl] at hmem
    exact hmem (hχ i)
  · rw [← Algebra.basicOpen_subset_etaleLocus_iff_etale]
    intro q hq
    by_contra hqZ
    have : q ∈ zeroLocus (I : Set A) := by rw [hzl]; exact hqZ
    exact hq (this hfI)

/-- **Local-to-global:** if at each real point `χᵢ` some `sᵢ` with `χᵢ(sᵢ) ≠ 0` has `A_{sᵢ}`
étale, then a single `f` with `χᵢ(f) ≠ 0` for all `i` has `A_f` étale. -/
theorem exists_etale_away_of_local {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [Algebra.FinitePresentation R A] [IsNoetherianRing A] {ι : Type*} (χ : ι → A →+* ℝ)
    (hloc : ∀ i, ∃ s : A, χ i s ≠ 0 ∧ Algebra.Etale R (Localization.Away s)) :
    ∃ f : A, (∀ i, χ i f ≠ 0) ∧ Algebra.Etale R (Localization.Away f) := by
  refine exists_etale_away χ fun i => ?_
  obtain ⟨s, hs, he⟩ := hloc i
  have hsub := (Algebra.basicOpen_subset_etaleLocus_iff_etale (R := R) (f := s)).2 he
  exact hsub (show ptR (χ i) ∈ (PrimeSpectrum.basicOpen s : Set _) from fun h => hs h)

/-- A complex point `χ` as a point of `Spec A`. -/
def ptC {A : Type*} [CommRing A] (χ : A →+* ℂ) : PrimeSpectrum A :=
  ⟨RingHom.ker χ, RingHom.ker_isPrime χ⟩

/-- **Complex version** with a conjugation `c` on `A` compatible with the points:
`f = Σ g_j · c(g_j)` gives `χᵢ(f) = Σ |χᵢ g_j|² > 0`. -/
theorem exists_etale_away_conj {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [Algebra.FinitePresentation R A] [IsNoetherianRing A] {ι : Type*} (χ : ι → A →+* ℂ)
    (c : A → A) (hc : ∀ i a, χ i (c a) = (starRingEnd ℂ) (χ i a))
    (hχ : ∀ i, ptC (χ i) ∈ Algebra.etaleLocus R A) :
    ∃ f : A, (∀ i, χ i f ≠ 0) ∧ Algebra.Etale R (Localization.Away f) := by
  classical
  set Z : Set (PrimeSpectrum A) := (Algebra.etaleLocus R A)ᶜ with hZ
  have hZc : IsClosed Z := Algebra.isOpen_etaleLocus.isClosed_compl
  set I : Ideal A := vanishingIdeal Z
  obtain ⟨s, hs⟩ := (IsNoetherian.noetherian I : I.FG)
  set f : A := ∑ g ∈ s, g * c g
  have hfI : f ∈ I := Ideal.sum_mem _ fun g hg =>
    Ideal.mul_mem_right _ _ (hs ▸ Ideal.subset_span hg)
  have hzl : zeroLocus (I : Set A) = Z := by
    rw [zeroLocus_vanishingIdeal_eq_closure, hZc.closure_eq]
  refine ⟨f, fun i hi => ?_, ?_⟩
  · have hsum : ∑ g ∈ s, ((Complex.normSq (χ i g) : ℝ) : ℂ) = 0 := by
      have : ∑ g ∈ s, χ i g * χ i (c g) = 0 := by simpa [f, map_sum, map_mul] using hi
      rw [← this]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [hc, Complex.mul_conj]
    have hsumR : ∑ g ∈ s, Complex.normSq (χ i g) = 0 := by exact_mod_cast hsum
    have h0 : ∀ g ∈ s, χ i g = 0 := fun g hg => Complex.normSq_eq_zero.1
      ((Finset.sum_eq_zero_iff_of_nonneg fun g _ => Complex.normSq_nonneg _).1 hsumR g hg)
    have hle : I ≤ RingHom.ker (χ i) := by
      rw [← hs, Ideal.span_le]
      intro g hg; exact h0 g hg
    have hmem : ptC (χ i) ∈ zeroLocus (I : Set A) := hle
    rw [hzl] at hmem
    exact hmem (hχ i)
  · rw [← Algebra.basicOpen_subset_etaleLocus_iff_etale]
    intro q hq
    by_contra hqZ
    have : q ∈ zeroLocus (I : Set A) := by rw [hzl]; exact hqZ
    exact hq (this hfI)

end SemialgMoments.Families.LiftEtale
