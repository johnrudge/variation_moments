module

public import SemialgMoments.Families.ThmEFinal
public import SemialgMoments.ThmE.Mom1.TheoremE9

/-!
# The data of Lemma complexdata for algebraic data

* `cSpan_of_fd`: a germ whose monodromy orbit spans a finite-dimensional `ℚ`-space lies in a
  finite `ℂ`-span stable under continuation.
* **`atomData_pres`**: the generating function of a presentation has the data of Lemma
  complexdata (from Lemma mg(1) and Lemma lattice).
* **`atomHyp₃_alg`**: `AtomHyp₃` for moment and diagonal series with algebraic coefficients.
-/

@[expose] public section
noncomputable section

open Filter Topology Set Complex
open scoped Classical PowerSeries

namespace SemialgMoments.ThmE.Analytic

open SemialgMoments.Monodromy SemialgMoments.PSEval SemialgMoments.ThmE.Concrete

section Span

variable {S : Set ℂ} {t₀ : ℂ} (hS : S.Finite)

local notation "ι" => algebraMap (NR t₀ hS) (FN (t₀ := t₀) hS)

theorem rat_smul_ι (q : ℚ) (y : NR t₀ hS) :
    q • ι y = ι (polyN hS (Polynomial.C (q : ℂ)) * y) := by
  rw [Algebra.smul_def, map_mul]
  congr 1
  let φ : Polynomial ℂ →+* NR t₀ hS :=
    { toFun := polyN hS, map_one' := polyN_one' hS, map_mul' := polyN_mul hS,
      map_zero' := polyN_zero' hS, map_add' := polyN_add hS }
  have h3 := eq_ratCast ((ι).comp (φ.comp (Polynomial.C.comp (algebraMap ℚ ℂ)))) q
  rw [← eq_ratCast (algebraMap ℚ (FN (t₀ := t₀) hS)) q] at h3
  exact h3.symm

/-- **A finite-dimensional orbit gives a finite stable `ℂ`-span.** -/
theorem cSpan_of_fd (x : NR t₀ hS)
    (hfd : FiniteDimensional ℚ (Submodule.span ℚ (range fun γ : Γ S t₀ => γ • ι x))) :
    ∃ (m : ℕ) (v : Fin m → NR t₀ hS), x ∈ cSpan hS v ∧
      ∀ (γ : Loop S t₀) (i : Fin m), contEquivN hS γ (v i) ∈ cSpan hS v := by
  set O := range fun γ : Γ S t₀ => γ • ι x with hO
  obtain ⟨T, hTO, hTspan⟩ :=
    (Submodule.fg_span_iff_fg_span_finset_subset O).1 (Module.Finite.iff_fg.1 hfd)
  have hlift : ∀ t ∈ T, ∃ z : NR t₀ hS, ∃ g : Γ S t₀, g • ι x = ι z ∧ t = ι z := by
    intro t ht
    obtain ⟨g, hg⟩ := hTO ht
    simp only at hg
    obtain ⟨z, hz⟩ := (act_NR hS g).1 x
    exact ⟨z, g, hz, by rw [← hg, hz]⟩
  choose! vt gt hgt hvt using hlift
  set v : Fin T.card → NR t₀ hS := fun i => vt (T.equivFin.symm i) with hv
  have hvmem : ∀ t ∈ T, vt t ∈ cSpan hS v := fun t ht => by
    have := mem_cSpan hS v (T.equivFin ⟨t, ht⟩)
    simpa [hv] using this
  have hW : ∀ w ∈ Submodule.span ℚ O, ∃ y ∈ cSpan hS v, w = ι y := by
    intro w hw
    rw [hTspan] at hw
    obtain ⟨r, -, hr⟩ := (Submodule.mem_span_finset).1 hw
    refine ⟨∑ t ∈ T, polyN hS (Polynomial.C ((r t : ℚ) : ℂ)) * vt t,
      cSpan_sum hS _ _ fun t ht => cSpan_smul hS _ (hvmem t ht), ?_⟩
    rw [← hr, map_sum]
    refine Finset.sum_congr rfl fun t ht => ?_
    exact (congrArg (fun w => r t • w) (hvt t ht)).trans (rat_smul_ι hS _ _)
  refine ⟨T.card, v, ?_, fun γ i => ?_⟩
  · obtain ⟨y, hy, hxy⟩ := hW (ι x) (Submodule.subset_span ⟨1, one_smul _ _⟩)
    rw [ι_injective hS hxy]; exact hy
  · have htT : ((T.equivFin.symm i : T) : FN (t₀ := t₀) hS) ∈ T := (T.equivFin.symm i).2
    have h1 : ι (contEquivN hS γ (v i)) =
        (FreeGroup.of γ * gt (T.equivFin.symm i : T)) • ι x := by
      rw [← gen_smul, show v i = vt (T.equivFin.symm i : T) from rfl, ← hgt _ htT, mul_smul]
    obtain ⟨y, hy, hxy⟩ := hW _ (Submodule.subset_span ⟨_, h1.symm⟩)
    rw [ι_injective hS hxy]; exact hy

end Span

/-- **Presentation series have the data of Lemma complexdata.** -/
theorem atomData_pres {n : ℕ} {M : ℕ → ℂ} (hM : ArithVar.HasPres n M) :
    AtomData (PowerSeries.mk M) := by
  obtain ⟨S, hS, ρ₀, h0, hSa, hρ₀, hN⟩ := MG.mk_mem_CR hM
  have hnorm : ∀ s : ℝ, 0 < s → ‖(s : ℂ)‖ = s := fun s hs => by
    rw [Complex.norm_real, Real.norm_of_nonneg hs.le]
  have hne : ∀ s : ℝ, 0 < s → (s : ℂ) ≠ 0 := fun s hs => by exact_mod_cast hs.ne'
  refine ⟨S, hS, ρ₀, hρ₀, fun s hs0 hs1 => (hN s (hne s hs0) (by rw [hnorm s hs0]; exact hs1)).1,
    fun t₀ h0' h1' => ?_⟩
  set ρ := (t₀ + ρ₀) / 2 with hρdef
  have hρ : ‖(t₀ : ℂ)‖ < ρ := by rw [hnorm t₀ h0', hρdef]; linarith
  have hρρ : ρ < ρ₀ := by rw [hρdef]; linarith
  have hmem := (hN t₀ (hne t₀ h0') (by rw [hnorm t₀ h0']; exact h1')).2 ρ hρ hρρ
  have hfd := ArithVar.VarN.RayTop.latticeHyp S hS t₀ h0'
    (fun s hs hst => (hN s (hne s hs) (by rw [hnorm s hs]; linarith)).1) h0 hSa n M hM ρ hρ hmem
  obtain ⟨m, v, hx, hv⟩ := cSpan_of_fd hS _ hfd
  exact ⟨ρ, hρ, hmem, m, v, hx, hv⟩

theorem AtomData.C_mul {f : ℂ⟦X⟧} (h : AtomData f) (a : ℂ) : AtomData (PowerSeries.C a * f) := by
  obtain ⟨Sg, hSg, τ, hτ, hray, H⟩ := h
  exact ⟨Sg, hSg, τ, hτ, hray, fun t₀ h0 h1 => Good.mul hSg (Good.const hSg a) (H t₀ h0 h1)⟩

/-- **`AtomHyp₃` for algebraic coefficients.** -/
theorem atomHyp₃_alg :
    (∀ n, 2 ≤ n → ∀ f h : MvPolynomial (Fin n) ℂ, (∀ s, f.coeff s ∈ Problem26.KZ.Qbar) →
      (∀ s, h.coeff s ∈ Problem26.KZ.Qbar) → AtomData (momentSeries n f h)) ∧
    (∀ n, 3 ≤ n → ∀ P Q : MvPolynomial (Fin n) ℂ, MvPolynomial.constantCoeff Q = 1 →
      (∀ s, P.coeff s ∈ Problem26.KZ.Qbar) → (∀ s, Q.coeff s ∈ Problem26.KZ.Qbar) →
        AtomData (diagSeries n P Q)) := by
  refine ⟨fun n _ f h hf hh => atomData_pres (MG.hasPres_cube hf hh), fun n _ P Q hQ hP hQq => ?_⟩
  have h1 := (atomData_pres (DiagPres.hasPres_diag P Q hQ hP hQq)).C_mul ((2 * (Real.pi : ℂ) * I) ^ n)⁻¹
  have hc : (2 * (Real.pi : ℂ) * I) ^ n ≠ 0 := pow_ne_zero _ (by simp [Real.pi_ne_zero, I_ne_zero])
  convert h1 using 1
  ext m
  simp [PowerSeries.coeff_C_mul, hc]

end SemialgMoments.ThmE.Analytic
