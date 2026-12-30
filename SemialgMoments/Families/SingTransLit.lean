module

public import SemialgMoments.Families.SingTransC

/-!
# Lemma transportlemma, without an exceptional set

`ℐ_q` is a condition on germs at `0+`, and a ray `s(r) = a + ξ r` or `ξ / r` (`ξ ≠ 0`) meets a
finite set only for finitely many `r > 0`. So the finite set of `transportlemma_fibre_sing` and
`transportlemma_comp_sing` can be removed: the conclusion holds for every ray, in particular
under the manuscript's standing assumption `s(r) ∉ E` (variation.tex, (raydef)) for any `E`.

* `transportlemma_fibre_lit`, `transportlemma_comp_lit` (variation.tex, Lemma `transportlemma`).
-/

@[expose] public section
noncomputable section

open Set Filter Topology Metric MeasureTheory

namespace SemialgMoments.ArithVar.VarN.RayTop.Sing

open CubeDatum TrivChains TrivHyp CubHom FormStokes FormPair FormSA FormTransport FibStokesSA

variable {𝔇 : CubeDatum} {q : ℕ}

theorem rayS_injOn (a ξ : ℂ) (hξ : ξ ≠ 0) (inv : Bool) : InjOn (rayS a ξ inv) (Ioi 0) := by
  intro r hr r' hr' h
  simp only [rayS] at h
  cases inv with
  | true =>
    simp only [ite_true] at h
    have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (ne_of_gt hr)
    have hr0' : (r' : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (ne_of_gt hr')
    rw [div_eq_div_iff hr0 hr0'] at h
    have : (r' : ℂ) = r := mul_left_cancel₀ hξ h
    exact (Complex.ofReal_injective this).symm
  | false =>
    simp only [Bool.false_eq_true, ite_false] at h
    have : (r : ℂ) = r' := mul_left_cancel₀ hξ (add_left_cancel h)
    exact Complex.ofReal_injective this

/-- A ray avoids a finite set for all small `r > 0`. -/
theorem exists_avoid {E : Set ℂ} (hE : E.Finite) (a ξ : ℂ) (hξ : ξ ≠ 0) (inv : Bool)
    {r₀ : ℝ} (hr₀ : 0 < r₀) : ∃ r₁, 0 < r₁ ∧ r₁ ≤ r₀ ∧ ∀ r ∈ Ioo 0 r₁, rayS a ξ inv r ∉ E := by
  have hfin : (Ioi (0 : ℝ) ∩ rayS a ξ inv ⁻¹' E).Finite :=
    Set.Finite.of_finite_image (hE.subset (image_subset_iff.2 fun _ hr => hr.2))
      ((rayS_injOn a ξ hξ inv).mono inter_subset_left)
  have hev : ∀ᶠ r in 𝓝[>] (0 : ℝ), r ∉ Ioi (0 : ℝ) ∩ rayS a ξ inv ⁻¹' E :=
    nhdsWithin_le_nhds (hfin.isClosed.isOpen_compl.mem_nhds fun h => lt_irrefl _ h.1)
  obtain ⟨r₁, hr₁, hsub⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).1 (inter_mem hev
    (Ioo_mem_nhdsGT hr₀))
  refine ⟨min r₁ r₀, lt_min hr₁ hr₀, min_le_right _ _, fun r hr he => ?_⟩
  have h := hsub ⟨hr.1, hr.2.trans_le (min_le_left _ _)⟩
  exact h.1 ⟨hr.1, he⟩

theorem ZCoeffs.mono' {kp : Set ℝ} {sr : ℝ → ℂ} {J J' : Set ℝ} {ρ : ℝ → Form q 𝔇.N}
    (h : ZCoeffs 𝔇 kp sr J ρ) (hJ : J' ⊆ J) : ZCoeffs 𝔇 kp sr J' ρ := by
  obtain ⟨a, ha, hρ⟩ := h
  exact ⟨a, ha, fun r hr => hρ r (hJ hr)⟩

theorem ZCoeffsC.mono' {kp : Set ℝ} {sr : ℝ → ℂ} {J J' : Set ℝ} {ρ : ℝ → Form q 𝔇.N}
    (h : ZCoeffsC 𝔇 kp sr J ρ) (hJ : J' ⊆ J) : ZCoeffsC 𝔇 kp sr J' ρ := by
  obtain ⟨a, ha, hρ⟩ := h
  exact ⟨a, ha, fun r hr => hρ r (hJ hr)⟩

theorem IsTransportCS.mono {sr : ℝ → ℂ} {J J' : Set ℝ} {η : ∀ r, Hs (SC 𝔇 (sr r)) 𝔇.D q}
    (h : IsTransportCS 𝔇 sr J η) (hJ : J' ⊆ J) : IsTransportCS 𝔇 sr J' η := by
  intro r₀ hr₀
  obtain ⟨Z, hZ⟩ := h r₀ (hJ hr₀)
  exact ⟨Z, hZ.mono fun r hr hr' => hr (hJ hr')⟩

variable (𝔇) in
/-- **Lemma transportlemma, fibre pair** (singular homology, every ray): for an algebraic cube
datum, a ray `s(r) = a + ξ r` or `ξ / r` (`a, ξ` algebraic, `ξ ≠ 0`, `0 < r < r₀`), a
transported family `η_r ∈ H_q(F_{s(r)}, F_{s(r)} ∩ D; ℤ)` and closed forms `ρ_r` on the fibre
pairs, zero on the faces, with coefficients in `z` restrictions of functions of `(r, y)`
semialgebraic over the real algebraic numbers: `r ↦ ∫_{η_r} ρ_r` belongs to `ℐ_q`. -/
theorem transportlemma_fibre_lit (h𝔇 : 𝔇.Alg) (a ξ : ℂ) (ha : a ∈ Problem26.KZ.Qbar)
    (hξ : ξ ∈ Problem26.KZ.Qbar) (hξ0 : ξ ≠ 0) (inv : Bool) (r₀ : ℝ) (hr₀ : 0 < r₀) (q : ℕ)
    (η : ∀ r, Hs (𝔇.F (rayS a ξ inv r)) 𝔇.D q)
    (hη : IsTransportFS 𝔇 (rayS a ξ inv) (Ioo 0 r₀) η) (ρ : ℝ → Form q 𝔇.N)
    (hρ : ∀ r ∈ Ioo 0 r₀, FibForm 𝔇 (rayS a ξ inv r) (ρ r))
    (hZ : ZCoeffs 𝔇 ∅ (rayS a ξ inv) (Ioo 0 r₀) ρ) :
    InI q (fun r => perFS (ρ r) (η r)) := by
  obtain ⟨E, hE, hT⟩ := transportlemma_fibre_sing (𝔇 := 𝔇) h𝔇
  obtain ⟨r₁, hr₁, hr₁₀, hav⟩ := exists_avoid hE a ξ hξ0 inv hr₀
  have hsub : Ioo (0 : ℝ) r₁ ⊆ Ioo 0 r₀ := Ioo_subset_Ioo_right hr₁₀
  exact hT a ξ ha hξ hξ0 inv r₁ hr₁ hav q η (hη.mono hsub) ρ (fun r hr => hρ r (hsub hr))
    (ZCoeffs.mono' hZ hsub)

variable (𝔇) in
/-- **Lemma transportlemma, complement pair** (singular homology, every ray): the same for
transported families `η_r ∈ H_q(Y ∖ F_{s(r)}, D ∖ F_{s(r)}; ℤ)` and closed forms on the
complement pairs, zero on the faces. -/
theorem transportlemma_comp_lit (h𝔇 : 𝔇.Alg) (a ξ : ℂ) (ha : a ∈ Problem26.KZ.Qbar)
    (hξ : ξ ∈ Problem26.KZ.Qbar) (hξ0 : ξ ≠ 0) (inv : Bool) (r₀ : ℝ) (hr₀ : 0 < r₀) (q : ℕ)
    (η : ∀ r, Hs (SC 𝔇 (rayS a ξ inv r)) 𝔇.D q)
    (hη : IsTransportCS 𝔇 (rayS a ξ inv) (Ioo 0 r₀) η) (ρ : ℝ → Form q 𝔇.N)
    (hρ : ∀ r ∈ Ioo 0 r₀, CompForm 𝔇 (rayS a ξ inv r) (ρ r))
    (hZ : ZCoeffsC 𝔇 ∅ (rayS a ξ inv) (Ioo 0 r₀) ρ) :
    InI q (fun r => perCS (ρ r) (η r)) := by
  obtain ⟨E, hE, hT⟩ := transportlemma_comp_sing 𝔇 h𝔇
  obtain ⟨r₁, hr₁, hr₁₀, hav⟩ := exists_avoid hE a ξ hξ0 inv hr₀
  have hsub : Ioo (0 : ℝ) r₁ ⊆ Ioo 0 r₀ := Ioo_subset_Ioo_right hr₁₀
  exact hT a ξ ha hξ hξ0 inv r₁ hr₁ hav q η (hη.mono hsub) ρ (fun r hr => hρ r (hsub hr))
    (ZCoeffsC.mono' hZ hsub)

end SemialgMoments.ArithVar.VarN.RayTop.Sing
