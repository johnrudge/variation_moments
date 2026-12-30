module

public import SemialgMoments.ThmE.Analytic.RationalAtom
public import SemialgMoments.ThmE.Analytic.AlgOrbit
public import SemialgMoments.Monodromy.AlgSeries

/-!
# The data of Lemma complexdata for algebraic series

`atomData_alg`: a series with geometric coefficient bounds which is algebraic over `ℂ[t]` has the
data of Lemma complexdata. The sum is the algebraic germ of a separable annihilator; the finitely
many root germs at the base point span a space stable under continuation.
-/

@[expose] public section
noncomputable section

open Filter Topology Set Metric Complex
open scoped Classical PowerSeries

namespace SemialgMoments.ThmE.Analytic

open SemialgMoments.Monodromy SemialgMoments.PSEval SemialgMoments.ThmE.Concrete

/-- **Algebraic series.** -/
theorem atomData_alg {f : ℂ⟦X⟧} {C R : ℝ} (hR : 0 ≤ R) (hf : GBnd C R f)
    (halg : IsAlgebraic (Polynomial ℂ) f) : AtomData f := by
  obtain ⟨p, hsep, hp⟩ := exists_separable_annihilator halg
  set Sg : Set ℂ := (Regular p)ᶜ
  have hSg : Sg.Finite := finite_compl_regular hsep
  obtain ⟨τ₁, hτ₁, hτ₁le⟩ := exists_pos_le_fin (hSg.sdiff (t := {0}))
    (f := fun r => ‖r‖) fun r hr => norm_pos_iff.2 hr.2
  set τ := min τ₁ (1 / (2 * (R + 1)))
  have hτ : 0 < τ := lt_min hτ₁ (by positivity)
  have hray : ∀ s : ℝ, 0 < s → s < τ → (s : ℂ) ∉ Sg := fun s h0 h1 hs => by
    have := hτ₁le (s : ℂ) ⟨hs, by simpa using h0.ne'⟩
    rw [Complex.norm_real, Real.norm_of_nonneg h0.le] at this
    linarith [min_le_left τ₁ (1 / (2 * (R + 1)))]
  refine ⟨Sg, hSg, τ, hτ, hray, fun t₀ h0 h1 => ?_⟩
  have ht₀ : (t₀ : ℂ) ∉ Sg := hray t₀ h0 h1
  have hn : ‖(t₀ : ℂ)‖ = t₀ := by rw [Complex.norm_real, Real.norm_of_nonneg h0.le]
  set ρ := 2 * t₀
  have hρ : ‖(t₀ : ℂ)‖ < ρ := by rw [hn]; simp only [ρ]; linarith
  have hρR : ρ * R < 1 := by
    have h2 : t₀ < 1 / (2 * (R + 1)) := h1.trans_le (min_le_right _ _)
    rw [lt_div_iff₀ (by positivity)] at h2
    simp only [ρ]; nlinarith
  have hρ0 : 0 ≤ ρ := by simp only [ρ]; linarith
  have habs : AbsConv f ρ := hf.absConv hρ0 hρR hR
  have han : AnalyticAt ℂ (eval f) (t₀ : ℂ) :=
    analyticOnNhd_eval habs _ (mem_ball_zero_iff.2 hρ)
  have hroot : ∀ᶠ z in 𝓝 (t₀ : ℂ), (spec p z).eval (eval f z) = 0 := by
    filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hρ] with z hz
    exact spec_eval_eq_zero hp hρ0 habs hz.le
  set x : NR (t₀ : ℂ) hSg := algN hSg subset_rfl ht₀ han hroot
  have hx : rep (x : O Sg (t₀ : ℂ)) =ᶠ[𝓝 (t₀ : ℂ)] eval f :=
    rep_mk (cont_of_root subset_rfl ht₀ han hroot)
  have hmem : f ∈ CR (t₀ : ℂ) hSg ρ hρ := ⟨habs, x, hx⟩
  have hsum : sumN hSg hρ ⟨f, hmem⟩ = x := NR_ext hSg ((sumN_spec hSg hρ _).trans hx.symm)
  -- the root germs
  have hreg : (t₀ : ℂ) ∈ Regular p := not_not.1 ht₀
  have hxR : x ∈ RootN hSg p := by
    show ∀ᶠ z in 𝓝 (t₀ : ℂ), (spec p z).eval (rep (x : O Sg (t₀ : ℂ)) z) = 0
    filter_upwards [hx, hroot] with z h1 h2; rw [h1]; exact h2
  set L := (rootN_finite hSg hreg).toFinset
  set v : Fin L.card → NR (t₀ : ℂ) hSg := fun i => (L.equivFin.symm i : NR (t₀ : ℂ) hSg)
  have hv : ∀ ψ ∈ RootN hSg p, ψ ∈ cSpan hSg v := fun ψ hψ => by
    have hψL : ψ ∈ L := (Set.Finite.mem_toFinset _).2 hψ
    have := mem_cSpan hSg v (L.equivFin ⟨ψ, hψL⟩)
    simpa [v] using this
  refine ⟨ρ, hρ, hmem, L.card, v, by rw [hsum]; exact hv x hxR, fun γ i => ?_⟩
  refine hv _ (contEquivN_root hSg γ ?_)
  exact (Set.Finite.mem_toFinset _).1 (L.equivFin.symm i).2

/-- Furstenberg's theorem: diagonals of rational functions in two variables are algebraic. -/
def FurstenbergHyp : Prop :=
  ∀ P Q : MvPolynomial (Fin 2) ℂ, MvPolynomial.constantCoeff Q = 1 →
    IsAlgebraic (Polynomial ℂ) (diagSeries 2 P Q)

/-- The atomic hypothesis with the two-variable diagonals replaced by Furstenberg's theorem. -/
def AtomHyp₂ : Prop :=
  (∀ n, 1 ≤ n → ∀ f h : MvPolynomial (Fin n) ℂ, AtomData (momentSeries n f h)) ∧
    (∀ n, 3 ≤ n → ∀ P Q : MvPolynomial (Fin n) ℂ, MvPolynomial.constantCoeff Q = 1 →
      AtomData (diagSeries n P Q))

theorem atomHyp₁_of_atomHyp₂ (hF : FurstenbergHyp) (h₂ : AtomHyp₂) : AtomHyp₁ := by
  refine ⟨h₂.1, fun n hn P Q hQ => ?_⟩
  rcases Nat.lt_or_ge n 3 with h | h
  · obtain rfl : n = 2 := by omega
    exact atomData_alg (by positivity) (gbnd_diag P Q hQ) (hF P Q hQ)
  · exact h₂.2 n h P Q hQ

end SemialgMoments.ThmE.Analytic
