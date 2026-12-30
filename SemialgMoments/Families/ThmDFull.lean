module

public import SemialgMoments.Families.ThmEFinal
public import SemialgMoments.Families.MG1Input
public import SemialgMoments.Families.DiffDesc
public import SemialgMoments.Families.CHApprox

/-!
# Theorem D and Corollary reducible, with the data of Lemma mg(1)

`thmD_uncond` and `cor_reducible_uncond` are stated for any finite algebraic `Σ ∋ 0`, any ray-free
`τ > 0` and the germ `x` of `G` at `τ`. Here these data are produced (Lemma mg(1)), so the
statements apply to every algebraic sequence with a presentation of any dimension `n`.
-/

@[expose] public section
noncomputable section

open scoped PowerSeries Topology

namespace SemialgMoments.ThmE.Analytic

open SemialgMoments.ThmE.Concrete SemialgMoments.MG
open OAI.NumberTheory.Transcendence SemialgMoments.ArithVar SemialgMoments.ArithVar.VarN
open SemialgMoments.Monodromy SemialgMoments.PSEval SemialgMoments.DiffWr

theorem hasPres_succ_of_le {n : ℕ} {M : ℕ → ℂ} (h : HasPres n M) : HasPres (n + 1) M := by
  obtain ⟨P, hN, hM⟩ := h
  exact ⟨P, fun i => (hN i).trans (Nat.le_succ n), hM⟩

/-- The data: `Σ`, `τ` and the germ `x` of `G` at `τ`. -/
theorem exists_germ_data {n : ℕ} {M : ℕ → ℂ} (hM : HasPres n M) :
    ∃ (S : Set ℂ) (hS : S.Finite) (τ : ℝ) (ρ : ℝ) (x : NR (τ : ℂ) hS),
      (0 : ℂ) ∈ S ∧ (∀ p ∈ S, IsAlgebraic ℚ p) ∧ 0 < τ ∧ RayFree S τ ∧ τ < ρ ∧
      AbsConv (PowerSeries.mk M) ρ ∧
      rep (x : O S (τ : ℂ)) =ᶠ[𝓝 (τ : ℂ)] eval (PowerSeries.mk M) := by
  obtain ⟨S, hS, τ, hτ, hray, h0S, hSa, ρ, hρ, hall⟩ :=
    common_CR (fun _ : Unit => PowerSeries.mk M) (fun _ => mk_mem_CR hM)
  have hτρ : τ < ρ := by rwa [Complex.norm_real, Real.norm_of_nonneg hτ.le] at hρ
  exact ⟨S, hS, τ, ρ, sumN hS hρ ⟨_, hall ()⟩, h0S, hSa, hτ, hray, hτρ, (hall ()).1,
    sumN_spec hS hρ ⟨_, hall ()⟩⟩

/-- **Theorem D.** For a sequence of algebraic numbers, not all zero, with a presentation (of any
dimension), with `V` the span of the continuations of `G` and `W` that of the branch differences:
`W ≠ V`, and every invariant proper subspace of `V` lies in `W`. -/
theorem thmD_full {n : ℕ} {M : ℕ → ℂ} (hM : HasPres n M) (halg : ∀ m, M m ∈ Problem26.KZ.Qbar)
    (hM0 : ∃ m, M m ≠ 0) :
    ∃ (S : Set ℂ) (hS : S.Finite) (τ : ℝ) (x : NR (τ : ℂ) hS),
      (0 : ℂ) ∈ S ∧ (∀ p ∈ S, IsAlgebraic ℚ p) ∧ 0 < τ ∧ RayFree S τ ∧
      rep (x : O S (τ : ℂ)) =ᶠ[𝓝 (τ : ℂ)] eval (PowerSeries.mk M) ∧
      Submodule.span ℂ (Set.range fun γ : Γ S (τ : ℂ) =>
          γ • algebraMap (NR (τ : ℂ) hS) (FN (t₀ := (τ : ℂ)) hS) x -
            algebraMap (NR (τ : ℂ) hS) (FN (t₀ := (τ : ℂ)) hS) x) ≠
        Submodule.span ℂ (Set.range fun γ : Γ S (τ : ℂ) =>
          γ • algebraMap (NR (τ : ℂ) hS) (FN (t₀ := (τ : ℂ)) hS) x) ∧
      ∀ U : Submodule ℂ (FN (t₀ := (τ : ℂ)) hS),
        Inv (Γ := Γ S (τ : ℂ)) (Submodule.span ℂ (Set.range fun γ : Γ S (τ : ℂ) =>
          γ • algebraMap (NR (τ : ℂ) hS) (FN (t₀ := (τ : ℂ)) hS) x)) U →
        U ≠ Submodule.span ℂ (Set.range fun γ : Γ S (τ : ℂ) =>
          γ • algebraMap (NR (τ : ℂ) hS) (FN (t₀ := (τ : ℂ)) hS) x) →
        U ≤ Submodule.span ℂ (Set.range fun γ : Γ S (τ : ℂ) =>
          γ • algebraMap (NR (τ : ℂ) hS) (FN (t₀ := (τ : ℂ)) hS) x -
            algebraMap (NR (τ : ℂ) hS) (FN (t₀ := (τ : ℂ)) hS) x) := by
  obtain ⟨S, hS, τ, ρ, x, h0S, hSa, hτ, hray, hτρ, hg, hx⟩ := exists_germ_data hM
  have hM' : HasPres (n + 1) M := hasPres_succ_of_le hM
  obtain ⟨h1, h2⟩ := thmD_uncond hS h0S hτ hray hM' halg hM0 hτρ hg x hx _ rfl
  exact ⟨S, hS, τ, x, h0S, hSa, hτ, hray, hx, h1, h2⟩

/-- **Corollary reducible.** For an algebraic sequence with a presentation, if the monodromy
representation on `V` is completely reducible then the germ of `G` is rational. -/
theorem cor_reducible_full {n : ℕ} {M : ℕ → ℂ} (hM : HasPres n M) (halg : ∀ m, M m ∈ Problem26.KZ.Qbar) :
    ∃ (S : Set ℂ) (hS : S.Finite) (τ : ℝ) (x : NR (τ : ℂ) hS),
      (0 : ℂ) ∈ S ∧ (∀ p ∈ S, IsAlgebraic ℚ p) ∧ 0 < τ ∧ RayFree S τ ∧
      rep (x : O S (τ : ℂ)) =ᶠ[𝓝 (τ : ℂ)] eval (PowerSeries.mk M) ∧
      ((∀ U : Submodule ℂ (FN (t₀ := (τ : ℂ)) hS),
        Inv (Γ := Γ S (τ : ℂ)) (Submodule.span ℂ (Set.range fun γ : Γ S (τ : ℂ) =>
          γ • algebraMap (NR (τ : ℂ) hS) (FN (t₀ := (τ : ℂ)) hS) x)) U →
        ∃ C : Submodule ℂ (FN (t₀ := (τ : ℂ)) hS),
          Inv (Γ := Γ S (τ : ℂ)) (Submodule.span ℂ (Set.range fun γ : Γ S (τ : ℂ) =>
            γ • algebraMap (NR (τ : ℂ) hS) (FN (t₀ := (τ : ℂ)) hS) x)) C ∧ U ⊓ C = ⊥ ∧
          U ⊔ C = Submodule.span ℂ (Set.range fun γ : Γ S (τ : ℂ) =>
            γ • algebraMap (NR (τ : ℂ) hS) (FN (t₀ := (τ : ℂ)) hS) x)) →
        algebraMap (NR (τ : ℂ) hS) (FN (t₀ := (τ : ℂ)) hS) x ∈ Set.range (ψ hS (τ := τ))) := by
  obtain ⟨S, hS, τ, ρ, x, h0S, hSa, hτ, hray, hτρ, hg, hx⟩ := exists_germ_data hM
  have hM' : HasPres (n + 1) M := hasPres_succ_of_le hM
  exact ⟨S, hS, τ, x, h0S, hSa, hτ, hray, hx, fun hcr =>
    cor_reducible_uncond hS h0S hτ hray hM' halg hτρ hg x hx _ rfl hcr⟩

end SemialgMoments.ThmE.Analytic

namespace SemialgMoments.ThmE.Analytic

open SemialgMoments.ThmE.Concrete SemialgMoments.MG Problem26 Polynomial
open OAI.NumberTheory.Transcendence SemialgMoments.ArithVar SemialgMoments.ArithVar.VarN
open SemialgMoments.Monodromy SemialgMoments.PSEval SemialgMoments.DiffWr

/-- A finite-dimensional `ℚ`-span has a finite-dimensional `ℂ`-span. -/
theorem fd_span_C_of_Q {F : Type*} [Field F] [CharZero F] [Algebra ℂ F] {ι : Type*} (f : ι → F)
    (h : FiniteDimensional ℚ (Submodule.span ℚ (Set.range f))) :
    FiniteDimensional ℂ (Submodule.span ℂ (Set.range f)) := by
  obtain ⟨s, hs⟩ := (Submodule.fg_iff_finiteDimensional _).2 h
  have hle : Submodule.span ℂ (Set.range f) ≤ Submodule.span ℂ (s : Set F) := by
    rw [Submodule.span_le]
    intro z hz
    have hz' : z ∈ Submodule.span ℚ (s : Set F) := hs ▸ Submodule.subset_span hz
    exact Submodule.span_le_restrictScalars ℚ ℂ _ hz'
  exact Submodule.finiteDimensional_of_le hle

/-- **Lemma descent.** For an algebraic sequence with a presentation, `V` is finite dimensional
(Lemma lattice) and `L_V`, `L_{rad V}` have coefficients in `ℚ̄(t)`. -/
theorem descent_full {n : ℕ} {M : ℕ → ℂ} (hM : HasPres n M) (halg : ∀ m, M m ∈ KZ.Qbar) :
    ∃ (S : Set ℂ) (hS : S.Finite) (τ : ℝ) (x : NR (τ : ℂ) hS) (ht₀ : (τ : ℂ) ∉ S),
      (0 : ℂ) ∈ S ∧ (∀ p ∈ S, IsAlgebraic ℚ p) ∧ 0 < τ ∧ RayFree S τ ∧
      rep (x : O S (τ : ℂ)) =ᶠ[𝓝 (τ : ℂ)] eval (PowerSeries.mk M) ∧
      ∃ _ : FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun γ : Γ S (τ : ℂ) =>
          γ • algebraMap (NR (τ : ℂ) hS) (FN (t₀ := (τ : ℂ)) hS) x)),
      ∃ hV : Inv (Γ := Γ S (τ : ℂ)) (Submodule.span ℂ (Set.range fun γ : Γ S (τ : ℂ) =>
          γ • algebraMap (NR (τ : ℂ) hS) (FN (t₀ := (τ : ℂ)) hS) x))
          (Submodule.span ℂ (Set.range fun γ : Γ S (τ : ℂ) =>
          γ • algebraMap (NR (τ : ℂ) hS) (FN (t₀ := (τ : ℂ)) hS) x)),
      ∀ U, ∀ hU : Inv (Γ := Γ S (τ : ℂ)) (Submodule.span ℂ (Set.range fun γ : Γ S (τ : ℂ) =>
          γ • algebraMap (NR (τ : ℂ) hS) (FN (t₀ := (τ : ℂ)) hS) x)) U,
        (U = Submodule.span ℂ (Set.range fun γ : Γ S (τ : ℂ) =>
          γ • algebraMap (NR (τ : ℂ) hS) (FN (t₀ := (τ : ℂ)) hS) x) ∨
          U = rad (Γ := Γ S (τ : ℂ)) (Submodule.span ℂ (Set.range fun γ : Γ S (τ : ℂ) =>
          γ • algebraMap (NR (τ : ℂ) hS) (FN (t₀ := (τ : ℂ)) hS) x))) → ∀ k,
        ∃ p q : ℂ[X], q ≠ 0 ∧ (∀ i, p.coeff i ∈ KZ.Qbar) ∧ (∀ i, q.coeff i ∈ KZ.Qbar) ∧
          (LU (actHyp hS ht₀) U hU).coeff k =
            algebraMap ℂ[X] (RatFunc ℂ) p / algebraMap ℂ[X] (RatFunc ℂ) q := by
  obtain ⟨S, hS, τ, hτ, hray, h0S, hSa, ρ, hρ, hall⟩ :=
    common_CR (fun _ : Unit => PowerSeries.mk M) (fun _ => mk_mem_CR hM)
  set x := sumN hS hρ ⟨_, hall ()⟩
  have ht₀ : (τ : ℂ) ∉ S := hray τ hτ le_rfl
  have hQ := ArithVar.VarN.RayTop.latticeHyp S hS τ hτ hray h0S hSa n M hM ρ hρ (hall ())
  haveI hfd := fd_span_C_of_Q _ hQ
  have hx := sumN_spec hS hρ ⟨_, hall ()⟩
  have halg' : ∀ k, PowerSeries.coeff k (PowerSeries.mk M) ∈ KZ.Qbar := fun k => by
    rw [PowerSeries.coeff_mk]; exact halg k
  obtain ⟨hV, h⟩ := descent_coeff hS ht₀ hρ (hall ()).1 halg' x hx _ rfl
  exact ⟨S, hS, τ, x, ht₀, h0S, hSa, hτ, hray, hx, hfd, hV, h⟩

end SemialgMoments.ThmE.Analytic

end
