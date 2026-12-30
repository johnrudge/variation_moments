module

public import SemialgMoments.Families.MGAny
public import SemialgMoments.Families.ThmDFull
public import SemialgMoments.Families.LatticeLit

/-!
# Section branch for every admissible `Σ`

variation.tex states Theorem D, Corollary reducible and the lemmas of Section `branch` for any
finite `Σ ∋ 0, ∞` such that `G` continues along every path in `ℂ ∖ Σ` from the disc of
convergence, and any base point `t₀ > 0` of the disc with `(0, t₀] ∩ Σ = ∅`. Here `Σ = S ∪ {∞}`
with `S` an arbitrary finite subset of `ℂ`, and "`G` continues off `Σ`" is a germ
`φ ∈ O S t₀` of `G` (continuable along every path off `S`). By `nilsCond_any` such a `φ` lies in
the Nilsson ring `NR`, so the results proved for `NR` apply.

* `thmD_any`, `cor_reducible_any` (Theorem D, Corollary reducible);
* `lattice_any`, `idempotent_any` (Lemmas lattice, idempotent);
* `descent_any` (Lemma descent).
-/

@[expose] public section
noncomputable section

open scoped PowerSeries Topology
open Polynomial

namespace SemialgMoments.ThmE.Analytic

open SemialgMoments.ThmE.Concrete SemialgMoments.MG
open OAI.NumberTheory.Transcendence SemialgMoments.ArithVar SemialgMoments.ArithVar.VarN
open SemialgMoments.Monodromy SemialgMoments.PSEval SemialgMoments.DiffWr

variable {S : Set ℂ} (hS : S.Finite) {τ : ℝ}

local notation "FNτ" => FN (t₀ := (τ : ℂ)) hS
local notation "NRτ" => NR (τ : ℂ) hS
local notation "ιN" => algebraMap (NR (τ : ℂ) hS) (FN (t₀ := (τ : ℂ)) hS)

/-- The admissible germ as an element of `NR`. -/
theorem exists_nr {n : ℕ} {M : ℕ → ℂ} (hM : HasPres n M) {ρ : ℝ}
    (hG : ∀ t : ℂ, ‖t‖ < ρ → HasSum (fun m => M m * t ^ m) (∑' m, M m * t ^ m))
    (hτ : 0 < τ) (hτρ : τ < ρ) (φ : O S (τ : ℂ))
    (hφ : rep φ =ᶠ[𝓝 (τ : ℂ)] fun z => ∑' m, M m * z ^ m) :
    ∃ x : NRτ, (x : O S (τ : ℂ)) = φ ∧
      rep (x : O S (τ : ℂ)) =ᶠ[𝓝 (τ : ℂ)] eval (PowerSeries.mk M) ∧
      ∃ ρ' : ℝ, τ < ρ' ∧ AbsConv (PowerSeries.mk M) ρ' := by
  have hτn : ‖(τ : ℂ)‖ = τ := by rw [Complex.norm_real, Real.norm_of_nonneg hτ.le]
  have ht : ‖(τ : ℂ)‖ < ρ := by rw [hτn]; exact hτρ
  refine ⟨⟨φ, nilsCond_any hM hS hG ht φ hφ⟩, rfl,
    hφ.trans (Filter.Eventually.of_forall fun t => (eval_mk M t).symm), (τ + ρ) / 2,
    by linarith, absConv_of_hasSum (by linarith) (by linarith) hG⟩

/-- **Theorem D** for every admissible `Σ = S ∪ {∞}` and base point `τ`: with `V` the span of
the continuations of `G` along loops off `S` at `τ` and `W` that of the branch differences,
`W ≠ V`, and every invariant proper subspace of `V` lies in `W`. -/
theorem thmD_any {n : ℕ} {M : ℕ → ℂ} (hM : HasPres n M) (halg : ∀ m, M m ∈ Problem26.KZ.Qbar)
    (hM0 : ∃ m, M m ≠ 0) (h0S : (0 : ℂ) ∈ S) {ρ : ℝ}
    (hG : ∀ t : ℂ, ‖t‖ < ρ → HasSum (fun m => M m * t ^ m) (∑' m, M m * t ^ m))
    (hτ : 0 < τ) (hτρ : τ < ρ) (hray : RayFree S τ) (φ : O S (τ : ℂ))
    (hφ : rep φ =ᶠ[𝓝 (τ : ℂ)] fun z => ∑' m, M m * z ^ m) :
    ∃ x : NRτ, (x : O S (τ : ℂ)) = φ ∧
      Submodule.span ℂ (Set.range fun γ : Γ S (τ : ℂ) => γ • ιN x - ιN x) ≠
        Submodule.span ℂ (Set.range fun γ : Γ S (τ : ℂ) => γ • ιN x) ∧
      ∀ U : Submodule ℂ FNτ,
        Inv (Γ := Γ S (τ : ℂ)) (Submodule.span ℂ (Set.range fun γ : Γ S (τ : ℂ) => γ • ιN x)) U →
        U ≠ Submodule.span ℂ (Set.range fun γ : Γ S (τ : ℂ) => γ • ιN x) →
        U ≤ Submodule.span ℂ (Set.range fun γ : Γ S (τ : ℂ) => γ • ιN x - ιN x) := by
  obtain ⟨x, hxφ, hx, ρ', hτρ', hg⟩ := exists_nr hS hM hG hτ hτρ φ hφ
  obtain ⟨h1, h2⟩ := thmD_uncond hS h0S hτ hray (hasPres_succ_of_le hM) halg hM0 hτρ' hg x hx _
    rfl
  exact ⟨x, hxφ, h1, h2⟩

/-- **Corollary reducible** for every admissible `Σ` and base point: if the monodromy
representation on `V` is completely reducible, the germ of `G` is rational. -/
theorem cor_reducible_any {n : ℕ} {M : ℕ → ℂ} (hM : HasPres n M)
    (halg : ∀ m, M m ∈ Problem26.KZ.Qbar) (h0S : (0 : ℂ) ∈ S) {ρ : ℝ}
    (hG : ∀ t : ℂ, ‖t‖ < ρ → HasSum (fun m => M m * t ^ m) (∑' m, M m * t ^ m))
    (hτ : 0 < τ) (hτρ : τ < ρ) (hray : RayFree S τ) (φ : O S (τ : ℂ))
    (hφ : rep φ =ᶠ[𝓝 (τ : ℂ)] fun z => ∑' m, M m * z ^ m) :
    ∃ x : NRτ, (x : O S (τ : ℂ)) = φ ∧
      ((∀ U : Submodule ℂ FNτ,
        Inv (Γ := Γ S (τ : ℂ)) (Submodule.span ℂ (Set.range fun γ : Γ S (τ : ℂ) => γ • ιN x)) U →
        ∃ C : Submodule ℂ FNτ,
          Inv (Γ := Γ S (τ : ℂ)) (Submodule.span ℂ (Set.range fun γ : Γ S (τ : ℂ) =>
            γ • ιN x)) C ∧ U ⊓ C = ⊥ ∧
          U ⊔ C = Submodule.span ℂ (Set.range fun γ : Γ S (τ : ℂ) => γ • ιN x)) →
        ιN x ∈ Set.range (ψ hS (τ := τ))) := by
  obtain ⟨x, hxφ, hx, ρ', hτρ', hg⟩ := exists_nr hS hM hG hτ hτρ φ hφ
  exact ⟨x, hxφ, fun hcr =>
    cor_reducible_uncond hS h0S hτ hray (hasPres_succ_of_le hM) halg hτρ' hg x hx _ rfl hcr⟩

/-- The series of `G` is in `CR` for every admissible `Σ`. -/
theorem mk_mem_CR_adm {n : ℕ} {M : ℕ → ℂ} (hM : HasPres n M) {ρ : ℝ}
    (hG : ∀ t : ℂ, ‖t‖ < ρ → HasSum (fun m => M m * t ^ m) (∑' m, M m * t ^ m))
    (hτ : 0 < τ) (hτρ : τ < ρ) (φ : O S (τ : ℂ))
    (hφ : rep φ =ᶠ[𝓝 (τ : ℂ)] fun z => ∑' m, M m * z ^ m) :
    ∃ (ρ' : ℝ) (hρ' : ‖(τ : ℂ)‖ < ρ'), PowerSeries.mk M ∈ CR (τ : ℂ) hS ρ' hρ' := by
  have hτn : ‖(τ : ℂ)‖ = τ := by rw [Complex.norm_real, Real.norm_of_nonneg hτ.le]
  have ht : ‖(τ : ℂ)‖ < ρ := by rw [hτn]; exact hτρ
  have h1 : ‖(τ : ℂ)‖ < (τ + ρ) / 2 := by rw [hτn]; linarith
  exact ⟨(τ + ρ) / 2, h1, mk_mem_CR_any hM hS hG ht φ hφ h1 (by linarith)⟩

/-- **Lemma lattice** for every admissible `Σ` and base point. -/
theorem lattice_any {n : ℕ} {M : ℕ → ℂ} (hM : HasPres n M) {ρ : ℝ}
    (hG : ∀ t : ℂ, ‖t‖ < ρ → HasSum (fun m => M m * t ^ m) (∑' m, M m * t ^ m))
    (hτ : 0 < τ) (hτρ : τ < ρ) (hray : RayFree S τ) (φ : O S (τ : ℂ))
    (hφ : rep φ =ᶠ[𝓝 (τ : ℂ)] fun z => ∑' m, M m * z ^ m) :
    ∃ (ρ' : ℝ) (hρ' : ‖(τ : ℂ)‖ < ρ') (hMk : PowerSeries.mk M ∈ CR (τ : ℂ) hS ρ' hρ'),
    ∃ (Λ : Type) (_ : AddCommGroup Λ) (act : Γ S (τ : ℂ) →* AddMonoid.End Λ) (ε : Λ →+ ℤ)
      (l₀ : Λ) (Pi_ : Λ →+ FNτ),
      AddGroup.FG Λ ∧ (∀ γ l, ε (act γ l) = ε l) ∧ ε l₀ = 1 ∧
      Pi_ l₀ = ιN (sumN hS hρ' ⟨_, hMk⟩) ∧ (∀ γ l, Pi_ (act γ l) = γ • Pi_ l) ∧
      (∀ l, ∃ ψ : NRτ, Pi_ l = ιN ψ) ∧
      (∀ γ, γ • ιN (sumN hS hρ' ⟨_, hMk⟩) = Pi_ (act γ l₀)) ∧
      FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun γ : Γ S (τ : ℂ) =>
        γ • ιN (sumN hS hρ' ⟨_, hMk⟩))) := by
  obtain ⟨ρ', hρ', hMk⟩ := mk_mem_CR_adm hS hM hG hτ hτρ φ hφ
  exact ⟨ρ', hρ', hMk, LatticeZ.lattice_lit hS (hray τ hτ le_rfl) hρ' hM hMk⟩

/-- **Lemma idempotent** for every admissible `Σ` and base point. -/
theorem idempotent_any {n : ℕ} {M : ℕ → ℂ} (hM : HasPres n M) {ρ : ℝ}
    (hG : ∀ t : ℂ, ‖t‖ < ρ → HasSum (fun m => M m * t ^ m) (∑' m, M m * t ^ m))
    (hτ : 0 < τ) (hτρ : τ < ρ) (hray : RayFree S τ) (φ : O S (τ : ℂ))
    (hφ : rep φ =ᶠ[𝓝 (τ : ℂ)] fun z => ∑' m, M m * z ^ m) :
    ∃ (ρ' : ℝ) (hρ' : ‖(τ : ℂ)‖ < ρ') (hMk : PowerSeries.mk M ∈ CR (τ : ℂ) hS ρ' hρ'),
    ∃ a : MonoidAlgebra ℚ (Γ S (τ : ℂ)), aug (Γ S (τ : ℂ)) a = 1 ∧
      act FNτ (Γ S (τ : ℂ)) a (ιN (sumN hS hρ' ⟨_, hMk⟩)) =
        ∑ g ∈ a.coeff.support, a.coeff g • (g • ιN (sumN hS hρ' ⟨_, hMk⟩)) ∧
      act FNτ (Γ S (τ : ℂ)) a (ιN (sumN hS hρ' ⟨_, hMk⟩)) ∈
        Submodule.span ℂ (Set.range fun γ : Γ S (τ : ℂ) => γ • ιN (sumN hS hρ' ⟨_, hMk⟩)) ∧
      ∀ γ : Γ S (τ : ℂ),
        γ • act FNτ (Γ S (τ : ℂ)) a (ιN (sumN hS hρ' ⟨_, hMk⟩)) -
          act FNτ (Γ S (τ : ℂ)) a (ιN (sumN hS hρ' ⟨_, hMk⟩)) ∈
          rad (Γ := Γ S (τ : ℂ))
            (Submodule.span ℂ (Set.range fun γ : Γ S (τ : ℂ) =>
              γ • ιN (sumN hS hρ' ⟨_, hMk⟩))) := by
  obtain ⟨ρ', hρ', hMk⟩ := mk_mem_CR_adm hS hM hG hτ hτρ φ hφ
  exact ⟨ρ', hρ', hMk, LatticeZ.idempotent_lit hS (hray τ hτ le_rfl) hρ' hM hMk⟩

theorem sumN_eq_adm {M : ℕ → ℂ} (φ : O S (τ : ℂ))
    (hφ : rep φ =ᶠ[𝓝 (τ : ℂ)] fun z => ∑' m, M m * z ^ m) {ρ' : ℝ} (hρ' : ‖(τ : ℂ)‖ < ρ')
    (hMk : PowerSeries.mk M ∈ CR (τ : ℂ) hS ρ' hρ') :
    ((sumN hS hρ' ⟨_, hMk⟩ : NRτ) : O S (τ : ℂ)) = φ := by
  apply Subtype.ext
  rw [← rep_coe ((sumN hS hρ' ⟨_, hMk⟩ : NRτ) : O S (τ : ℂ)), ← rep_coe φ]
  exact Filter.Germ.coe_eq.2 ((sumN_spec hS hρ' ⟨_, hMk⟩).trans
    ((hφ.trans (Filter.Eventually.of_forall fun t => (eval_mk M t).symm)).symm))

/-- **Lemma descent** for every admissible `Σ` and base point: `V` is finite dimensional, and the
operators `L_V`, `L_{rad V}` have coefficients in `ℚ̄(t)`. -/
theorem descent_any {n : ℕ} {M : ℕ → ℂ} (hM : HasPres n M) (halg : ∀ m, M m ∈ Problem26.KZ.Qbar) {ρ : ℝ}
    (hG : ∀ t : ℂ, ‖t‖ < ρ → HasSum (fun m => M m * t ^ m) (∑' m, M m * t ^ m))
    (hτ : 0 < τ) (hτρ : τ < ρ) (hray : RayFree S τ) (φ : O S (τ : ℂ))
    (hφ : rep φ =ᶠ[𝓝 (τ : ℂ)] fun z => ∑' m, M m * z ^ m) :
    ∃ x : NRτ, (x : O S (τ : ℂ)) = φ ∧
      ∃ _ : FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun γ : Γ S (τ : ℂ) => γ • ιN x)),
      ∃ hV : Inv (Γ := Γ S (τ : ℂ)) (Submodule.span ℂ (Set.range fun γ : Γ S (τ : ℂ) =>
          γ • ιN x)) (Submodule.span ℂ (Set.range fun γ : Γ S (τ : ℂ) => γ • ιN x)),
      ∀ U, ∀ hU : Inv (Γ := Γ S (τ : ℂ)) (Submodule.span ℂ (Set.range fun γ : Γ S (τ : ℂ) =>
          γ • ιN x)) U,
        (U = Submodule.span ℂ (Set.range fun γ : Γ S (τ : ℂ) => γ • ιN x) ∨
          U = rad (Γ := Γ S (τ : ℂ)) (Submodule.span ℂ (Set.range fun γ : Γ S (τ : ℂ) =>
            γ • ιN x))) → ∀ k,
        ∃ p q : ℂ[X], q ≠ 0 ∧ (∀ i, p.coeff i ∈ Problem26.KZ.Qbar) ∧ (∀ i, q.coeff i ∈ Problem26.KZ.Qbar) ∧
          (LU (actHyp hS (hray τ hτ le_rfl)) U hU).coeff k =
            algebraMap ℂ[X] (RatFunc ℂ) p / algebraMap ℂ[X] (RatFunc ℂ) q := by
  obtain ⟨ρ', hρ', hMk, hrest⟩ := lattice_any hS hM hG hτ hτρ hray φ hφ
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hfd⟩ := hrest
  set x := sumN hS hρ' ⟨_, hMk⟩
  have hx := sumN_spec hS hρ' ⟨_, hMk⟩
  have halg' : ∀ k, PowerSeries.coeff k (PowerSeries.mk M) ∈ Problem26.KZ.Qbar := fun k => by
    rw [PowerSeries.coeff_mk]; exact halg k
  haveI := hfd
  obtain ⟨hV, h⟩ := descent_coeff hS (hray τ hτ le_rfl) hρ' hMk.1 halg' x hx _ rfl
  exact ⟨x, sumN_eq_adm hS φ hφ hρ' hMk, hfd, hV, h⟩

end SemialgMoments.ThmE.Analytic
