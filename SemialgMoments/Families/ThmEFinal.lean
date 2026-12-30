module

public import SemialgMoments.Families.CHApprox
public import SemialgMoments.Families.ThmEInput

/-!
# Theorem E with Lemma lattice proved

`theoremE`: Theorem E from `CertIndepHyp` alone, Lemma lattice being proved in `CHApprox`.
`fibPerFinHyp`: finiteness of fibre periods, hence **Theorem D** (`thmD_uncond`) and
**Corollary reducible** (`cor_reducible_uncond`) unconditionally.
-/

@[expose] public section
noncomputable section

open scoped PowerSeries Topology

namespace SemialgMoments.ThmE.Analytic

open SemialgMoments.ThmE.Concrete SemialgMoments.MG
open OAI.NumberTheory.Transcendence SemialgMoments.ArithVar SemialgMoments.ArithVar.VarN
  SemialgMoments.Monodromy Problem26

/-- **Theorem E**, from `CertIndepHyp` (Lemma lattice is proved). -/
theorem theoremE {Ω : Type} [Field Ω] [CharZero Ω] [Algebra ℂ Ω]
    (emb : ℂ⟦X⟧ →ₐ[ℂ] Ω) (hemb : Function.Injective emb) (hS : CertIndepHyp emb) :
    (Mf emb).LinearDisjoint ((algebraicClosure (Rf emb) Ω).restrictScalars (Kt emb)) ∧
      AlgClosedIn (Mf emb) :=
  theoremE_of_lattice emb hemb hS ArithVar.VarN.RayTop.latticeHyp

/-- Finiteness of fibre periods (off a countable set), unconditionally. -/
theorem fibPerFinHyp : FibPerFinHyp :=
  ArithVar.VarN.fibPerFin_of_CF ArithVar.VarN.RayTop.triGenHyp
    fun 𝔇 => ⟨∅, Set.countable_empty, fun s _ => ArithVar.VarN.RayTop.finCF 𝔇 s⟩

open SemialgMoments.DiffWr

variable {S : Set ℂ} (hS : S.Finite) {τ : ℝ}

local notation "FNτ" => FN (t₀ := (τ : ℂ)) hS
local notation "NRτ" => NR (τ : ℂ) hS
local notation "ιN" => algebraMap (NR (τ : ℂ) hS) (FN (t₀ := (τ : ℂ)) hS)

/-- **Theorem D**, unconditionally. -/
theorem thmD_uncond (h0S : (0 : ℂ) ∈ S) (hτ0 : 0 < τ) (hray : RayFree S τ)
    {q : ℕ} {M : ℕ → ℂ} (hM : HasPres (q + 1) M) (halg : ∀ m, M m ∈ KZ.Qbar)
    (hM0 : ∃ m, M m ≠ 0) {ρ : ℝ} (hτρ : τ < ρ) (hg : PSEval.AbsConv (PowerSeries.mk M) ρ)
    (x : NRτ) (hx : rep (x : O S (τ : ℂ)) =ᶠ[𝓝 (τ : ℂ)] PSEval.eval (PowerSeries.mk M))
    (V : Submodule ℂ FNτ)
    (hspan : V = Submodule.span ℂ (Set.range fun γ : Γ S (τ : ℂ) => γ • ιN x)) :
    Submodule.span ℂ (Set.range fun γ : Γ S (τ : ℂ) => γ • ιN x - ιN x) ≠ V ∧
      ∀ U : Submodule ℂ FNτ, DiffWr.Inv (Γ := Γ S (τ : ℂ)) V U → U ≠ V →
        U ≤ Submodule.span ℂ (Set.range fun γ : Γ S (τ : ℂ) => γ • ιN x - ιN x) :=
  thmD_fib hS fibPerFinHyp h0S hτ0 hray hM halg hM0 hτρ hg x hx V hspan

/-- **Corollary reducible**, unconditionally. -/
theorem cor_reducible_uncond (h0S : (0 : ℂ) ∈ S) (hτ0 : 0 < τ)
    (hray : RayFree S τ) {q : ℕ} {M : ℕ → ℂ} (hM : HasPres (q + 1) M)
    (halg : ∀ m, M m ∈ KZ.Qbar) {ρ : ℝ} (hτρ : τ < ρ)
    (hg : PSEval.AbsConv (PowerSeries.mk M) ρ) (x : NRτ)
    (hx : rep (x : O S (τ : ℂ)) =ᶠ[𝓝 (τ : ℂ)] PSEval.eval (PowerSeries.mk M))
    (V : Submodule ℂ FNτ)
    (hspan : V = Submodule.span ℂ (Set.range fun γ : Γ S (τ : ℂ) => γ • ιN x))
    (hcr : ∀ U : Submodule ℂ FNτ, DiffWr.Inv (Γ := Γ S (τ : ℂ)) V U →
      ∃ C : Submodule ℂ FNτ, DiffWr.Inv (Γ := Γ S (τ : ℂ)) V C ∧ U ⊓ C = ⊥ ∧ U ⊔ C = V) :
    ιN x ∈ Set.range (ψ hS (τ := τ)) :=
  cor_reducible_fib hS fibPerFinHyp h0S hτ0 hray hM halg hτρ hg x hx V hspan hcr

end SemialgMoments.ThmE.Analytic
