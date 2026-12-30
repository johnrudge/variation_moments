module

public import SemialgMoments.Families.CHRel
public import SemialgMoments.Families.TriGen

/-!
# Normalised cubical homology of the fibres

**`fgRel_fib`**: for every `s ∈ ℂ`, the normalised cubical homology over `ℤ` of the pair
`(F_s, D ∩ F_s)` is finitely generated in every degree. Both are semialgebraic sets (with real
parameters), hence of Mayer–Vietoris finite type (`SASpace.mvFinite`, from the cited
`SATopology`).
-/

@[expose] public section
noncomputable section

open Set
open OAI.NumberTheory.Transcendence.Geo OAI.NumberTheory.Transcendence.Geo.SA
open OAI.NumberTheory.Transcendence.Betti

namespace SemialgMoments.ArithVar.VarN.RayTop

open CubeDatum

local notation "Uℝ" => (Set.univ : Set ℝ)

variable (𝔇 : CubeDatum)

theorem sa_memF (s : ℂ) : SA Uℝ fun y : Fin 𝔇.N → ℂ => y ∈ 𝔇.F s := by
  have hs : SA Uℝ fun _ : Fin 𝔇.N → ℂ => s :=
    SA.complex_iff.2 ⟨SA.of_mem (mem_univ _), SA.of_mem (mem_univ _)⟩
  have hU : SA Uℝ fun y : Fin 𝔇.N → ℂ => MvPolynomial.eval y 𝔇.U :=
    sa_evalU 𝔇.U SA.self
  have hh : SA Uℝ fun y : Fin 𝔇.N → ℂ => MvPolynomial.eval y 𝔇.h :=
    sa_evalU 𝔇.h SA.self
  have he : ∀ i, SA Uℝ fun y : Fin 𝔇.N → ℂ => MvPolynomial.eval y (𝔇.eqs i) :=
    fun i => sa_evalU (𝔇.eqs i) SA.self
  simp only [CubeDatum.F, CubeDatum.Y, mem_inter_iff, Set.mem_ofPred_eq]
  sadef

theorem sa_memD : SA Uℝ fun y : Fin 𝔇.N → ℂ => y ∈ 𝔇.D := by
  have hh : SA Uℝ fun y : Fin 𝔇.N → ℂ => MvPolynomial.eval y 𝔇.h :=
    sa_evalU 𝔇.h SA.self
  have he : ∀ i, SA Uℝ fun y : Fin 𝔇.N → ℂ => MvPolynomial.eval y (𝔇.eqs i) :=
    fun i => sa_evalU (𝔇.eqs i) SA.self
  simp only [CubeDatum.D, CubeDatum.Y, CubeDatum.z, mem_inter_iff, Set.mem_ofPred_eq]
  sadef

/-- The faces inside the fibre, as a subset of the fibre. -/
def DF (s : ℂ) : Set ↥(𝔇.F s) := {x | x.1 ∈ 𝔇.D}

theorem mvFinite_F (s : ℂ) : MVFinite ↥(𝔇.F s) := by
  haveI : SATopology := SATopology.assembled
  haveI : SASpace Uℝ ↥(𝔇.F s) := SASpace.subtype (sa_memF 𝔇 s)
  exact SASpace.mvFinite Uℝ _

theorem mvFinite_DF (s : ℂ) : MVFinite ↥(DF 𝔇 s) := by
  haveI : SATopology := SATopology.assembled
  haveI : SASpace Uℝ ↥(𝔇.F s) := SASpace.subtype (sa_memF 𝔇 s)
  haveI : SASpace Uℝ ↥(DF 𝔇 s) := SASpace.subtype ((sa_memD 𝔇).comp SA.self.val)
  exact SASpace.mvFinite Uℝ _

/-- **Finite generation of the relative homology of the fibres.** -/
theorem fgRel_fib (s : ℂ) (q : ℕ) : CubHom.FGRel (DF 𝔇 s) q :=
  CubHom.fgRel_of_mvFinite _ (mvFinite_F 𝔇 s) (mvFinite_DF 𝔇 s) q

end SemialgMoments.ArithVar.VarN.RayTop
