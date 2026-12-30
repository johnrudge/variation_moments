module

public import SemialgMoments.Families.FibPairing

/-!
# Fibre periods of families are fibre periods of chains

**`fibPer_eq_fibPerC`**: near the base point, the period `fibPer Φ s` of a smooth family of
relative cycles equals `fibPerC` of the cycle `Σ_j n_j Ψ_j(s, ·)` at `s`, as long as the cycle
avoids `∇_z U = 0`. So the germs `Afib` are pairings of the residue form with relative cycles
of the single fibre `F_s` (`fibPerC_eq_of_homologous`).
-/

@[expose] public section
noncomputable section

open Set Filter Topology MeasureTheory

namespace SemialgMoments.ArithVar.VarN

open CubeDatum

variable (𝔇 : CubeDatum)

/-- The fibre cycle of a family at `s`. -/
def CubeDatum.FibFam.cyc {𝔇 : CubeDatum} {s₀ : ℂ} (Φ : 𝔇.FibFam s₀) (s : ℂ) : Chain 𝔇.q 𝔇.N :=
  ∑ j, Φ.coef j • Finsupp.single (Φ.Ψ j s) (1 : ℤ)

theorem fibPer_eq_fibPerC {s₀ : ℂ} (Φ : 𝔇.FibFam s₀) :
    ∀ᶠ s in 𝓝 s₀, (∀ j, ∀ x ∈ cube 𝔇.q, gradSq 𝔇 (Φ.Ψ j s x) ≠ 0) →
      𝔇.fibPer Φ s = fibPerC 𝔇 (Φ.cyc s) := by
  filter_upwards [Φ.mem.eventually_nhds] with s hs hg
  rw [CubeDatum.FibFam.cyc, fibPerC_sum, fibPer]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [fibPerC_zsmul, fibPerC_single, Int.cast_one, one_mul]
  congr 1
  set B : Set (Fin 𝔇.q → ℝ) :=
    Set.pi univ fun i => Ioo ((0 : Fin 𝔇.q → ℝ) i) ((1 : Fin 𝔇.q → ℝ) i)
  have hBo : IsOpen B := isOpen_set_pi finite_univ fun _ _ => isOpen_Ioo
  have hBc : B ⊆ cube 𝔇.q := fun x hx =>
    ⟨fun i => (hx i (mem_univ _)).1.le, fun i => (hx i (mem_univ _)).2.le⟩
  have hset : B =ᵐ[volume] Icc (0 : Fin 𝔇.q → ℝ) 1 := Measure.univ_pi_Ioo_ae_eq_Icc
  have hsm := Φ.smooth j
  have hd : Differentiable ℝ (fun w : ℂ × (Fin 𝔇.q → ℝ) => Φ.Ψ j w.1 w.2) :=
    hsm.differentiable (by simp)
  have heq : ∀ x ∈ B, 𝔇.fibDens (Φ.Ψ j) s x = resDens 𝔇 (Φ.Ψ j s) x := fun x hx => by
    refine fibDens_eq_resDens 𝔇 ?_ ?_ ?_ ?_ (hg j x (hBc hx))
    · have h1 : DifferentiableAt ℝ (fun s' : ℂ => (s', x)) s :=
        differentiableAt_id.prodMk (differentiableAt_const x)
      exact (hd (s, x)).comp s h1
    · have h1 : DifferentiableAt ℝ (fun x' : Fin 𝔇.q → ℝ => (s, x')) x :=
        (differentiableAt_const s).prodMk differentiableAt_id
      exact (hd (s, x)).comp x h1
    · exact hs.mono fun s' h => h j x (hBc hx)
    · exact Filter.eventually_of_mem (hBo.mem_nhds hx) fun x' hx' => hs.self_of_nhds j x' (hBc hx')
  rw [show cube 𝔇.q = Icc 0 1 from rfl, ← setIntegral_congr_set hset, ← setIntegral_congr_set hset]
  exact setIntegral_congr_fun hBo.measurableSet heq

end SemialgMoments.ArithVar.VarN
