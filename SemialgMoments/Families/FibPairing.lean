module

public import SemialgMoments.Families.FibStokes

/-!
# The period pairing on `H_q(F_s, F_s ∩ D)` for smooth chains

Appendix "Integration over transported chains": the residue form vanishes on chains in `D`, so it
pairs with relative homology.

* `resDens_eq_zero_of_face`: at a point where the map stays in a face `{z_i = ε}` of `D` and
  `F_s` is transversal to that face (`∂_m U ≠ 0` for some `m ≠ i`), the residue density
  vanishes;
* `fibPerC_eq_zero_of_face`: a chain of cubes, each in a transversal face, has fibre period `0`;
* **`fibPerC_eq_of_homologous`**: if `Z - Z' = ∂e + R` with `e` a smooth chain in `F_s ∩ Y` and
  `R` a smooth chain in transversal faces of `D`, then `fibPerC Z = fibPerC Z'`.
-/

@[expose] public section
noncomputable section

open Set Filter Topology Matrix MeasureTheory

namespace SemialgMoments.ArithVar.VarN

open CubeDatum LerayCalc ExplLift

variable (𝔇 : CubeDatum)

theorem resDens_eq_zero_of_face {c : Cub 𝔇.q 𝔇.N} {x : Fin 𝔇.q → ℝ} {s ε : ℂ}
    (hcd : DifferentiableAt ℝ c x)
    (hF : ∀ᶠ x' in 𝓝 x, c x' ∈ 𝔇.Y ∧ MvPolynomial.eval (c x') 𝔇.U = s)
    (i : Fin (𝔇.q + 1)) (hi : ∀ᶠ x' in 𝓝 x, 𝔇.z (c x') i = ε)
    {m : Fin (𝔇.q + 1)} (hmi : m ≠ i) (hm : grad 𝔇 (c x) m ≠ 0) : resDens 𝔇 c x = 0 := by
  have hg0 : grad 𝔇 (c x) ≠ 0 := fun h => hm (congrFun h m)
  have hgs : gradSq 𝔇 (c x) ≠ 0 := (grad_ne_zero_iff 𝔇 _).1 hg0
  unfold resDens
  refine mul_eq_zero.2 (Or.inr ?_)
  set v₀ : Fin (𝔇.q + 1) → ℂ := Pi.single m (grad 𝔇 (c x) m)⁻¹
  have hv₀ : ∑ k, grad 𝔇 (c x) k * v₀ k = 1 := by
    simp [v₀, Pi.single_apply, hm]
  have hcol : ∀ k j, fderiv ℝ (fun x' => 𝔇.z (c x') k) x (Pi.single j 1) =
      fderiv ℝ c x (Pi.single j 1) (Fin.castAdd 𝔇.k k) := fun k j => fderiv_coord hcd _ _
  have hC : ∀ j : Fin 𝔇.q, ∑ k, grad 𝔇 (c x) k *
      fderiv ℝ (fun x' => 𝔇.z (c x') k) x (Pi.single j 1) = 0 := by
    intro j
    have h1 := polyD_U_of_mem_Y 𝔇 hcd (hF.mono fun _ h => h.1) (Pi.single j 1)
    have h2 : polyD 𝔇.U (c x) (fderiv ℝ c x (Pi.single j 1)) = 0 := by
      rw [← fderiv_eval_comp _ hcd]
      have : (fun x' => MvPolynomial.eval (c x') 𝔇.U) =ᶠ[𝓝 x] fun _ => s := hF.mono fun _ h => h.2
      rw [this.fderiv_eq]; simp
    rw [h2] at h1
    simp_rw [hcol]
    rw [h1]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  rw [det_cases_scale (grad 𝔇 (c x)) hg0 _ v₀ _ hv₀ hC, sum_grad_vres 𝔇 hgs, one_mul]
  refine Matrix.det_eq_zero_of_row_eq_zero i fun j => ?_
  refine Fin.cases ?_ (fun j => ?_) j
  · simp [v₀, Pi.single_apply, hmi.symm]
  · simp only [Matrix.of_apply, Fin.cases_succ]
    have hi' : (fun x' => 𝔇.z (c x') i) =ᶠ[𝓝 x] fun _ => ε := hi
    rw [hi'.fderiv_eq]; simp

/-- Each cube maps `[0,1]^q` into one face `{z_i = ε}` of `D` inside `F_s ∩ Y`, transversally. -/
def InTransFace (s : ℂ) (c : Cub 𝔇.q 𝔇.N) : Prop :=
  ContDiff ℝ 2 c ∧ ∃ (i : Fin (𝔇.q + 1)) (ε : ℂ), ∀ x ∈ cube 𝔇.q,
    c x ∈ 𝔇.Y ∧ MvPolynomial.eval (c x) 𝔇.U = s ∧ 𝔇.z (c x) i = ε ∧
      ∃ m, m ≠ i ∧ grad 𝔇 (c x) m ≠ 0

theorem integral_resDens_face {s : ℂ} {c : Cub 𝔇.q 𝔇.N} (hc : InTransFace 𝔇 s c) :
    ∫ x in cube 𝔇.q, resDens 𝔇 c x = 0 := by
  obtain ⟨hcs, i, ε, h⟩ := hc
  set B : Set (Fin 𝔇.q → ℝ) :=
    Set.pi univ fun j => Ioo ((0 : Fin 𝔇.q → ℝ) j) ((1 : Fin 𝔇.q → ℝ) j)
  have hBo : IsOpen B := isOpen_set_pi finite_univ fun _ _ => isOpen_Ioo
  have hBc : B ⊆ cube 𝔇.q := fun x hx =>
    ⟨fun j => (hx j (mem_univ _)).1.le, fun j => (hx j (mem_univ _)).2.le⟩
  have hset : B =ᵐ[volume] Icc (0 : Fin 𝔇.q → ℝ) 1 := Measure.univ_pi_Ioo_ae_eq_Icc
  have hz : ∀ x ∈ B, resDens 𝔇 c x = 0 := fun x hx => by
    have hev : ∀ᶠ x' in 𝓝 x, x' ∈ cube 𝔇.q := Filter.eventually_of_mem (hBo.mem_nhds hx) hBc
    obtain ⟨m, hmi, hm⟩ := (h x (hBc hx)).2.2.2
    exact resDens_eq_zero_of_face 𝔇 ((hcs.differentiable (by simp)) x)
      (hev.mono fun x' hx' => ⟨(h x' hx').1, (h x' hx').2.1⟩) i
      (hev.mono fun x' hx' => (h x' hx').2.2.1) hmi hm
  rw [show cube 𝔇.q = Icc 0 1 from rfl, ← setIntegral_congr_set hset]
  rw [setIntegral_congr_fun hBo.measurableSet hz]
  simp

theorem fibPerC_eq_zero_of_face {s : ℂ} (R : Chain 𝔇.q 𝔇.N)
    (hR : ∀ c ∈ R.support, InTransFace 𝔇 s c) : fibPerC 𝔇 R = 0 := by
  unfold fibPerC Finsupp.sum
  exact Finset.sum_eq_zero fun c hc => by
    show (R c : ℂ) * ∫ x in cube 𝔇.q, resDens 𝔇 c x = 0
    rw [integral_resDens_face 𝔇 (hR c hc), mul_zero]

/-- **Homologous smooth relative cycles have the same fibre period.** -/
theorem fibPerC_eq_of_homologous {s : ℂ} (Z Z' : Chain 𝔇.q 𝔇.N) (e : Chain (𝔇.q + 1) 𝔇.N)
    (R : Chain 𝔇.q 𝔇.N) (hZ : Z - Z' = bdry e + R)
    (he : ∀ c ∈ e.support, ContDiff ℝ 2 c ∧ ∀ x ∈ cube (𝔇.q + 1),
      c x ∈ 𝔇.Y ∧ MvPolynomial.eval (c x) 𝔇.U = s ∧ gradSq 𝔇 (c x) ≠ 0)
    (hR : ∀ c ∈ R.support, InTransFace 𝔇 s c) : fibPerC 𝔇 Z = fibPerC 𝔇 Z' := by
  have h := congrArg (fibPerC 𝔇) hZ
  rw [fibPerC_add, fibPerC_bdry_eq_zero 𝔇 s e he, fibPerC_eq_zero_of_face 𝔇 R hR, add_zero,
    sub_eq_add_neg, fibPerC_add, fibPerC_neg] at h
  linear_combination h

end SemialgMoments.ArithVar.VarN
