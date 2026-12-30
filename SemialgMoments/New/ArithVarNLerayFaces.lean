module

public import SemialgMoments.New.ArithVarNLerayCalc

/-!
# Periods of chains in the faces vanish

`LerayFaces.per_eq_zero_of_suppIn_D`: if every cube of `d` is smooth and maps `[0,1]^p` into
`D = Y ∩ {z_i ∈ {0,1}}`, then `per d s = 0` for every `s`.

Proof (Baire): let `c` be such a cube and `M(x)` the complex Jacobian matrix of `z ∘ c`.  If
`det M(x₀) ≠ 0` at an interior point `x₀`, then `W = int(cube) ∩ {det M ≠ 0}` is open and
nonempty, and the closed sets `{z_k ∘ c = 0}`, `{z_k ∘ c = 1}`, `Wᶜ` cover `ℝ^p`.  By Baire the
union of their interiors is dense, so some `{z_k ∘ c = ε}` has an interior point `y ∈ W`; near
`y`, `z_k ∘ c` is constant, so row `k` of `M(y)` vanishes and `det M(y) = 0`, a contradiction.
Hence the density of the period vanishes on the open cube, and the boundary of the cube is null.
-/

@[expose] public section
noncomputable section

open Filter Topology Metric Set MeasureTheory

namespace SemialgMoments.ArithVar.VarN

namespace LerayFaces

variable (𝔇 : CubeDatum)

/-- The Jacobian matrix of `z ∘ c`. -/
def jac (c : Cub (𝔇.q + 1) 𝔇.N) (x : Fin (𝔇.q + 1) → ℝ) :
    Matrix (Fin (𝔇.q + 1)) (Fin (𝔇.q + 1)) ℂ :=
  Matrix.of fun i j : Fin (𝔇.q + 1) => fderiv ℝ (fun x' => 𝔇.z (c x') i) x (Pi.single j 1)

theorem continuous_det_jac {c : Cub (𝔇.q + 1) 𝔇.N} (hc : ContDiff ℝ (⊤ : ℕ∞) c) :
    Continuous fun x => (jac 𝔇 c x).det := by
  refine Continuous.matrix_det (continuous_pi fun i => continuous_pi fun j => ?_)
  have hz : ContDiff ℝ (⊤ : ℕ∞) (fun x' => 𝔇.z (c x') i) :=
    (contDiff_apply ℝ ℂ (Fin.castAdd 𝔇.k i)).comp hc
  exact (hz.continuous_fderiv (by simp)).clm_apply continuous_const

/-- The Jacobian determinant of a smooth cube in `D` vanishes on the open cube. -/
theorem det_jac_eq_zero {c : Cub (𝔇.q + 1) 𝔇.N} (hc : ContDiff ℝ (⊤ : ℕ∞) c)
    (hD : ∀ x ∈ cube (𝔇.q + 1), c x ∈ 𝔇.D) {x₀ : Fin (𝔇.q + 1) → ℝ}
    (hx₀ : x₀ ∈ Set.pi univ fun _ => Ioo (0 : ℝ) 1) : (jac 𝔇 c x₀).det = 0 := by
  by_contra hne
  set W : Set (Fin (𝔇.q + 1) → ℝ) :=
    (Set.pi univ fun _ => Ioo (0 : ℝ) 1) ∩ {x | (jac 𝔇 c x).det ≠ 0} with hW
  have hWo : IsOpen W :=
    (isOpen_set_pi finite_univ fun _ _ => isOpen_Ioo).inter
      (isOpen_ne_fun (continuous_det_jac 𝔇 hc) continuous_const)
  have hzc : ∀ k, Continuous fun x => 𝔇.z (c x) k := fun k =>
    (continuous_apply (Fin.castAdd 𝔇.k k)).comp hc.continuous
  set f : Option (Fin (𝔇.q + 1) × Bool) → Set (Fin (𝔇.q + 1) → ℝ) := fun o =>
    match o with
    | none => Wᶜ
    | some (k, b) => {x | 𝔇.z (c x) k = if b then 1 else 0} with hf
  have hcl : ∀ o, IsClosed (f o) := by
    rintro (_ | ⟨k, b⟩)
    · exact hWo.isClosed_compl
    · exact isClosed_eq (hzc k) continuous_const
  have hcov : ⋃ o, f o = univ := by
    refine eq_univ_of_forall fun x => mem_iUnion.2 ?_
    by_cases hx : x ∈ W
    · have hxc : x ∈ cube (𝔇.q + 1) :=
        ⟨fun i => (hx.1 i (mem_univ _)).1.le, fun i => (hx.1 i (mem_univ _)).2.le⟩
      obtain ⟨k, hk⟩ := (hD x hxc).2
      rcases hk with hk | hk
      · exact ⟨some (k, false), by simp [hf, hk]⟩
      · exact ⟨some (k, true), by simp [hf, hk]⟩
    · exact ⟨none, hx⟩
  have hdense := dense_iUnion_interior_of_closed hcl hcov
  obtain ⟨y, hyW, hy⟩ := hdense.inter_open_nonempty W hWo ⟨x₀, hx₀, hne⟩
  obtain ⟨o, ho⟩ := mem_iUnion.1 hy
  rcases o with _ | ⟨k, b⟩
  · exact (interior_subset ho : y ∈ Wᶜ) hyW
  · have hev : (fun x' => 𝔇.z (c x') k) =ᶠ[𝓝 y] fun _ => (if b then 1 else 0 : ℂ) :=
      mem_interior_iff_mem_nhds.1 ho
    refine hyW.2 (Matrix.det_eq_zero_of_row_eq_zero k fun j => ?_)
    simp only [jac, Matrix.of_apply, hev.fderiv_eq]
    simp

theorem integral_perDens_eq_zero {c : Cub (𝔇.q + 1) 𝔇.N} (hc : ContDiff ℝ (⊤ : ℕ∞) c)
    (hD : ∀ x ∈ cube (𝔇.q + 1), c x ∈ 𝔇.D) (s : ℂ) :
    ∫ x in cube (𝔇.q + 1), 𝔇.perDens c s x = 0 := by
  have hae : (Set.pi univ fun _ => Ioo (0 : ℝ) 1) =ᵐ[volume]
      (Icc (0 : Fin (𝔇.q + 1) → ℝ) 1) := by
    have := Measure.univ_pi_Ioo_ae_eq_Icc (μ := fun _ : Fin (𝔇.q + 1) => (volume : Measure ℝ))
      (f := 0) (g := 1)
    simpa [← volume_pi] using this
  rw [cube, ← setIntegral_congr_set hae]
  refine setIntegral_eq_zero_of_forall_eq_zero fun x hx => ?_
  have := det_jac_eq_zero 𝔇 hc hD hx
  simp only [jac] at this
  simp only [CubeDatum.perDens, this, mul_zero]

theorem per_eq_zero_of_suppIn_D (d : Chain (𝔇.q + 1) 𝔇.N) (hd : SuppIn d 𝔇.D) (s : ℂ) :
    𝔇.per d s = 0 := by
  rw [LerayCalc.per_eq_sum]
  refine Finset.sum_eq_zero fun c hc => ?_
  rw [integral_perDens_eq_zero 𝔇 (hd c hc).1 (hd c hc).2 s, mul_zero]

end LerayFaces

end SemialgMoments.ArithVar.VarN
