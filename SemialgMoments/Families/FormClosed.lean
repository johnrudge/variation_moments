module

public import SemialgMoments.Families.FormStokes

/-!
# Closed forms on level sets, and forms vanishing on the faces

Let `X ⊆ ℂ^N` lie in a level set of polynomials `P_i` (for the complement pair `P = eqs`, for the
fibre pair `P = (eqs, U)`). Tangent vectors are the common kernel of the `dP_i`
(`TanP`).

* **`fPer_bdry_eq_zero_closed`**: if `ρ` is `C¹` near `X` and `dρ` vanishes on tangent frames at
  points of `X`, then `∫_{∂e} ρ = 0` for every smooth chain `e` in `X`.
* **`fPer_eq_zero_faces`**: if `ρ` is continuous near `T` and vanishes on frames tangent to a
  component `{z_k = ε}` (`ε ∈ {0, 1}`) at its points, then `∫_d ρ = 0` for every smooth chain `d`
  in `T ⊆ D` (Baire, as in `LerayFaces`).
-/

@[expose] public section
noncomputable section

open Filter Topology Metric Set MeasureTheory

namespace SemialgMoments.ArithVar.VarN

namespace FormStokes

open LerayCalc

variable {N : ℕ} {ι : Type*} [Fintype ι]

/-- Tangent vectors to the level sets of the `P i` at `y`. -/
def TanP (P : ι → MvPolynomial (Fin N) ℂ) (y w : Fin N → ℂ) : Prop :=
  ∀ i, polyD (P i) y w = 0

/-- `X` lies in one level set of the `P i`. -/
def LevelSet (P : ι → MvPolynomial (Fin N) ℂ) (X : Set (Fin N → ℂ)) : Prop :=
  ∀ y ∈ X, ∀ y' ∈ X, ∀ i, MvPolynomial.eval y' (P i) = MvPolynomial.eval y (P i)

/-- `ρ` is closed on `X`: `dρ` vanishes on tangent frames at the points of `X`. -/
def ClosedOnP {q : ℕ} (P : ι → MvPolynomial (Fin N) ℂ) (ρ : Form q N) (X : Set (Fin N → ℂ)) :
    Prop :=
  ∀ y ∈ X, ∀ w : Fin (q + 1) → Fin N → ℂ, (∀ j, TanP P y (w j)) → extDeriv ρ y w = 0

/-- `ρ` restricts to zero on each component `{z_k = ε}`, `ε ∈ {0, 1}`, at the points of `T`
(`z_k` = coordinate `zc k`). -/
def ZeroOnFaces {q p : ℕ} (P : ι → MvPolynomial (Fin N) ℂ) (zc : Fin p → Fin N) (ρ : Form q N)
    (T : Set (Fin N → ℂ)) : Prop :=
  ∀ y ∈ T, ∀ k, ∀ ε : ℂ, (ε = 0 ∨ ε = 1) → y (zc k) = ε →
    ∀ w : Fin q → Fin N → ℂ, (∀ j, TanP P y (w j) ∧ w j (zc k) = 0) → ρ y w = 0

theorem tanP_of_eventually {q : ℕ} (P : ι → MvPolynomial (Fin N) ℂ) {c : Cub q N}
    {x : Fin q → ℝ} (hc : DifferentiableAt ℝ c x)
    (hev : ∀ᶠ x' in 𝓝 x, ∀ i, MvPolynomial.eval (c x') (P i) = MvPolynomial.eval (c x) (P i))
    (v : Fin q → ℝ) : TanP P (c x) (fderiv ℝ c x v) := by
  intro i
  rw [← fderiv_eval_comp _ hc]
  have : (fun x' => MvPolynomial.eval (c x') (P i)) =ᶠ[𝓝 x]
      fun _ => MvPolynomial.eval (c x) (P i) := hev.mono fun x' hx' => hx' i
  rw [this.fderiv_eq]
  simp

theorem openCube_mem_nhds {q : ℕ} {x : Fin q → ℝ}
    (hx : x ∈ Set.pi univ fun _ : Fin q => Ioo (0 : ℝ) 1) :
    (Set.pi univ fun _ : Fin q => Ioo (0 : ℝ) 1) ∈ 𝓝 x :=
  (isOpen_set_pi finite_univ fun _ _ => isOpen_Ioo).mem_nhds hx

theorem openCube_sub {q : ℕ} : (Set.pi univ fun _ : Fin q => Ioo (0 : ℝ) 1) ⊆ cube q :=
  fun x hx => ⟨fun i => (hx i (mem_univ _)).1.le, fun i => (hx i (mem_univ _)).2.le⟩

/-- **Stokes for closed forms on a level set.** -/
theorem fPer_bdry_eq_zero_closed {q : ℕ} (P : ι → MvPolynomial (Fin N) ℂ) (ρ : Form q N)
    {X W : Set (Fin N → ℂ)} (hW : IsOpen W) (hXW : X ⊆ W) (hρ : ContDiffOn ℝ 1 ρ W)
    (hX : LevelSet P X) (hcl : ClosedOnP P ρ X) (e : Chain (q + 1) N) (he : SuppIn e X) :
    fPer ρ (bdry e) = 0 := by
  refine fPer_bdry_eq_zero ρ e hW hρ fun c hc => ⟨(he c hc).1, fun x hx => hXW ((he c hc).2 x hx),
    fun x hx => ?_⟩
  have hxc := openCube_sub hx
  refine hcl _ ((he c hc).2 x hxc) _ fun j => tanP_of_eventually P
    ((he c hc).1.differentiable (by simp) x) ?_ _
  filter_upwards [openCube_mem_nhds hx] with x' hx'
  exact hX _ ((he c hc).2 x hxc) _ ((he c hc).2 x' (openCube_sub hx'))

theorem continuousOn_fDens {q : ℕ} {ρ : Form q N} {c : Cub q N} (hc : ContDiff ℝ (⊤ : ℕ∞) c)
    {W : Set (Fin N → ℂ)} (hρ : ContinuousOn ρ W) {A : Set (Fin q → ℝ)}
    (hA : ∀ x ∈ A, c x ∈ W) : ContinuousOn (fDens ρ c) A := by
  have h1 : ContinuousOn (fun x => ρ (c x)) A := hρ.comp hc.continuous.continuousOn hA
  have h2 : Continuous fun x => fun j : Fin q => fderiv ℝ c x (Pi.single j 1) :=
    continuous_pi fun j => (hc.continuous_fderiv (by simp)).clm_apply continuous_const
  exact h1.eval h2.continuousOn

/-- The density of a form vanishing on the faces vanishes on the open cube of a cube in `D`. -/
theorem fDens_eq_zero_faces {q p : ℕ} (P : ι → MvPolynomial (Fin N) ℂ) (zc : Fin p → Fin N)
    {ρ : Form q N} {T W : Set (Fin N → ℂ)} (hW : IsOpen W) (hTW : T ⊆ W)
    (hρ : ContinuousOn ρ W) (hT : LevelSet P T) (hTD : ∀ y ∈ T, ∃ k, y (zc k) = 0 ∨ y (zc k) = 1)
    (hz : ZeroOnFaces P zc ρ T) {c : Cub q N} (hc : ContDiff ℝ (⊤ : ℕ∞) c)
    (hcT : ∀ x ∈ cube q, c x ∈ T) {x₀ : Fin q → ℝ}
    (hx₀ : x₀ ∈ Set.pi univ fun _ => Ioo (0 : ℝ) 1) : fDens ρ c x₀ = 0 := by
  by_contra hne
  set O : Set (Fin q → ℝ) := Set.pi univ fun _ => Ioo (0 : ℝ) 1 with hO
  have hOo : IsOpen O := isOpen_set_pi finite_univ fun _ _ => isOpen_Ioo
  have hcont : ContinuousOn (fDens ρ c) O :=
    continuousOn_fDens hc hρ fun x hx => hTW (hcT x (openCube_sub hx))
  set V : Set (Fin q → ℝ) := O ∩ fDens ρ c ⁻¹' {0}ᶜ with hV
  have hVo : IsOpen V := hcont.isOpen_inter_preimage hOo isOpen_compl_singleton
  have hzc : ∀ k, Continuous fun x => c x (zc k) := fun k =>
    (continuous_apply (zc k)).comp hc.continuous
  set f : Option (Fin p × Bool) → Set (Fin q → ℝ) := fun o =>
    match o with
    | none => Vᶜ
    | some (k, b) => {x | c x (zc k) = if b then 1 else 0} with hf
  have hcl : ∀ o, IsClosed (f o) := by
    rintro (_ | ⟨k, b⟩)
    · exact hVo.isClosed_compl
    · exact isClosed_eq (hzc k) continuous_const
  have hcov : ⋃ o, f o = univ := by
    refine eq_univ_of_forall fun x => mem_iUnion.2 ?_
    by_cases hx : x ∈ V
    · obtain ⟨k, hk⟩ := hTD _ (hcT x (openCube_sub hx.1))
      rcases hk with hk | hk
      · exact ⟨some (k, false), by simp [hf, hk]⟩
      · exact ⟨some (k, true), by simp [hf, hk]⟩
    · exact ⟨none, hx⟩
  have hdense := dense_iUnion_interior_of_closed hcl hcov
  obtain ⟨y, hyV, hy⟩ := hdense.inter_open_nonempty V hVo ⟨x₀, hx₀, hne⟩
  obtain ⟨o, ho⟩ := mem_iUnion.1 hy
  rcases o with _ | ⟨k, b⟩
  · exact (interior_subset ho : y ∈ Vᶜ) hyV
  · have hev : (fun x' => c x' (zc k)) =ᶠ[𝓝 y] fun _ => (if b then 1 else 0 : ℂ) :=
      mem_interior_iff_mem_nhds.1 ho
    have hcd : DifferentiableAt ℝ c y := hc.differentiable (by simp) y
    have hyc := openCube_sub hyV.1
    refine hyV.2 (hz _ (hcT y hyc) k (if b then 1 else 0) (by cases b <;> simp)
      (by have := hev.self_of_nhds; simpa using this) _ fun j => ⟨?_, ?_⟩)
    · refine tanP_of_eventually P hcd ?_ _
      filter_upwards [openCube_mem_nhds hyV.1] with x' hx'
      exact hT _ (hcT y hyc) _ (hcT x' (openCube_sub hx'))
    · have h1 := fderiv_coord hcd (zc k) (Pi.single j 1)
      have h0 : fderiv ℝ (fun x' => c x' (zc k)) y = 0 := by
        rw [hev.fderiv_eq]; exact fderiv_const_apply _
      rw [h0] at h1
      exact h1.symm

/-- **Forms vanishing on the faces integrate to zero over chains in `D`.** -/
theorem fPer_eq_zero_faces {q p : ℕ} (P : ι → MvPolynomial (Fin N) ℂ) (zc : Fin p → Fin N)
    {ρ : Form q N} {T W : Set (Fin N → ℂ)} (hW : IsOpen W) (hTW : T ⊆ W)
    (hρ : ContinuousOn ρ W) (hT : LevelSet P T) (hTD : ∀ y ∈ T, ∃ k, y (zc k) = 0 ∨ y (zc k) = 1)
    (hz : ZeroOnFaces P zc ρ T) (d : Chain q N) (hd : SuppIn d T) : fPer ρ d = 0 := by
  unfold fPer
  refine Finset.sum_eq_zero fun c hc => ?_
  show (d c : ℂ) * ∫ x in cube q, fDens ρ c x = 0
  have hae : (Set.pi univ fun _ => Ioo (0 : ℝ) 1) =ᵐ[volume] (Icc (0 : Fin q → ℝ) 1) := by
    have := Measure.univ_pi_Ioo_ae_eq_Icc (μ := fun _ : Fin q => (volume : Measure ℝ))
      (f := 0) (g := 1)
    simpa [← volume_pi] using this
  rw [cube, ← setIntegral_congr_set hae,
    setIntegral_eq_zero_of_forall_eq_zero fun x hx =>
      fDens_eq_zero_faces P zc hW hTW hρ hT hTD hz (hd c hc).1 (hd c hc).2 hx, mul_zero]

end FormStokes

end SemialgMoments.ArithVar.VarN
