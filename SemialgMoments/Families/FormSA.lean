module

public import SemialgMoments.Families.FormRay2
public import SemialgMoments.Families.SAResDens
public import SemialgMoments.Families.IqOps

/-!
# Integrals of forms over continuous semialgebraic cubes: integrability and one integrand

* `integrableOn_fDens_sas`: the pull-back of a continuous form by a continuous semialgebraic cube
  is integrable (expansion in the Jacobian minors, `FormExpand`, and the OAI tame data).
* `ZCoeffs 𝔇 kp sr J ρ`: the coefficients of `ρ_r` in the coordinates `z` (and `z̄`) are, on
  tangent frames of `F_{sr r}`, restrictions of functions of `(r, y)` which are semialgebraic over
  `kp`.
* `Kz a Φ`: the corresponding integrand `(r, x) ↦ Σ a_sel(r, Φ_r x) det(dζ_sel(∂_j Φ_r))`,
  semialgebraic over `kp` for a semialgebraic family `Φ` (`sa_Kz`), and almost everywhere equal to
  the density of `ρ_r` along `Φ_r` when `Φ_r` maps into `F_{sr r}` (`fDens_ae_eq_Kz`).
-/

@[expose] public section
noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped ContDiff ComplexConjugate

namespace SemialgMoments.ArithVar.VarN

namespace FormSA

open FormStokes FormPair FormTransport RayTop TrivChains CubeDatum FibStokesSA
open OAI.NumberTheory.Transcendence.Geo OAI.NumberTheory.Transcendence.Geo.SA
open SemialgMoments.Families.OMin

variable {q N : ℕ}

/-- **Integrability** of the pull-back of a continuous form by a continuous semialgebraic
cube. -/
theorem integrableOn_fDens_sas {ρ : Form q N} {W : Set (Fin N → ℂ)} (hρ : ContinuousOn ρ W)
    {c : Cub q N} (hsa : Problem26.S4U.SAS q (N + N) fun x => toRL (c x))
    (hcont : ContinuousOn c (cube q)) (hcW : ∀ x ∈ cube q, c x ∈ W) :
    IntegrableOn (fDens ρ c) (cube q) := by
  classical
  set Ψ : (Fin q → ℝ) → (Fin (N + N) → ℝ) := fun x => toRL (c x) with hΨ
  have D : Problem26.S4.TameData Ψ := (Problem26.S4U.tame_of_sas hsa).2.some
  set g : (Fin q → Fin (N + N)) → (Fin q → ℝ) → ℂ := fun m x =>
    (q.factorial : ℂ)⁻¹ * ρ (c x) (fun j => ofRL (Pi.single (m j) (1 : ℝ))) with hg
  have hgc : ∀ m, ContinuousOn (g m) (cube q) := fun m =>
    continuousOn_const.mul ((hρ.comp hcont hcW).eval continuousOn_const)
  have hint : IntegrableOn (fun x => ∑ m, g m x * (Problem26.S4.J Ψ m x : ℂ)) (cube q) :=
    integrable_finsetSum _ fun m _ =>
      IntegrableOn.continuousOn_mul (hgc m) ((D.integrableOn_J m).ofReal) isCompact_Icc
  refine hint.congr_fun_ae ?_
  have hd : ∀ᵐ x ∂(volume.restrict (cube q)), DifferentiableAt ℝ Ψ x := D.ae_diff
  filter_upwards [hd] with x hx
  have hcΨ : c = fun x => ofRL (Ψ x) := funext fun x => (ofRL_toRL _).symm
  have hdc : ∀ j, fderiv ℝ c x (Pi.single j 1) = ofRL (fderiv ℝ Ψ x (Pi.single j 1)) := by
    intro j
    rw [hcΨ, show (fun x => ofRL (Ψ x)) = ofRL ∘ Ψ from rfl,
      (ofRL.hasFDerivAt.comp x hx.hasFDerivAt).fderiv]
    rfl
  have hfact : (q.factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos q).ne'
  have hexp := FormExpand.factorial_mul_apply ((ρ (c x)).compContinuousLinearMap ofRL)
    (fun j => fderiv ℝ Ψ x (Pi.single j 1))
  simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply] at hexp
  show ∑ m, g m x * (Problem26.S4.J Ψ m x : ℂ) = ρ (c x) (fun j => fderiv ℝ c x (Pi.single j 1))
  rw [show (fun j => fderiv ℝ c x (Pi.single j 1)) =
    (fun j => ofRL (fderiv ℝ Ψ x (Pi.single j 1))) from funext hdc]
  rw [show (⇑ofRL ∘ fun j => fderiv ℝ Ψ x (Pi.single j 1)) =
    (fun j => ofRL (fderiv ℝ Ψ x (Pi.single j 1))) from rfl] at hexp
  rw [← mul_right_inj' hfact, hexp, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [hg, Problem26.S4.J_eq_detForm, Function.comp_def]
  field_simp

/-! ## Coefficients in the coordinates `z` -/

variable {𝔇 : CubeDatum}

variable (𝔇) in
/-- `dz_i` (`inl i`) or `dz̄_i` (`inr i`) evaluated on a vector. -/
def zco : Fin (𝔇.q + 1) ⊕ Fin (𝔇.q + 1) → (Fin 𝔇.N → ℂ) → ℂ
  | Sum.inl i, w => w (zc 𝔇 i)
  | Sum.inr i, w => conj (w (zc 𝔇 i))

variable (𝔇) in
/-- The form `Σ_sel a_sel dζ_{sel 0} ∧ ⋯ ∧ dζ_{sel (q-1)}` (`ζ ∈ {z, z̄}`) evaluated on `w`. -/
def zForm {q : ℕ} (a : (Fin q → Fin (𝔇.q + 1) ⊕ Fin (𝔇.q + 1)) → ℂ)
    (w : Fin q → Fin 𝔇.N → ℂ) : ℂ :=
  ∑ sel, a sel * (Matrix.of fun j k => zco 𝔇 (sel k) (w j)).det

variable (𝔇) in
/-- **The coefficients of `ρ_r` in the coordinates `z` are restrictions of semialgebraic
functions**: there are functions `a_sel(r, y)` with semialgebraic (over `kp`) real and imaginary
parts such that on every tangent frame of `F_{sr r}`, `r ∈ J`,
`ρ_r = Σ_sel a_sel(r, ·) dζ_{sel 0} ∧ ⋯ ∧ dζ_{sel (q-1)}`. -/
def ZCoeffs (kp : Set ℝ) (sr : ℝ → ℂ) (J : Set ℝ) {q : ℕ} (ρ : ℝ → Form q 𝔇.N) : Prop :=
  ∃ a : (Fin q → Fin (𝔇.q + 1) ⊕ Fin (𝔇.q + 1)) → ℝ → (Fin 𝔇.N → ℂ) → ℂ,
    (∀ sel, SA kp fun p : ℝ × (Fin 𝔇.N → ℂ) => a sel p.1 p.2) ∧
    ∀ r ∈ J, ∀ y ∈ 𝔇.F (sr r), ∀ w : Fin q → Fin 𝔇.N → ℂ, (∀ j, TanP (Pf 𝔇) y (w j)) →
      ρ r y w = zForm 𝔇 (fun sel => a sel r y) w

/-- The integrand in coordinates. -/
def Kz (a : (Fin q → Fin (𝔇.q + 1) ⊕ Fin (𝔇.q + 1)) → ℝ → (Fin 𝔇.N → ℂ) → ℂ)
    (Φ : ℝ → Cub q 𝔇.N) (r : ℝ) (x : Fin q → ℝ) : ℂ :=
  ∑ sel, a sel r (Φ r x) * (Matrix.of fun j k => zco 𝔇 (sel k)
    (fun m => fderiv ℝ (fun x' => Φ r x' m) x (Pi.single j 1))).det

theorem sa_Kz {kp : Set ℝ} {a : (Fin q → Fin (𝔇.q + 1) ⊕ Fin (𝔇.q + 1)) → ℝ → (Fin 𝔇.N → ℂ) → ℂ}
    (ha : ∀ sel, SA kp fun p : ℝ × (Fin 𝔇.N → ℂ) => a sel p.1 p.2) {Φ : ℝ → Cub q 𝔇.N}
    (hΦ : SA kp fun z : ℝ × (Fin q → ℝ) => Φ z.1 z.2) :
    SA kp fun z : ℝ × (Fin q → ℝ) => Kz a Φ z.1 z.2 := by
  unfold Kz
  refine SA.sum fun sel _ => ?_
  have h1 : SA kp fun z : ℝ × (Fin q → ℝ) => a sel z.1 (Φ z.1 z.2) := by
    have := ha sel
    sadef
  have hpart : ∀ (m : Fin 𝔇.N) (j : Fin q), SA kp fun z : ℝ × (Fin q → ℝ) =>
      fderiv ℝ (fun x' => Φ z.1 x' m) z.2 (Pi.single j 1) := fun m j =>
    sa_partialC_fam (F := fun r x => Φ r x m) (by
      show SA kp fun z : ℝ × (Fin q → ℝ) => Φ z.1 z.2 m
      sadef) j
  refine SA.mul h1 (sa_det fun j k => ?_)
  simp only [Matrix.of_apply]
  rcases sel k with i | i
  · exact hpart _ j
  · have := hpart (zc 𝔇 i) j
    show SA kp fun z : ℝ × (Fin q → ℝ) =>
      conj (fderiv ℝ (fun x' => Φ z.1 x' (zc 𝔇 i)) z.2 (Pi.single j 1))
    sadef

/-- The density of `ρ_r` along a map into `F_{sr r}` equals the integrand in coordinates at
interior points of differentiability. -/
theorem fDens_eq_Kz {kp : Set ℝ} {sr : ℝ → ℂ} {J : Set ℝ} {ρ : ℝ → Form q 𝔇.N}
    {a : (Fin q → Fin (𝔇.q + 1) ⊕ Fin (𝔇.q + 1)) → ℝ → (Fin 𝔇.N → ℂ) → ℂ}
    (ha : ∀ r ∈ J, ∀ y ∈ 𝔇.F (sr r), ∀ w : Fin q → Fin 𝔇.N → ℂ,
      (∀ j, TanP (Pf 𝔇) y (w j)) → ρ r y w = zForm 𝔇 (fun sel => a sel r y) w)
    {Φ : ℝ → Cub q 𝔇.N} {r : ℝ} (hr : r ∈ J) (hΦF : ∀ x ∈ cube q, Φ r x ∈ 𝔇.F (sr r))
    {x : Fin q → ℝ} (hx : x ∈ Set.pi univ fun _ => Ioo (0 : ℝ) 1)
    (hd : DifferentiableAt ℝ (Φ r) x) :
    fDens (ρ r) (Φ r) x = Kz a Φ r x := by
  have hev : ∀ᶠ x' in 𝓝 x, Φ r x' ∈ 𝔇.F (sr r) :=
    Filter.eventually_of_mem (openCube_mem_nhds hx) fun x' hx' => hΦF x' (openCube_sub hx')
  have hxc := hΦF x (openCube_sub hx)
  rw [fDens_eq_eval, ha r hr _ hxc _ fun j => tanP_of_eventually (Pf 𝔇) hd
    (hev.mono fun x' hx' i => levelSet_F (sr r) _ hxc _ hx' i) _]
  unfold zForm Kz
  refine Finset.sum_congr rfl fun sel _ => ?_
  congr 2
  ext j k
  simp only [Matrix.of_apply]
  congr 1
  funext m
  exact (LerayCalc.fderiv_coord hd m _).symm

end FormSA

end SemialgMoments.ArithVar.VarN
