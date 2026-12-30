module

public import SemialgMoments.Families.SingAmb
public import SemialgMoments.Families.FormGlue

/-!
# Lemma transportlemma for smooth closed forms on the pairs themselves

variation.tex, Lemma `transportlemma`: `ρ_r` is a closed smooth `q`-form *on `X_r`* which restricts
to zero on each component of `B_r`. Here a smooth closed form on `X` is a form which near every
point of `X` is the restriction (to tangent frames) of a smooth ambient form, closed along `X`
(`LocClosedForm`; `d` commutes with restriction). Only the values on tangent frames at points of
`X` enter: `FibFormX`, `CompFormX`.

* `exists_fibForm_ext`, `exists_compForm_ext`: one ambient extension, smooth on an open
  neighbourhood (`glue`, a smooth partition of unity).
* `perFS_congr`, `perCS_congr`: `∫_η ρ` depends only on the values on tangent frames, so
  `perFX ρ η`, `perCX ρ η` (`∫_η ρ` for forms on `X`) are well defined.
* `transportlemma_fibre_X`, `transportlemma_comp_X`: Lemma transportlemma with forms on `X_r` and
  ambient transports, on every ray.
-/

@[expose] public section
noncomputable section

open Set Filter Topology Metric MeasureTheory

namespace SemialgMoments.ArithVar.VarN.RayTop.Sing

open CubeDatum TrivChains TrivHyp CubHom FormStokes FormPair FormSA FormTransport FibStokesSA

variable {𝔇 : CubeDatum} {q : ℕ}

/-! ## Integrals depend only on tangential values -/

theorem fPer_congr_tan {N : ℕ} {ι : Type*} [Fintype ι] {P : ι → MvPolynomial (Fin N) ℂ}
    {X : Set (Fin N → ℂ)} (hL : LevelSet P X) {ρ₁ ρ₂ : Form q N}
    (h : ∀ y ∈ X, ∀ w : Fin q → Fin N → ℂ, (∀ j, TanP P y (w j)) → ρ₁ y w = ρ₂ y w)
    {W : Chain q N} (hW : SuppIn W X) : fPer ρ₁ W = fPer ρ₂ W := by
  unfold fPer
  refine Finsupp.sum_congr fun c hc => ?_
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [ae_openCube] with x hx
  have hcd : DifferentiableAt ℝ c x := ((hW c hc).1.differentiable (by simp)) x
  have hO : IsOpen (Set.pi univ fun _ : Fin q => Ioo (0 : ℝ) 1) :=
    isOpen_set_pi finite_univ fun _ _ => isOpen_Ioo
  have hsub : (Set.pi univ fun _ : Fin q => Ioo (0 : ℝ) 1) ⊆ cube q := fun x hx =>
    ⟨fun i => (hx i (mem_univ _)).1.le, fun i => (hx i (mem_univ _)).2.le⟩
  have hxc : x ∈ cube q := hsub hx
  have hev : ∀ᶠ x' in 𝓝 x, ∀ i, MvPolynomial.eval (c x') (P i) = MvPolynomial.eval (c x) (P i) := by
    filter_upwards [hO.mem_nhds hx] with x' hx' i
    exact hL _ ((hW c hc).2 x hxc) _ ((hW c hc).2 x' (hsub hx')) i
  exact h _ ((hW c hc).2 x hxc) _ fun j => tanP_of_eventually P hcd hev _

theorem SmoothRelD.suppIn {S : Set (Fin 𝔇.N → ℂ)} {W : Chain q 𝔇.N} (h : SmoothRelD 𝔇 q W S) :
    SuppIn W S := by
  cases q with
  | zero => exact h
  | succ p => exact h.1

/-- `∫_η ρ` on the fibre pair depends only on the values of `ρ` on tangent frames. -/
theorem perFS_congr {s : ℂ} {ρ₁ ρ₂ : Form q 𝔇.N} (h₁ : FibForm 𝔇 s ρ₁) (h₂ : FibForm 𝔇 s ρ₂)
    (h : ∀ y ∈ 𝔇.F s, ∀ w : Fin q → Fin 𝔇.N → ℂ, (∀ j, TanP (Pf 𝔇) y (w j)) → ρ₁ y w = ρ₂ y w)
    (η : Hs (𝔇.F s) 𝔇.D q) : perFS ρ₁ η = perFS ρ₂ η := by
  by_cases hR : RetrSupply 𝔇 (𝔇.F s)
  · obtain ⟨z, hz, rfl⟩ := clsS_surj η
    obtain ⟨W, hW, hzW⟩ := surj_class (F_sub_Y s) hR hz
    rw [perFS_cls h₁ hR hz hW hzW, perFS_cls h₂ hR hz hW hzW]
    exact fPer_congr_tan (levelSet_F s) h hW.suppIn
  · simp [perFS, hR]

/-- `∫_η ρ` on the complement pair depends only on the values of `ρ` on tangent frames. -/
theorem perCS_congr {s : ℂ} {ρ₁ ρ₂ : Form q 𝔇.N} (h₁ : CompForm 𝔇 s ρ₁) (h₂ : CompForm 𝔇 s ρ₂)
    (h : ∀ y ∈ HomTransport.YF 𝔇 s, ∀ w : Fin q → Fin 𝔇.N → ℂ, (∀ j, TanP 𝔇.eqs y (w j)) →
      ρ₁ y w = ρ₂ y w)
    (η : Hs (SC 𝔇 s) 𝔇.D q) : perCS ρ₁ η = perCS ρ₂ η := by
  obtain ⟨z, hz, rfl⟩ := clsS_surj η
  obtain ⟨W, hW, hzW⟩ := surj_class sdiff_subset (retrSupply_comp 𝔇 s) hz
  rw [perCS_cls h₁ hz hW hzW, perCS_cls h₂ hz hW hzW]
  exact fPer_congr_tan (levelSet_YF s) h (suppIn_YF_of_SC hW.suppIn)

/-! ## Forms on the pairs -/

/-- A closed smooth `q`-form on `F_s` which restricts to zero on each component of `F_s ∩ D`. -/
def FibFormX (s : ℂ) (ρ : Form q 𝔇.N) : Prop :=
  LocClosedForm (Pf 𝔇) (𝔇.F s) ρ ∧ ZeroOnFaces (Pf 𝔇) (zc 𝔇) ρ (𝔇.D ∩ 𝔇.F s)

/-- A closed smooth `q`-form on `Y ∖ F_s` which restricts to zero on each component of
`D ∖ F_s`. -/
def CompFormX (s : ℂ) (ρ : Form q 𝔇.N) : Prop :=
  LocClosedForm 𝔇.eqs (HomTransport.YF 𝔇 s) ρ ∧
    ZeroOnFaces 𝔇.eqs (zc 𝔇) ρ (HomTransport.DF 𝔇 s)

theorem exists_fibForm_ext {s : ℂ} {ρ : Form q 𝔇.N} (h : FibFormX s ρ) :
    ∃ ρ₁ : Form q 𝔇.N, FibForm 𝔇 s ρ₁ ∧
      ∀ y ∈ 𝔇.F s, ∀ w : Fin q → Fin 𝔇.N → ℂ, (∀ j, TanP (Pf 𝔇) y (w j)) → ρ₁ y w = ρ y w := by
  obtain ⟨W, hW, hXW, ρ₁, hs, heq, hcl⟩ := glue h.1
  refine ⟨ρ₁, ⟨W, hW, hXW, hs, hcl, fun y hy k ε hε hyk w hw => ?_⟩, heq⟩
  rw [heq y hy.2 w fun j => (hw j).1]
  exact h.2 y hy k ε hε hyk w hw

theorem exists_compForm_ext {s : ℂ} {ρ : Form q 𝔇.N} (h : CompFormX s ρ) :
    ∃ ρ₁ : Form q 𝔇.N, CompForm 𝔇 s ρ₁ ∧
      ∀ y ∈ HomTransport.YF 𝔇 s, ∀ w : Fin q → Fin 𝔇.N → ℂ, (∀ j, TanP 𝔇.eqs y (w j)) →
        ρ₁ y w = ρ y w := by
  obtain ⟨W, hW, hXW, ρ₁, hs, heq, hcl⟩ := glue h.1
  refine ⟨ρ₁, ⟨W, hW, hXW, hs, hcl, fun y hy k ε hε hyk w hw => ?_⟩, heq⟩
  have hyY : y ∈ HomTransport.YF 𝔇 s := ⟨hy.1.1, hy.2⟩
  rw [heq y hyY w fun j => (hw j).1]
  exact h.2 y hy k ε hε hyk w hw

open Classical in
/-- `∫_η ρ` for a form `ρ` on the fibre pair `(F_s, F_s ∩ D)`: the integral of any ambient
extension (independent of the choice, `perFX_eq`). -/
def perFX {s : ℂ} (ρ : Form q 𝔇.N) (η : Hs (𝔇.F s) 𝔇.D q) : ℂ :=
  if h : FibFormX s ρ then perFS (exists_fibForm_ext h).choose η else 0

open Classical in
/-- `∫_η ρ` for a form `ρ` on the complement pair `(Y ∖ F_s, D ∖ F_s)`. -/
def perCX {s : ℂ} (ρ : Form q 𝔇.N) (η : Hs (SC 𝔇 s) 𝔇.D q) : ℂ :=
  if h : CompFormX s ρ then perCS (exists_compForm_ext h).choose η else 0

theorem perFX_eq {s : ℂ} {ρ ρ₁ : Form q 𝔇.N} (h : FibFormX s ρ) (h₁ : FibForm 𝔇 s ρ₁)
    (heq : ∀ y ∈ 𝔇.F s, ∀ w : Fin q → Fin 𝔇.N → ℂ, (∀ j, TanP (Pf 𝔇) y (w j)) → ρ₁ y w = ρ y w)
    (η : Hs (𝔇.F s) 𝔇.D q) : perFX ρ η = perFS ρ₁ η := by
  rw [perFX, dite_eq_left h]
  obtain ⟨hc, hceq⟩ := (exists_fibForm_ext h).choose_spec
  exact perFS_congr hc h₁ (fun y hy w hw => (hceq y hy w hw).trans (heq y hy w hw).symm) η

theorem perCX_eq {s : ℂ} {ρ ρ₁ : Form q 𝔇.N} (h : CompFormX s ρ) (h₁ : CompForm 𝔇 s ρ₁)
    (heq : ∀ y ∈ HomTransport.YF 𝔇 s, ∀ w : Fin q → Fin 𝔇.N → ℂ, (∀ j, TanP 𝔇.eqs y (w j)) →
      ρ₁ y w = ρ y w)
    (η : Hs (SC 𝔇 s) 𝔇.D q) : perCX ρ η = perCS ρ₁ η := by
  rw [perCX, dite_eq_left h]
  obtain ⟨hc, hceq⟩ := (exists_compForm_ext h).choose_spec
  exact perCS_congr hc h₁ (fun y hy w hw => (hceq y hy w hw).trans (heq y hy w hw).symm) η

/-! ## Lemma transportlemma -/

/-- **Lemma transportlemma, fibre pair** (variation.tex, as stated): for an algebraic cube datum,
every ray `s(r) = a + ξ r` or `ξ / r` (`a, ξ` algebraic, `ξ ≠ 0`, `0 < r < r₀`), every transported
family `η_r = (Ψ_r)_* η_{r₁} ∈ H_q(F_{s(r)}, F_{s(r)} ∩ D; ℤ)` (`Ψ_r` ambient homeomorphisms of `Y`
preserving `D`, carrying fibres to fibres), and closed smooth `q`-forms `ρ_r` on `F_{s(r)}`
restricting to zero on each component of `F_{s(r)} ∩ D`, whose coefficients in the coordinates `z`
are restrictions of functions of `(r, y)` semialgebraic over the real algebraic numbers:
`r ↦ ∫_{η_r} ρ_r` belongs to `ℐ_q`. -/
theorem transportlemma_fibre_X (h𝔇 : 𝔇.Alg) (a ξ : ℂ) (ha : a ∈ Problem26.KZ.Qbar)
    (hξ : ξ ∈ Problem26.KZ.Qbar) (hξ0 : ξ ≠ 0) (inv : Bool) (r₀ : ℝ) (hr₀ : 0 < r₀) (q : ℕ)
    (A : AmbTrans 𝔇 (rayS a ξ inv) (Ioo 0 r₀))
    (η : ∀ r, Hs (𝔇.F (rayS a ξ inv r)) 𝔇.D q) (hη : IsAmbTransF A η)
    (ρ : ℝ → Form q 𝔇.N) (hρ : ∀ r ∈ Ioo 0 r₀, FibFormX (rayS a ξ inv r) (ρ r))
    (hZ : ZCoeffs 𝔇 ∅ (rayS a ξ inv) (Ioo 0 r₀) ρ) :
    InI q (fun r => perFX (ρ r) (η r)) := by
  classical
  set ρ₁ : ℝ → Form q 𝔇.N := fun r =>
    if h : r ∈ Ioo 0 r₀ then (exists_fibForm_ext (hρ r h)).choose else 0 with hρ₁
  have hspec : ∀ r (hr : r ∈ Ioo 0 r₀), FibForm 𝔇 (rayS a ξ inv r) (ρ₁ r) ∧
      ∀ y ∈ 𝔇.F (rayS a ξ inv r), ∀ w : Fin q → Fin 𝔇.N → ℂ, (∀ j, TanP (Pf 𝔇) y (w j)) →
        ρ₁ r y w = ρ r y w := fun r hr => by
    simp only [hρ₁, dite_eq_left hr]
    exact (exists_fibForm_ext (hρ r hr)).choose_spec
  have hZ₁ : ZCoeffs 𝔇 ∅ (rayS a ξ inv) (Ioo 0 r₀) ρ₁ := by
    obtain ⟨c, hc, hcr⟩ := hZ
    exact ⟨c, hc, fun r hr y hy w hw => ((hspec r hr).2 y hy w hw).trans (hcr r hr y hy w hw)⟩
  have h := transportlemma_fibre_amb h𝔇 a ξ ha hξ hξ0 inv r₀ hr₀ q A η hη ρ₁
    (fun r hr => (hspec r hr).1) hZ₁
  refine h.congr ?_
  filter_upwards [Ioo_mem_nhdsGT hr₀] with r hr
  exact perFX_eq (hρ r hr) (hspec r hr).1 (hspec r hr).2 (η r)

/-- **Lemma transportlemma, complement pair** (variation.tex, as stated): the same for transported
families `η_r = (Ψ_r)_* η_{r₁} ∈ H_q(Y ∖ F_{s(r)}, D ∖ F_{s(r)}; ℤ)` and closed smooth forms on
`Y ∖ F_{s(r)}` restricting to zero on each component of `D ∖ F_{s(r)}`. -/
theorem transportlemma_comp_X (h𝔇 : 𝔇.Alg) (a ξ : ℂ) (ha : a ∈ Problem26.KZ.Qbar)
    (hξ : ξ ∈ Problem26.KZ.Qbar) (hξ0 : ξ ≠ 0) (inv : Bool) (r₀ : ℝ) (hr₀ : 0 < r₀) (q : ℕ)
    (A : AmbTrans 𝔇 (rayS a ξ inv) (Ioo 0 r₀))
    (η : ∀ r, Hs (SC 𝔇 (rayS a ξ inv r)) 𝔇.D q) (hη : IsAmbTransC A η)
    (ρ : ℝ → Form q 𝔇.N) (hρ : ∀ r ∈ Ioo 0 r₀, CompFormX (rayS a ξ inv r) (ρ r))
    (hZ : ZCoeffsC 𝔇 ∅ (rayS a ξ inv) (Ioo 0 r₀) ρ) :
    InI q (fun r => perCX (ρ r) (η r)) := by
  classical
  set ρ₁ : ℝ → Form q 𝔇.N := fun r =>
    if h : r ∈ Ioo 0 r₀ then (exists_compForm_ext (hρ r h)).choose else 0 with hρ₁
  have hspec : ∀ r (hr : r ∈ Ioo 0 r₀), CompForm 𝔇 (rayS a ξ inv r) (ρ₁ r) ∧
      ∀ y ∈ HomTransport.YF 𝔇 (rayS a ξ inv r), ∀ w : Fin q → Fin 𝔇.N → ℂ,
        (∀ j, TanP 𝔇.eqs y (w j)) → ρ₁ r y w = ρ r y w := fun r hr => by
    simp only [hρ₁, dite_eq_left hr]
    exact (exists_compForm_ext (hρ r hr)).choose_spec
  have hZ₁ : ZCoeffsC 𝔇 ∅ (rayS a ξ inv) (Ioo 0 r₀) ρ₁ := by
    obtain ⟨c, hc, hcr⟩ := hZ
    exact ⟨c, hc, fun r hr y hy w hw => ((hspec r hr).2 y hy w hw).trans (hcr r hr y hy w hw)⟩
  have h := transportlemma_comp_amb h𝔇 a ξ ha hξ hξ0 inv r₀ hr₀ q A η hη ρ₁
    (fun r hr => (hspec r hr).1) hZ₁
  refine h.congr ?_
  filter_upwards [Ioo_mem_nhdsGT hr₀] with r hr
  exact perCX_eq (hρ r hr) (hspec r hr).1 (hspec r hr).2 (η r)

end SemialgMoments.ArithVar.VarN.RayTop.Sing
