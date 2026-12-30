module

public import SemialgMoments.Families.LiftFun
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Partial derivatives on `anC Ω`

For open `Ω`, `pd hΩ v : anC Ω →+ anC Ω` is the directional derivative along `v`, computed from
any analytic extension. It satisfies the Leibniz rule and directional derivatives commute
(symmetry of second derivatives).
-/

@[expose] public section

open Set Filter Topology ContDiff

namespace SemialgMoments.Families.LiftFun

variable {p : ℕ} {Ω : Set (Fin p → ℝ)}

/-- A chosen analytic extension. -/
noncomputable def extF (h : anC Ω) : (Fin p → ℝ) → ℂ := Classical.choose h.2

theorem extF_an (h : anC Ω) : AnalyticOnNhd ℝ (extF h) Ω := (Classical.choose_spec h.2).1

theorem extF_eq (h : anC Ω) (y : Ω) : (h : Ω → ℂ) y = extF h y := (Classical.choose_spec h.2).2 y

theorem fderiv_congr (hΩ : IsOpen Ω) {F G : (Fin p → ℝ) → ℂ} (he : ∀ y : Ω, F y = G y)
    (y : Ω) : fderiv ℝ F y = fderiv ℝ G y :=
  (Filter.eventuallyEq_of_mem (hΩ.mem_nhds y.2) (fun z hz => he ⟨z, hz⟩)).fderiv_eq

theorem pdF_an {F : (Fin p → ℝ) → ℂ} (hF : AnalyticOnNhd ℝ F Ω) (v : Fin p → ℝ) :
    AnalyticOnNhd ℝ (fun y => fderiv ℝ F y v) Ω := fun y hy =>
  ((ContinuousLinearMap.apply ℝ ℂ v).analyticAt _).comp (hF.fderiv y hy)

/-- The directional derivative on `anC Ω`. -/
noncomputable def pd (hΩ : IsOpen Ω) (v : Fin p → ℝ) : anC Ω →+ anC Ω where
  toFun h := ⟨fun y => fderiv ℝ (extF h) y v, ⟨_, pdF_an (extF_an h) v, fun _ => rfl⟩⟩
  map_zero' := by
    apply Subtype.ext; funext y
    change fderiv ℝ (extF 0) y v = 0
    rw [fderiv_congr hΩ (G := fun _ => (0 : ℂ)) (fun z => (extF_eq 0 z).symm) y]
    simp
  map_add' a b := by
    apply Subtype.ext; funext y
    change fderiv ℝ (extF (a + b)) y v = fderiv ℝ (extF a) y v + fderiv ℝ (extF b) y v
    rw [fderiv_congr hΩ (G := extF a + extF b) (fun z => by
      rw [← extF_eq, Pi.add_apply, ← extF_eq, ← extF_eq]; rfl) y,
      fderiv_add ((extF_an a y y.2).differentiableAt) ((extF_an b y y.2).differentiableAt)]
    rfl

theorem pd_apply_of (hΩ : IsOpen Ω) (v : Fin p → ℝ) (h : anC Ω) {F : (Fin p → ℝ) → ℂ}
    (he : ∀ y : Ω, (h : Ω → ℂ) y = F y) (y : Ω) :
    ((pd hΩ v h : anC Ω) : Ω → ℂ) y = fderiv ℝ F y v := by
  change fderiv ℝ (extF h) y v = _
  rw [fderiv_congr hΩ (G := F) (fun z => by rw [← extF_eq, he]) y]

theorem pd_mul (hΩ : IsOpen Ω) (v : Fin p → ℝ) (a b : anC Ω) :
    pd hΩ v (a * b) = pd hΩ v a * b + a * pd hΩ v b := by
  apply Subtype.ext; funext y
  rw [pd_apply_of hΩ v (a * b) (F := extF a * extF b) (fun z => by
    change (a : Ω → ℂ) z * (b : Ω → ℂ) z = _; rw [extF_eq, extF_eq]; rfl) y,
    fderiv_mul ((extF_an a y y.2).differentiableAt) ((extF_an b y y.2).differentiableAt)]
  change _ = ((pd hΩ v a : anC Ω) : Ω → ℂ) y * (b : Ω → ℂ) y +
    (a : Ω → ℂ) y * ((pd hΩ v b : anC Ω) : Ω → ℂ) y
  rw [pd_apply_of hΩ v a (fun z => extF_eq a z), pd_apply_of hΩ v b (fun z => extF_eq b z),
    extF_eq a, extF_eq b]
  simp only [add_apply, smul_apply, smul_eq_mul,
    Pi.mul_apply]
  ring

theorem pd_comm (hΩ : IsOpen Ω) (v w : Fin p → ℝ) (h : anC Ω) :
    pd hΩ v (pd hΩ w h) = pd hΩ w (pd hΩ v h) := by
  have key : ∀ v w : Fin p → ℝ, ∀ y : Ω, ((pd hΩ v (pd hΩ w h) : anC Ω) : Ω → ℂ) y =
      fderiv ℝ (fderiv ℝ (extF h)) y v w := by
    intro v w y
    rw [pd_apply_of hΩ v (pd hΩ w h) (F := fun z => fderiv ℝ (extF h) z w) (fun z => rfl) y]
    have hd : DifferentiableAt ℝ (fderiv ℝ (extF h)) y :=
      ((extF_an h).fderiv y y.2).differentiableAt
    rw [fderiv_clm_apply hd (differentiableAt_const w)]
    simp
  apply Subtype.ext; funext y
  rw [key, key]
  exact ((extF_an h y y.2).contDiffAt (n := ω)).isSymmSndFDerivAt_of_omega v w

end SemialgMoments.Families.LiftFun

end
