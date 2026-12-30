module

public import SemialgMoments.Families.FormClosed
public import SemialgMoments.Families.FormExpand
public import SemialgMoments.Families.FibStokesSA

/-!
# Stokes' theorem for continuous semialgebraic cubes and arbitrary closed forms

**`fPer_bdryCube_eq_zero_sas`**: let `X` lie in a level set of polynomials, `ρ` a smooth `q`-form
on an open `W ⊇ X` which is closed on `X`, and `c` a continuous semialgebraic `(q+1)`-cube (OAI
class `SAS`) with `c([0,1]^{q+1}) ⊆ X`. Then `∫_{∂c} ρ = 0`, the integrals being taken with the
almost everywhere derivative.

Proof as in `FibStokesSA`: pass to `ℝ^{2N}`, expand `ρ` in the determinant basis
(`FormExpand.factorial_mul_apply`), cut the coefficients off near the compact image and apply the
OAI Stokes theorem `stokesSAS`. Almost everywhere the interior integrand is `dρ` on a tangent
frame, which vanishes.
-/

@[expose] public section
noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped ContDiff

namespace SemialgMoments.ArithVar.VarN

namespace FormStokes

open FibStokesSA LerayCalc

variable {N : ℕ} {ι : Type*} [Fintype ι]

/-- The form `ρ` transported to `ℝ^{2N}`. -/
def ρR {q : ℕ} (ρ : Form q N) (w : Fin (N + N) → ℝ) : (Fin (N + N) → ℝ) [⋀^Fin q]→L[ℝ] ℂ :=
  (ρ (ofRL w)).compContinuousLinearMap ofRL

/-- **Stokes for continuous semialgebraic cubes.** -/
theorem fPer_bdryCube_eq_zero_sas {q : ℕ} (P : ι → MvPolynomial (Fin N) ℂ) (ρ : Form q N)
    {X W : Set (Fin N → ℂ)} (hW : IsOpen W) (hXW : X ⊆ W) (hρ : ContDiffOn ℝ ∞ ρ W)
    (hX : LevelSet P X) (hcl : ClosedOnP P ρ X) (c : Cub (q + 1) N)
    (hsa : Problem26.S4U.SAS (q + 1) (N + N) fun x => toRL (c x))
    (hcont : ContinuousOn c (cube (q + 1))) (hcX : ∀ x ∈ cube (q + 1), c x ∈ X) :
    fPer ρ (bdryCube c) = 0 := by
  classical
  set Φ : (Fin (q + 1) → ℝ) → (Fin (N + N) → ℝ) := fun x => toRL (c x) with hΦ
  have hΦsa : Problem26.S4U.SAS _ _ Φ := hsa
  have hΦc : ContinuousOn Φ (cube (q + 1)) := toRL.continuous.comp_continuousOn hcont
  have hcΦ : c = fun x => ofRL (Φ x) := funext fun x => (ofRL_toRL _).symm
  set K := Φ '' cube (q + 1) with hKdef
  have hK : IsCompact K := isCompact_Icc.image_of_continuousOn hΦc
  have hWR : IsOpen (ofRL ⁻¹' W) := hW.preimage ofRL.continuous
  have hKW : K ⊆ ofRL ⁻¹' W := by
    rintro _ ⟨x, hx, rfl⟩
    show ofRL (toRL (c x)) ∈ W
    rw [ofRL_toRL]; exact hXW (hcX x hx)
  obtain ⟨χ, hχ, ⟨O, hO, hKO, hχO⟩, C, hC, hCW, hχC⟩ := exists_cutoff hK hWR hKW
  -- the coefficients
  set e : (Fin q → Fin (N + N)) → Fin q → Fin (N + N) → ℝ :=
    fun m j => Pi.single (m j) 1 with he
  set a : (Fin q → Fin (N + N)) → (Fin (N + N) → ℝ) → ℂ :=
    fun m w => (χ w : ℂ) * ((q.factorial : ℂ)⁻¹ * ρR ρ w (e m)) with ha_def
  have hρR : ∀ m, ContDiffOn ℝ ∞ (fun w => ρR ρ w (e m)) (ofRL ⁻¹' W) := by
    intro m
    have h1 : ContDiffOn ℝ ∞ (fun w => ρ (ofRL w)) (ofRL ⁻¹' W) :=
      hρ.comp ofRL.contDiff.contDiffOn fun w hw => hw
    have h2 : ContDiffOn ℝ ∞ (fun w => ρ (ofRL w) (fun j => ofRL (e m j))) (ofRL ⁻¹' W) :=
      ((ContinuousAlternatingMap.apply ℝ (Fin N → ℂ) ℂ (fun j => ofRL (e m j))).contDiff.comp_contDiffOn
        h1)
    exact h2.congr fun w _ => rfl
  have ha : ∀ m, ContDiff ℝ ∞ (a m) := by
    intro m
    refine contDiff_iff_contDiffAt.2 fun w => ?_
    by_cases hw : w ∈ C
    · have hWw : w ∈ ofRL ⁻¹' W := hCW hw
      have hco : ContDiffAt ℝ ∞ (fun w => ρR ρ w (e m)) w :=
        (hρR m).contDiffAt (hWR.mem_nhds hWw)
      exact (Complex.ofRealCLM.contDiff.comp hχ).contDiffAt.mul (contDiffAt_const.mul hco)
    · exact (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
        ((hχC w hw).mono fun w' h => by simp [ha_def, h])
  have haO : ∀ m, ∀ w ∈ O, a m w = (q.factorial : ℂ)⁻¹ * ρR ρ w (e m) := fun m w hw => by
    simp only [ha_def, hχO w hw, Complex.ofReal_one, one_mul]
  have hmemK : ∀ x ∈ cube (q + 1), Φ x ∈ O := fun x hx => hKO ⟨x, hx, rfl⟩
  have hdiffa : ∀ m w, DifferentiableAt ℝ (a m) w := fun m w =>
    ((ha m).differentiable (by simp)) w
  have hfact : (q.factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos q).ne'
  -- the expansion on `O`
  have hexp : ∀ w ∈ O, ∀ v : Fin q → Fin (N + N) → ℝ,
      ∑ m, a m w * (Problem26.S4.detForm m v : ℂ) = ρR ρ w v := by
    intro w hw v
    have := FormExpand.factorial_mul_apply (ρR ρ w) v
    simp only [haO _ w hw]
    rw [← mul_right_inj' hfact, this, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    field_simp
    exact mul_comm _ _
  have DΦ : Problem26.S4.TameData Φ := (Problem26.S4U.tame_of_sas hΦsa).2.some
  have hfaceΦ : ∀ (i : Fin (q + 1)) (ε : ℝ), ε ∈ ({0, 1} : Set ℝ) →
      Problem26.S4U.SAS q _ (Φ ∘ Problem26.S4.face i ε) := fun i ε hε =>
    Problem26.S4U.sas_face hΦsa i hε
  -- the face integrands
  have hface : ∀ (i : Fin (q + 1)) (ε : ℝ), ε ∈ ({0, 1} : Set ℝ) → ∀ y ∈ cube q,
      DifferentiableAt ℝ (Φ ∘ Problem26.S4.face i ε) y →
      ∑ m, Problem26.S4.Fint Φ (a m) m i ε y = fDens ρ (face i ε c) y := by
    intro i ε hε y hy hd
    have hmem : Problem26.S4.face i ε y ∈ cube (q + 1) :=
      Problem26.S4.face_mem_cube (by rcases hε with rfl | rfl <;> simp) hy
    have hg : face i ε c = fun y => ofRL ((Φ ∘ Problem26.S4.face i ε) y) := by
      funext y; exact (ofRL_toRL _).symm
    have hgd : DifferentiableAt ℝ (face i ε c) y := by
      rw [hg]; exact ofRL.differentiableAt.comp y hd
    have hJ : ∀ m, Problem26.S4.J (Φ ∘ Problem26.S4.face i ε) m y =
        Problem26.S4.detForm m
          (fun j => toRL (fderiv ℝ (face i ε c) y (Pi.single j 1))) := by
      intro m
      rw [Problem26.S4.J_eq_detForm]
      congr 1; funext j
      have : (Φ ∘ Problem26.S4.face i ε) = toRL ∘ face i ε c := rfl
      rw [this, (toRL.hasFDerivAt.comp y hgd.hasFDerivAt).fderiv]
      rfl
    simp only [Problem26.S4.Fint, hJ]
    rw [hexp _ (hmemK _ hmem)]
    simp only [ρR, ContinuousAlternatingMap.compContinuousLinearMap_apply, fDens]
    rw [show ofRL (Φ (Problem26.S4.face i ε y)) = face i ε c y from ofRL_toRL _]
    congr 1
    funext j; simp only [Function.comp_apply, ofRL_toRL]
  -- the interior integrands
  have hint : ∀ u ∈ Problem26.S4.OCube (q + 1), DifferentiableAt ℝ Φ u →
      ∑ m, Problem26.S4.Tint Φ (a m) m u = 0 := by
    intro u hu hd
    have hucube : u ∈ cube (q + 1) := Problem26.S4.oCube_subset _ hu
    set v : Fin (q + 1) → Fin (N + N) → ℝ := fun j => fderiv ℝ Φ u (Pi.single j 1) with hv
    have hformd : ∀ m w, DifferentiableAt ℝ (Problem26.S4.formW (a m) m) w :=
      fun m w => (Problem26.S4.smulRightL _).differentiableAt.comp w (hdiffa m w)
    have h1 : ∀ m, Problem26.S4.Tint Φ (a m) m u =
        extDeriv (Problem26.S4.formW (a m) m) (Φ u) v := by
      intro m
      rw [Problem26.S4.extDeriv_formW (hdiffa m _)]
      simp only [Problem26.S4.Tint, Problem26.S4.J_eq_detForm, hv]
    simp only [h1]
    have hsum : ∑ m, extDeriv (Problem26.S4.formW (a m) m) (Φ u) v =
        extDeriv (fun w => ∑ m, Problem26.S4.formW (a m) m w) (Φ u) v := by
      rw [extDeriv_finset_sum _ _ (fun m _ => hformd m _)]
      simp only [ContinuousAlternatingMap.sum_apply]
    rw [hsum]
    have hcu : ofRL (Φ u) = c u := ofRL_toRL _
    have hWu : c u ∈ W := hXW (hcX u hucube)
    have hρd : DifferentiableAt ℝ ρ (ofRL (Φ u)) := by
      rw [hcu]
      exact ((hρ.differentiableOn (by simp)) _ hWu).differentiableAt (hW.mem_nhds hWu)
    have hev : (fun w => ∑ m, Problem26.S4.formW (a m) m w) =ᶠ[𝓝 (Φ u)] ρR ρ := by
      filter_upwards [hO.mem_nhds (hmemK u hucube)] with w hw
      ext v'
      simp only [ContinuousAlternatingMap.sum_apply, Problem26.S4.formW_apply]
      rw [← hexp w hw v']
      exact Finset.sum_congr rfl fun m _ => mul_comm _ _
    rw [hev.extDeriv_eq]
    have hpull := extDeriv_pullback (r := 2) hρd
      (ofRL : (Fin (N + N) → ℝ) →L[ℝ] (Fin N → ℂ)).contDiff.contDiffAt (by simp)
    rw [show ρR ρ = fun w => (ρ (ofRL w)).compContinuousLinearMap (fderiv ℝ ofRL w) from
      funext fun w => by rw [ContinuousLinearMap.fderiv]; rfl, hpull,
      ContinuousAlternatingMap.compContinuousLinearMap_apply, ContinuousLinearMap.fderiv, hcu]
    have hcd : DifferentiableAt ℝ c u := by rw [hcΦ]; exact ofRL.differentiableAt.comp u hd
    have hDc : (fun j => ofRL (v j)) = fun j => fderiv ℝ c u (Pi.single j 1) := by
      funext j
      rw [hcΦ, show (fun x => ofRL (Φ x)) = ofRL ∘ Φ from rfl,
        (ofRL.hasFDerivAt.comp u hd.hasFDerivAt).fderiv]
      rfl
    rw [show (⇑ofRL ∘ v) = fun j => ofRL (v j) from rfl, hDc]
    refine hcl _ (hcX u hucube) _ fun j => tanP_of_eventually P hcd ?_ _
    filter_upwards [(Problem26.S4.isOpen_oCube _).mem_nhds hu] with x' hx'
    exact hX _ (hcX u hucube) _ (hcX x' (Problem26.S4.oCube_subset _ hx'))
  -- integrability
  have hTint : ∀ m, IntegrableOn (Problem26.S4.Tint Φ (a m) m) (Problem26.S4.Cube (q + 1)) := by
    intro m
    unfold Problem26.S4.Tint
    refine integrable_finsetSum _ fun l _ => ?_
    exact IntegrableOn.continuousOn_mul ((((ha m).continuous_fderiv (by simp)).clm_apply
      continuous_const).comp_continuousOn hΦc) ((DΦ.integrableOn_J _).ofReal) isCompact_Icc
  have hFint : ∀ m (i : Fin (q + 1)) (ε : ℝ), ε ∈ ({0, 1} : Set ℝ) →
      IntegrableOn (Problem26.S4.Fint Φ (a m) m i ε) (Problem26.S4.Cube q) := by
    intro m i ε hε
    have D' := (Problem26.S4U.tame_of_sas (hfaceΦ i ε hε)).2.some
    exact IntegrableOn.continuousOn_mul
      ((ha m).continuous.comp_continuousOn (hfaceΦ i ε hε).continuousOn)
      ((D'.integrableOn_J _).ofReal) isCompact_Icc
  have hfaceInt : ∀ (i : Fin (q + 1)) (ε : ℝ), ε ∈ ({0, 1} : Set ℝ) →
      ∫ y in Problem26.S4.Cube q, ∑ m, Problem26.S4.Fint Φ (a m) m i ε y =
        ∫ y in cube q, fDens ρ (face i ε c) y := by
    intro i ε hε
    have D' := (Problem26.S4U.tame_of_sas (hfaceΦ i ε hε)).2.some
    refine integral_congr_ae ?_
    filter_upwards [D'.ae_diff, ae_restrict_mem measurableSet_Icc] with y hd hy
    exact hface i ε hε y hy hd
  -- assembly
  have hSt : ∀ m, ∫ u in Problem26.S4.Cube (q + 1), Problem26.S4.Tint Φ (a m) m u
      = Problem26.S4.bdry (Problem26.S4.Fint Φ (a m) m) := fun m =>
    Problem26.S4U.stokesSAS hΦsa (ha m) _
  have hOc : ∀ᵐ u ∂(volume.restrict (Problem26.S4.Cube (q + 1))),
      u ∈ Problem26.S4.OCube (q + 1) := by
    rw [ae_restrict_iff' measurableSet_Icc, ae_iff]
    refine measure_mono_null (fun u hu => ?_) (Problem26.S4.cube_compl_null _)
    simp only [Set.mem_ofPred_eq, not_imp] at hu
    exact hu
  have hL : ∑ m, ∫ u in Problem26.S4.Cube (q + 1), Problem26.S4.Tint Φ (a m) m u = 0 := by
    have h0 : ∫ u in Problem26.S4.Cube (q + 1), ∑ m, Problem26.S4.Tint Φ (a m) m u = 0 := by
      rw [integral_congr_ae (g := fun _ => (0 : ℂ)) ?_]
      · simp
      filter_upwards [DΦ.ae_diff, hOc] with u hd hu
      exact hint u hu hd
    rw [← h0, integral_finsetSum _ (fun m _ => hTint m)]
  have hi : ∀ i : Fin (q + 1), (-1 : ℂ) ^ (i : ℕ) * ((∫ y in cube q, fDens ρ (face i 1 c) y)
      - ∫ y in cube q, fDens ρ (face i 0 c) y) = ∑ m, (-1 : ℂ) ^ (i : ℕ) *
        ((∫ y in Problem26.S4.Cube q, Problem26.S4.Fint Φ (a m) m i 1 y) -
          ∫ y in Problem26.S4.Cube q, Problem26.S4.Fint Φ (a m) m i 0 y) := by
    intro i
    have h1 : (1 : ℝ) ∈ ({0, 1} : Set ℝ) := by simp
    have h0 : (0 : ℝ) ∈ ({0, 1} : Set ℝ) := by simp
    rw [← hfaceInt i 1 h1, ← hfaceInt i 0 h0,
      integral_finsetSum _ (fun m _ => hFint m i 1 h1),
      integral_finsetSum _ (fun m _ => hFint m i 0 h0),
      ← Finset.sum_sub_distrib, Finset.mul_sum]
  have hR : ∑ m, Problem26.S4.bdry (Problem26.S4.Fint Φ (a m) m) =
      ∑ i : Fin (q + 1), (-1 : ℂ) ^ (i : ℕ) * ((∫ y in cube q, fDens ρ (face i 1 c) y)
        - ∫ y in cube q, fDens ρ (face i 0 c) y) := by
    simp only [Problem26.S4.bdry, hi]
    rw [Finset.sum_comm]
  have hfin : ∑ i : Fin (q + 1), (-1 : ℂ) ^ (i : ℕ) *
      ((∫ y in cube q, fDens ρ (face i 1 c) y) - ∫ y in cube q, fDens ρ (face i 0 c) y) = 0 := by
    rw [← hR, ← hL]
    simp only [hSt]
  rw [fPer_bdryCube, ← neg_eq_zero, ← Finset.sum_neg_distrib, ← hfin]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

end FormStokes

end SemialgMoments.ArithVar.VarN
