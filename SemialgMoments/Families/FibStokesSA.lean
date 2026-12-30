module

public import SemialgMoments.Families.NoOS
public import SemialgMoments.Families.StokesSm
public import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Stokes' theorem on the fibre for continuous semialgebraic cubes

**`fibPerC_bdryCube_eq_zero_sa`**: if `c` is a continuous semialgebraic `(q+1)`-cube (real
parameters allowed) mapping `[0,1]^{q+1}` into `F_s ∩ Y` off `∇_z U = 0`, then
`fibPerC (∂c) = 0`.

Proof. Identify `ℂ^N = ℝ^{2N}` (`toRL`, `ofRL`). The residue form `α` is a sum of basis forms
`A_{m,s} dw_{c(m,s)}` (`α_expand`: Laplace expansion along the `v`-column, then real and imaginary
parts of the rows). Cut the coefficients off smoothly near the compact image and apply Stokes for
continuous semialgebraic maps (`Problem26.S4U.stokesSAU`, the parametric port of the OpenAI
rectilinearisation). Almost everywhere (the maps are tame) the face integrands sum to `resDens` and
the interior integrands sum to `dα` evaluated on tangent vectors of `F_s`, which vanishes
(`extDeriv_α_eq_zero`).
-/

@[expose] public section
noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped ContDiff Manifold

namespace SemialgMoments.ArithVar.VarN

open OAI.NumberTheory.Transcendence.Geo
open CubeDatum FibStokes LerayCalc

local notation "Uℝ" => (Set.univ : Set ℝ)

namespace FibStokesSA

variable {N : ℕ}

/-- Realification `ℂ^N → ℝ^{N+N}`. -/
def toRL : (Fin N → ℂ) →L[ℝ] (Fin (N + N) → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun y => Fin.append (fun m => (y m).re) (fun m => (y m).im)
      map_add' := fun y y' => by
        funext l; refine Fin.addCases (fun m => ?_) (fun m => ?_) l
        · simp only [Pi.add_apply, Fin.append_left, Complex.add_re]
        · simp only [Pi.add_apply, Fin.append_right, Complex.add_im]
      map_smul' := fun r y => by
        funext l; refine Fin.addCases (fun m => ?_) (fun m => ?_) l
        · simp only [Pi.smul_apply, Fin.append_left, Complex.smul_re, RingHom.id_apply]
        · simp only [Pi.smul_apply, Fin.append_right, Complex.smul_im, RingHom.id_apply] }

/-- Inverse of the realification. -/
def ofRL : (Fin (N + N) → ℝ) →L[ℝ] (Fin N → ℂ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w m => (w (Fin.castAdd N m) : ℂ) + (w (Fin.natAdd N m) : ℂ) * Complex.I
      map_add' := fun w w' => by funext m; apply Complex.ext <;> simp
      map_smul' := fun r w => by funext m; apply Complex.ext <;> simp }

theorem toRL_castAdd (y : Fin N → ℂ) (m : Fin N) : toRL y (Fin.castAdd N m) = (y m).re := by
  show Fin.append (fun m => (y m).re) (fun m => (y m).im) (Fin.castAdd N m) = _
  rw [Fin.append_left]

theorem toRL_natAdd (y : Fin N → ℂ) (m : Fin N) : toRL y (Fin.natAdd N m) = (y m).im := by
  show Fin.append (fun m => (y m).re) (fun m => (y m).im) (Fin.natAdd N m) = _
  rw [Fin.append_right]

theorem ofRL_apply (w : Fin (N + N) → ℝ) (m : Fin N) :
    ofRL w m = (w (Fin.castAdd N m) : ℂ) + (w (Fin.natAdd N m) : ℂ) * Complex.I := rfl

theorem ofRL_toRL (y : Fin N → ℂ) : ofRL (toRL y) = y := by
  funext m; rw [ofRL_apply, toRL_castAdd, toRL_natAdd]; exact Complex.re_add_im _

theorem toRL_ofRL (w : Fin (N + N) → ℝ) : toRL (ofRL w) = w := by
  funext l
  refine Fin.addCases (fun m => ?_) (fun m => ?_) l
  · rw [toRL_castAdd]; simp [ofRL_apply]
  · rw [toRL_natAdd]; simp [ofRL_apply]

theorem sa_toRL : SA Uℝ (toRL : (Fin N → ℂ) → (Fin (N + N) → ℝ)) := by
  refine SA.pi fun l => ?_
  refine Fin.addCases (fun m => ?_) (fun m => ?_) l
  · simp only [toRL_castAdd]; sadef
  · simp only [toRL_natAdd]; sadef

/-- A complex determinant as a sum of real determinants of mixed real and imaginary parts. -/
theorem det_complex_expand {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) :
    M.det = ∑ s : Finset (Fin n), (∏ a, if a ∈ s then (1 : ℂ) else Complex.I) *
      (((Matrix.of fun a j => if a ∈ s then (M a j).re else (M a j).im).det : ℝ) : ℂ) := by
  classical
  set P : Fin n → Fin n → ℂ := fun a j => ((M a j).re : ℂ)
  set Q : Fin n → Fin n → ℂ := fun a j => Complex.I * ((M a j).im : ℂ)
  have hN : M = P + Q := by
    funext a j
    simp only [P, Q, Pi.add_apply]
    rw [mul_comm]; exact (Complex.re_add_im (M a j)).symm
  have hexp : M.det = ∑ s : Finset (Fin n), Matrix.det (s.piecewise P Q) := by
    rw [hN]
    exact (Matrix.detRowAlternating (n := Fin n) (R := ℂ)).toMultilinearMap.map_add_univ P Q
  rw [hexp]
  refine Finset.sum_congr rfl fun s _ => ?_
  have hpw : (s.piecewise P Q : Matrix (Fin n) (Fin n) ℂ) =
      Matrix.of fun a j => (if a ∈ s then (1 : ℂ) else Complex.I) *
        (Complex.ofRealHom.mapMatrix
          (Matrix.of fun a j => if a ∈ s then (M a j).re else (M a j).im)) a j := by
    funext a j
    simp only [Finset.piecewise, P, Q, Matrix.of_apply, RingHom.mapMatrix_apply, Matrix.map_apply]
    split_ifs <;> simp
  rw [hpw, Matrix.det_mul_column, ← RingHom.map_det, Complex.ofRealHom_eq_coe]

/-- `ExtDeriv` of a finite sum of forms. -/
theorem extDeriv_finset_sum {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ} {ι : Type*} (S : Finset ι)
    (om : ι → E → E [⋀^Fin n]→L[ℝ] F) {x : E} (h : ∀ i ∈ S, DifferentiableAt ℝ (om i) x) :
    extDeriv (fun y => ∑ i ∈ S, om i y) x = ∑ i ∈ S, extDeriv (om i) x := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    rw [extDeriv, fderiv_fun_const]
    ext v
    simp [ContinuousAlternatingMap.alternatizeUncurryFin_apply]
  | insert a S ha ih =>
    simp only [Finset.sum_insert ha]
    rw [extDeriv_fun_add (h a (Finset.mem_insert_self _ _))
      (DifferentiableAt.fun_sum fun i hi => h i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => h i (Finset.mem_insert_of_mem hi)]

/-- A smooth cutoff equal to `1` near a compact set, vanishing near the complement of a closed
subset of a given open neighbourhood. -/
theorem exists_cutoff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {K W : Set E} (hK : IsCompact K) (hW : IsOpen W) (hKW : K ⊆ W) :
    ∃ χ : E → ℝ, ContDiff ℝ ∞ χ ∧ (∃ O, IsOpen O ∧ K ⊆ O ∧ ∀ x ∈ O, χ x = 1) ∧
      ∃ C, IsClosed C ∧ C ⊆ W ∧ ∀ x ∉ C, χ =ᶠ[𝓝 x] 0 := by
  obtain ⟨δ, hδ, hδW⟩ := hK.exists_cthickening_subset_open hW hKW
  obtain ⟨f, hf, -, hfs, hft⟩ := exists_contMDiff_support_eq_eq_one_iff 𝓘(ℝ, E) (n := (⊤ : ℕ∞))
    (isOpen_thickening (δ := δ) (E := K)) (isClosed_cthickening (δ := δ / 2) (E := K))
    (cthickening_subset_thickening' hδ (half_lt_self hδ) K)
  refine ⟨f, contMDiff_iff_contDiff.1 hf, ⟨thickening (δ / 2) K, isOpen_thickening,
    self_subset_thickening (half_pos hδ) K, fun x hx => (hft x).1
      (thickening_subset_cthickening _ _ hx)⟩, cthickening δ K, isClosed_cthickening, hδW,
    fun x hx => ?_⟩
  filter_upwards [isClosed_cthickening.isOpen_compl.mem_nhds hx] with x' hx'
  have : x' ∉ Function.support f := by
    rw [hfs]; exact fun h => hx' (thickening_subset_cthickening _ _ h)
  simpa using this

variable (𝔇 : CubeDatum)

/-- Position of `z_k` among the coordinates. -/
def zpos (k : Fin (𝔇.q + 1)) : Fin 𝔇.N := Fin.castAdd 𝔇.k k

/-- The real coordinates of the basis form indexed by `(m, s)`. -/
def cidx (m : Fin (𝔇.q + 1)) (s : Finset (Fin 𝔇.q)) : Fin 𝔇.q → Fin (𝔇.N + 𝔇.N) :=
  fun a => if a ∈ s then Fin.castAdd 𝔇.N (zpos 𝔇 (m.succAbove a))
    else Fin.natAdd 𝔇.N (zpos 𝔇 (m.succAbove a))

/-- The coefficient of the basis form indexed by `(m, s)`. -/
def coef (m : Fin (𝔇.q + 1)) (s : Finset (Fin 𝔇.q)) (y : Fin 𝔇.N → ℂ) : ℂ :=
  (-1) ^ (m : ℕ) * hvec 𝔇 y m * ∏ a, if a ∈ s then (1 : ℂ) else Complex.I

/-- **The residue form in real basis forms.** -/
theorem α_expand (y : Fin 𝔇.N → ℂ) (u : Fin 𝔇.q → Fin 𝔇.N → ℂ) :
    α 𝔇 y u = ∑ m, ∑ s, coef 𝔇 m s y *
      (Problem26.S4.detForm (cidx 𝔇 m s) (fun j => toRL (u j)) : ℂ) := by
  rw [α_apply, Matrix.det_succ_column_zero]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [Matrix.of_apply, Fin.cases_zero]
  rw [det_complex_expand, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [Matrix.submatrix_apply, Matrix.of_apply, Fin.cases_succ]
  rw [Problem26.S4.detForm_apply,
    ← Matrix.det_transpose (Matrix.of fun j i => toRL (u j) (cidx 𝔇 m s i))]
  have hM : (Matrix.of fun j i => toRL (u j) (cidx 𝔇 m s i)).transpose =
      Matrix.of fun a j => if a ∈ s then (u j (zpos 𝔇 (m.succAbove a))).re
        else (u j (zpos 𝔇 (m.succAbove a))).im := by
    ext a j
    simp only [Matrix.transpose_apply, Matrix.of_apply, cidx]
    split_ifs
    · exact toRL_castAdd _ _
    · exact toRL_natAdd _ _
  rw [hM]
  simp only [coef, Matrix.submatrix_apply, Matrix.of_apply, Fin.cases_succ, zpos]
  ring

variable {𝔇}

/-- **Stokes on the fibre for a continuous semialgebraic cube.** -/
theorem fibPerC_bdryCube_eq_zero_sas (s₀ : ℂ) (c : Cub (𝔇.q + 1) 𝔇.N)
    (hsa : Problem26.S4U.SAS (𝔇.q + 1) (𝔇.N + 𝔇.N) fun x => toRL (c x))
    (hcont : ContinuousOn c (cube (𝔇.q + 1)))
    (hcube : ∀ x ∈ cube (𝔇.q + 1), c x ∈ 𝔇.Y ∧ MvPolynomial.eval (c x) 𝔇.U = s₀ ∧
      gradSq 𝔇 (c x) ≠ 0) :
    fibPerC 𝔇 (bdryCube c) = 0 := by
  classical
  have hGc : ∀ x ∈ cube (𝔇.q + 1), c x ∈ G 𝔇 := fun x hx =>
    ⟨ExplLift.dJ_ne_of_mem_Y 𝔇 (hcube x hx).1, (hcube x hx).2.2⟩
  set Φ : (Fin (𝔇.q + 1) → ℝ) → (Fin (𝔇.N + 𝔇.N) → ℝ) := fun x => toRL (c x) with hΦ
  have hΦsa : Problem26.S4U.SAS _ _ Φ := hsa
  have hΦc : ContinuousOn Φ (cube (𝔇.q + 1)) := toRL.continuous.comp_continuousOn hcont
  have hcΦ : c = fun x => ofRL (Φ x) := funext fun x => (ofRL_toRL _).symm
  set K := Φ '' cube (𝔇.q + 1) with hKdef
  have hK : IsCompact K := isCompact_Icc.image_of_continuousOn hΦc
  have hW : IsOpen (ofRL ⁻¹' G 𝔇) := (isOpen_G 𝔇).preimage ofRL.continuous
  have hKW : K ⊆ ofRL ⁻¹' G 𝔇 := by
    rintro _ ⟨x, hx, rfl⟩
    show ofRL (toRL (c x)) ∈ G 𝔇
    rw [ofRL_toRL]; exact hGc x hx
  obtain ⟨χ, hχ, ⟨O, hO, hKO, hχO⟩, C, hC, hCW, hχC⟩ := exists_cutoff hK hW hKW
  set a : Fin (𝔇.q + 1) → Finset (Fin 𝔇.q) → (Fin (𝔇.N + 𝔇.N) → ℝ) → ℂ :=
    fun m s w => (χ w : ℂ) * coef 𝔇 m s (ofRL w) with ha_def
  have ha : ∀ m s, ContDiff ℝ ∞ (a m s) := by
    intro m s
    refine contDiff_iff_contDiffAt.2 fun w => ?_
    by_cases hw : w ∈ C
    · have hG : ofRL w ∈ G 𝔇 := hCW hw
      have hco : ContDiffAt ℝ ∞ (coef 𝔇 m s) (ofRL w) := by
        have hh : ContDiffAt ℝ ∞ (fun y => hvec 𝔇 y m) (ofRL w) :=
          contDiffAt_pi.1 ((contDiffOn_hvec 𝔇).contDiffAt ((isOpen_G 𝔇).mem_nhds hG)) m
        exact (contDiffAt_const.mul hh).mul contDiffAt_const
      exact (Complex.ofRealCLM.contDiff.comp hχ).contDiffAt.mul
        (hco.comp w ofRL.contDiff.contDiffAt)
    · exact (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
        ((hχC w hw).mono fun w' h => by simp [ha_def, h])
  have haO : ∀ m s, ∀ w ∈ O, a m s w = coef 𝔇 m s (ofRL w) := fun m s w hw => by
    simp only [ha_def, hχO w hw, Complex.ofReal_one, one_mul]
  have hmemK : ∀ x ∈ cube (𝔇.q + 1), Φ x ∈ O := fun x hx => hKO ⟨x, hx, rfl⟩
  have hdiffa : ∀ m s w, DifferentiableAt ℝ (a m s) w := fun m s w =>
    ((ha m s).differentiable (by simp)) w
  have DΦ : Problem26.S4.TameData Φ := (Problem26.S4U.tame_of_sas hΦsa).2.some
  have hfaceΦ : ∀ (i : Fin (𝔇.q + 1)) (ε : ℝ), ε ∈ ({0, 1} : Set ℝ) →
      Problem26.S4U.SAS 𝔇.q _ (Φ ∘ Problem26.S4.face i ε) := fun i ε hε =>
    Problem26.S4U.sas_face hΦsa i hε
  -- the face integrands
  have hface : ∀ (i : Fin (𝔇.q + 1)) (ε : ℝ), ε ∈ ({0, 1} : Set ℝ) → ∀ y ∈ cube 𝔇.q,
      DifferentiableAt ℝ (Φ ∘ Problem26.S4.face i ε) y →
      ∑ m, ∑ s, Problem26.S4.Fint Φ (a m s) (cidx 𝔇 m s) i ε y = resDens 𝔇 (face i ε c) y := by
    intro i ε hε y hy hd
    have hmem : Problem26.S4.face i ε y ∈ cube (𝔇.q + 1) :=
      Problem26.S4.face_mem_cube (by rcases hε with rfl | rfl <;> simp) hy
    have hg : face i ε c = fun y => ofRL ((Φ ∘ Problem26.S4.face i ε) y) := by
      funext y; exact (ofRL_toRL _).symm
    have hgd : DifferentiableAt ℝ (face i ε c) y := by
      rw [hg]; exact ofRL.differentiableAt.comp y hd
    have hJ : ∀ m s, Problem26.S4.J (Φ ∘ Problem26.S4.face i ε) (cidx 𝔇 m s) y =
        Problem26.S4.detForm (cidx 𝔇 m s)
          (fun j => toRL (fderiv ℝ (face i ε c) y (Pi.single j 1))) := by
      intro m s
      rw [Problem26.S4.J_eq_detForm]
      congr 1; funext j
      have : (Φ ∘ Problem26.S4.face i ε) = toRL ∘ face i ε c := rfl
      rw [this, (toRL.hasFDerivAt.comp y hgd.hasFDerivAt).fderiv]
      rfl
    have hco : ∀ m s, a m s (Φ (Problem26.S4.face i ε y)) = coef 𝔇 m s (face i ε c y) :=
      fun m s => by rw [haO m s _ (hmemK _ hmem), ofRL_toRL]; rfl
    simp only [Problem26.S4.Fint, hJ, hco]
    rw [← α_expand 𝔇 (face i ε c y) (fun j => fderiv ℝ (face i ε c) y (Pi.single j 1)),
      α_apply, resDens]
    simp only [hvec]
    rw [det_cases_mul]
    congr 1; congr 1
    ext k j
    refine Fin.cases ?_ (fun j => ?_) j
    · simp
    · simp only [Matrix.of_apply, Fin.cases_succ, CubeDatum.z]
      rw [fderiv_coord hgd]
  -- the interior integrands
  have hint : ∀ u ∈ Problem26.S4.OCube (𝔇.q + 1), DifferentiableAt ℝ Φ u →
      ∑ m, ∑ s, Problem26.S4.Tint Φ (a m s) (cidx 𝔇 m s) u = 0 := by
    intro u hu hd
    have hucube : u ∈ cube (𝔇.q + 1) := Problem26.S4.oCube_subset _ hu
    set v : Fin (𝔇.q + 1) → Fin (𝔇.N + 𝔇.N) → ℝ := fun j => fderiv ℝ Φ u (Pi.single j 1)
      with hv
    have hformd : ∀ m s w, DifferentiableAt ℝ (Problem26.S4.formW (a m s) (cidx 𝔇 m s)) w :=
      fun m s w => (Problem26.S4.smulRightL _).differentiableAt.comp w (hdiffa m s w)
    have h1 : ∀ m s, Problem26.S4.Tint Φ (a m s) (cidx 𝔇 m s) u =
        extDeriv (Problem26.S4.formW (a m s) (cidx 𝔇 m s)) (Φ u) v := by
      intro m s
      rw [Problem26.S4.extDeriv_formW (hdiffa m s _)]
      simp only [Problem26.S4.Tint, Problem26.S4.J_eq_detForm, hv]
    simp only [h1]
    have hsum : ∑ m, ∑ s, extDeriv (Problem26.S4.formW (a m s) (cidx 𝔇 m s)) (Φ u) v =
        extDeriv (fun w => ∑ m, ∑ s, Problem26.S4.formW (a m s) (cidx 𝔇 m s) w) (Φ u) v := by
      rw [extDeriv_finset_sum _ _ (fun m _ => DifferentiableAt.fun_sum fun s _ => hformd m s _)]
      simp only [ContinuousAlternatingMap.sum_apply]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [extDeriv_finset_sum _ _ (fun s _ => hformd m s _)]
      simp only [ContinuousAlternatingMap.sum_apply]
    rw [hsum]
    have hG : c u ∈ G 𝔇 := hGc u hucube
    have hev : (fun w => ∑ m, ∑ s, Problem26.S4.formW (a m s) (cidx 𝔇 m s) w) =ᶠ[𝓝 (Φ u)]
        fun w => (α 𝔇 (ofRL w)).compContinuousLinearMap (fderiv ℝ ofRL w) := by
      filter_upwards [hO.mem_nhds (hmemK u hucube)] with w hw
      ext v'
      simp only [ContinuousAlternatingMap.sum_apply, Problem26.S4.formW_apply,
        ContinuousAlternatingMap.compContinuousLinearMap_apply, ContinuousLinearMap.fderiv,
        α_expand, Function.comp_apply, toRL_ofRL, haO _ _ w hw]
      exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun s _ => mul_comm _ _
    have hcu : ofRL (Φ u) = c u := ofRL_toRL _
    rw [hev.extDeriv_eq, extDeriv_pullback (r := 2) (by rw [hcu]; exact differentiableAt_α 𝔇 hG)
      ofRL.contDiff.contDiffAt (by simp)]
    rw [ContinuousAlternatingMap.compContinuousLinearMap_apply, ContinuousLinearMap.fderiv, hcu]
    have hcd : DifferentiableAt ℝ c u := by rw [hcΦ]; exact ofRL.differentiableAt.comp u hd
    have hDc : (fun j => ofRL (v j)) = fun j => fderiv ℝ c u (Pi.single j 1) := by
      funext j
      rw [hcΦ, show (fun x => ofRL (Φ x)) = ofRL ∘ Φ from rfl,
        (ofRL.hasFDerivAt.comp u hd.hasFDerivAt).fderiv]
      rfl
    rw [show (⇑ofRL ∘ v) = fun j => ofRL (v j) from rfl, hDc]
    have hYev : ∀ᶠ x' in 𝓝 u, c x' ∈ 𝔇.Y ∧ MvPolynomial.eval (c x') 𝔇.U = s₀ :=
      Filter.eventually_of_mem ((Problem26.S4.isOpen_oCube _).mem_nhds hu) fun x' hx' =>
        ⟨(hcube x' (Problem26.S4.oCube_subset _ hx')).1,
          (hcube x' (Problem26.S4.oCube_subset _ hx')).2.1⟩
    refine extDeriv_α_eq_zero 𝔇 hYev.self_of_nhds.1 hG _ (fun j i =>
      tangent_of_eventually_mem 𝔇 hcd (hYev.mono fun _ h => h.1) _ i) fun j => ?_
    rw [← fderiv_eval_comp _ hcd]
    have : (fun x' => MvPolynomial.eval (c x') 𝔇.U) =ᶠ[𝓝 u] fun _ => s₀ :=
      hYev.mono fun _ h => h.2
    rw [this.fderiv_eq]; simp
  -- integrability
  have hTint : ∀ m s, IntegrableOn (Problem26.S4.Tint Φ (a m s) (cidx 𝔇 m s))
      (Problem26.S4.Cube (𝔇.q + 1)) := by
    intro m s
    unfold Problem26.S4.Tint
    refine integrable_finsetSum _ fun l _ => ?_
    exact IntegrableOn.continuousOn_mul ((((ha m s).continuous_fderiv (by simp)).clm_apply
      continuous_const).comp_continuousOn hΦc) ((DΦ.integrableOn_J _).ofReal) isCompact_Icc
  have hFint : ∀ m s (i : Fin (𝔇.q + 1)) (ε : ℝ), ε ∈ ({0, 1} : Set ℝ) →
      IntegrableOn (Problem26.S4.Fint Φ (a m s) (cidx 𝔇 m s) i ε) (Problem26.S4.Cube 𝔇.q) := by
    intro m s i ε hε
    have D' := (Problem26.S4U.tame_of_sas (hfaceΦ i ε hε)).2.some
    exact IntegrableOn.continuousOn_mul
      ((ha m s).continuous.comp_continuousOn (hfaceΦ i ε hε).continuousOn)
      ((D'.integrableOn_J _).ofReal) isCompact_Icc
  have hfaceInt : ∀ (i : Fin (𝔇.q + 1)) (ε : ℝ), ε ∈ ({0, 1} : Set ℝ) →
      ∫ y in Problem26.S4.Cube 𝔇.q, ∑ m, ∑ s, Problem26.S4.Fint Φ (a m s) (cidx 𝔇 m s) i ε y =
        ∫ y in cube 𝔇.q, resDens 𝔇 (face i ε c) y := by
    intro i ε hε
    have D' := (Problem26.S4U.tame_of_sas (hfaceΦ i ε hε)).2.some
    refine integral_congr_ae ?_
    filter_upwards [D'.ae_diff, ae_restrict_mem measurableSet_Icc] with y hd hy
    exact hface i ε hε y hy hd
  -- assembly
  have hSt : ∀ m s, ∫ u in Problem26.S4.Cube (𝔇.q + 1), Problem26.S4.Tint Φ (a m s) (cidx 𝔇 m s) u
      = Problem26.S4.bdry (Problem26.S4.Fint Φ (a m s) (cidx 𝔇 m s)) := fun m s =>
    Problem26.S4U.stokesSAS hΦsa (ha m s) _
  have hOc : ∀ᵐ u ∂(volume.restrict (Problem26.S4.Cube (𝔇.q + 1))),
      u ∈ Problem26.S4.OCube (𝔇.q + 1) := by
    rw [ae_restrict_iff' measurableSet_Icc, ae_iff]
    refine measure_mono_null (fun u hu => ?_) (Problem26.S4.cube_compl_null _)
    simp only [Set.mem_ofPred_eq, not_imp] at hu
    exact hu
  have hL : ∑ m, ∑ s, ∫ u in Problem26.S4.Cube (𝔇.q + 1),
      Problem26.S4.Tint Φ (a m s) (cidx 𝔇 m s) u = 0 := by
    have h0 : ∫ u in Problem26.S4.Cube (𝔇.q + 1),
        ∑ m, ∑ s, Problem26.S4.Tint Φ (a m s) (cidx 𝔇 m s) u = 0 := by
      rw [integral_congr_ae (g := fun _ => (0 : ℂ)) ?_]
      · simp
      filter_upwards [DΦ.ae_diff, hOc] with u hd hu
      exact hint u hu hd
    rw [← h0, integral_finsetSum _ (fun m _ => integrable_finsetSum _ fun s _ => hTint m s)]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [integral_finsetSum _ fun s _ => hTint m s]
  have hi : ∀ i : Fin (𝔇.q + 1), (-1 : ℂ) ^ (i : ℕ) * ((∫ y in cube 𝔇.q, resDens 𝔇 (face i 1 c) y)
      - ∫ y in cube 𝔇.q, resDens 𝔇 (face i 0 c) y) = ∑ m, ∑ s, (-1 : ℂ) ^ (i : ℕ) *
        ((∫ y in Problem26.S4.Cube 𝔇.q, Problem26.S4.Fint Φ (a m s) (cidx 𝔇 m s) i 1 y) -
          ∫ y in Problem26.S4.Cube 𝔇.q, Problem26.S4.Fint Φ (a m s) (cidx 𝔇 m s) i 0 y) := by
    intro i
    have h1 : (1 : ℝ) ∈ ({0, 1} : Set ℝ) := by simp
    have h0 : (0 : ℝ) ∈ ({0, 1} : Set ℝ) := by simp
    rw [← hfaceInt i 1 h1, ← hfaceInt i 0 h0,
      integral_finsetSum _ (fun m _ => integrable_finsetSum _ fun s _ => hFint m s i 1 h1),
      integral_finsetSum _ (fun m _ => integrable_finsetSum _ fun s _ => hFint m s i 0 h0),
      ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [integral_finsetSum _ (fun s _ => hFint m s i 1 h1),
      integral_finsetSum _ (fun s _ => hFint m s i 0 h0), ← Finset.sum_sub_distrib,
      Finset.mul_sum]
  have hR : ∑ m, ∑ s, Problem26.S4.bdry (Problem26.S4.Fint Φ (a m s) (cidx 𝔇 m s)) =
      ∑ i : Fin (𝔇.q + 1), (-1 : ℂ) ^ (i : ℕ) * ((∫ y in cube 𝔇.q, resDens 𝔇 (face i 1 c) y)
        - ∫ y in cube 𝔇.q, resDens 𝔇 (face i 0 c) y) := by
    simp only [Problem26.S4.bdry, hi]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.sum_comm]
  have hfin : ∑ i : Fin (𝔇.q + 1), (-1 : ℂ) ^ (i : ℕ) *
      ((∫ y in cube 𝔇.q, resDens 𝔇 (face i 1 c) y) -
        ∫ y in cube 𝔇.q, resDens 𝔇 (face i 0 c) y) = 0 := by
    rw [← hR, ← hL]
    simp only [hSt]
  rw [fibPerC_bdryCube, ← neg_eq_zero, ← Finset.sum_neg_distrib, ← hfin]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring


/-- **Stokes on the fibre for a continuous semialgebraic cube.** -/
theorem fibPerC_bdryCube_eq_zero_sa (s₀ : ℂ) (c : Cub (𝔇.q + 1) 𝔇.N) (hsa : SA Uℝ c)
    (hcont : ContinuousOn c (cube (𝔇.q + 1)))
    (hcube : ∀ x ∈ cube (𝔇.q + 1), c x ∈ 𝔇.Y ∧ MvPolynomial.eval (c x) 𝔇.U = s₀ ∧
      gradSq 𝔇 (c x) ≠ 0) :
    fibPerC 𝔇 (bdryCube c) = 0 :=
  fibPerC_bdryCube_eq_zero_sas s₀ c (Problem26.S4U.sas_of_sa (sa_toRL.comp hsa)
    (toRL.continuous.comp_continuousOn hcont)) hcont hcube

end FibStokesSA

end SemialgMoments.ArithVar.VarN
