module

public import SemialgMoments.Families.Invariance
public import SemialgMoments.New.ArithVarNTrivHyp
public import SemialgMoments.New.ArithVarNLerayCalc

/-!
# `LocTrivHyp` from a controlled lift of `∂/∂u`

`LocTrivHyp 𝔇` (local triviality of `U : (Y, D) → ℂ` on compacta, as an explicit isotopy, paper
Section 8.3) is derived here from a first-order hypothesis, `CtrlLiftHyp 𝔇`: off a finite set, near
the fibres over a closed disc `B̄(s₀, 3r)` there is a smooth vector field `ξ` on an open
neighbourhood `G₀` of `Y ∩ U⁻¹(B̄(s₀, 3r))` in `ℂ^N` with

* `D eqs_i (ξ) = 0` (tangent to the level sets of the equations of `Y`),
* `DU (ξ) = 1` (a lift of `∂/∂u`),
* `ξ_{z_j} = z_j (z_j - 1) b_j` with `b_j` continuous (tangent to the faces `z_j ∈ {0, 1}`),
* a growth bound in the coordinates `(y, 1/h(y))` of the closed embedding of `Y`:
  `‖ξ‖ + |h|⁻² ‖Dh(ξ)‖ ≤ C (1 + ‖y‖ + |h|⁻¹)` on `Y ∩ U⁻¹(B̄(s₀, 3r))`.

This is a Malgrange–Rabier type condition, the classical criterion for the absence of bifurcation
values at infinity (Rabier, Kurdyka–Orro–Simon, Jelonek); it involves no flows.  The isotopy is the
time-one map of the cut-off field `(a, y) ↦ β(a) ρ(U y) χ(y) (a - s₀) ξ(y)`, smooth in `(a, y)` by
`contDiff_flow1_param`.  The growth bound and Grönwall keep the trajectories from a compact `K` in a
compact part of `Y` where `χ = 1`; invariance of `Y`, of the faces and of `{h ≠ 0}` comes from
`IsTraj.const_of_deriv_zero` and the linear-equation lemmas; the fibre condition from uniqueness
for the scalar equation `w' = ρ(w) (a - s₀)` satisfied by `U` along the trajectories.

Main result: `locTrivHyp_of_ctrlLift : CtrlLiftHyp 𝔇 → LocTrivHyp 𝔇`, hence (by the existing
`locSysHyp_of_locTriv`) `LocSysHyp 𝔇`.
-/

@[expose] public section
noncomputable section

open Set Filter Topology Metric
open scoped NNReal ContDiff

namespace SemialgMoments.ArithVar.VarN

open CubeDatum LerayCalc SemialgMoments.Families

/-- **A controlled lift of `∂/∂u`** near the fibres over `B̄(s₀, 3r)`. -/
structure CtrlLift (𝔇 : CubeDatum) (s₀ : ℂ) (r : ℝ) where
  G₀ : Set (Fin 𝔇.N → ℂ)
  ξ : (Fin 𝔇.N → ℂ) → Fin 𝔇.N → ℂ
  b : Fin (𝔇.q + 1) → (Fin 𝔇.N → ℂ) → ℂ
  C : ℝ
  isOpen : IsOpen G₀
  smooth : ContDiffOn ℝ ∞ ξ G₀
  cont_b : ∀ j, ContinuousOn (b j) G₀
  h_ne : ∀ y ∈ G₀, MvPolynomial.eval y 𝔇.h ≠ 0
  cover : ∀ y ∈ 𝔇.Y, dist (MvPolynomial.eval y 𝔇.U) s₀ ≤ 3 * r → y ∈ G₀
  tangent : ∀ y ∈ G₀, ∀ i, polyD (𝔇.eqs i) y (ξ y) = 0
  lift : ∀ y ∈ G₀, polyD 𝔇.U y (ξ y) = 1
  face : ∀ y ∈ G₀, ∀ j, ξ y (Fin.castAdd 𝔇.k j) = 𝔇.z y j * (𝔇.z y j - 1) * b j y
  growth : ∀ y ∈ 𝔇.Y, dist (MvPolynomial.eval y 𝔇.U) s₀ ≤ 3 * r →
    ‖ξ y‖ + ‖(MvPolynomial.eval y 𝔇.h)⁻¹‖ ^ 2 * ‖polyD 𝔇.h y (ξ y)‖ ≤
      C * (1 + ‖y‖ + ‖(MvPolynomial.eval y 𝔇.h)⁻¹‖)

/-- **Controlled lifts off a finite set.** -/
def CtrlLiftHyp (𝔇 : CubeDatum) : Prop :=
  ∃ E : Set ℂ, E.Finite ∧ ∀ s₀ ∉ E, ∃ r > 0, Nonempty (CtrlLift 𝔇 s₀ r)

namespace CtrlIso

variable {𝔇 : CubeDatum} {s₀ : ℂ} {r : ℝ}

/-! ## Small lemmas -/

theorem gronwallBound_le_of_le {δ δ' K ε x : ℝ} (hδ : δ ≤ δ') (hx : 0 ≤ x) :
    gronwallBound δ K ε x ≤ gronwallBound δ' K ε x := by
  unfold gronwallBound
  split_ifs
  · nlinarith
  · nlinarith [Real.exp_pos (K * x)]

theorem continuous_polyD_apply {n : ℕ} (P : MvPolynomial (Fin n) ℂ) {f : (Fin n → ℂ) → Fin n → ℂ}
    {S : Set (Fin n → ℂ)} (hf : ContinuousOn f S) :
    ContinuousOn (fun y => polyD P y (f y)) S := by
  simp only [polyD_apply]
  exact continuousOn_finsetSum _ fun l _ =>
    ((MvPolynomial.continuous_eval _).continuousOn).mul
      ((continuous_apply l).comp_continuousOn hf)

theorem contDiff_mvEval {n : ℕ} (P : MvPolynomial (Fin n) ℂ) :
    ContDiff ℂ ∞ fun y : Fin n → ℂ => MvPolynomial.eval y P := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using contDiff_const
  | add p q hp hq => simpa using hp.add hq
  | mul_X p l hp => simpa using hp.mul (contDiff_apply ℂ ℂ l)

theorem tsupport_comp_snd {A B : Type*} [TopologicalSpace A] [TopologicalSpace B] {χ : B → ℝ} :
    tsupport (fun q : A × B => χ q.2) ⊆ Prod.snd ⁻¹' tsupport χ :=
  closure_minimal (fun q hq => subset_tsupport χ hq)
    ((isClosed_tsupport χ).preimage continuous_snd)

theorem ne_zero_mem_tsupport {B : Type*} [TopologicalSpace B] {χ : B → ℝ} {y : B}
    (h : χ y ≠ 0) : y ∈ tsupport χ := subset_tsupport χ h

/-! ## The cut-off field -/

/-- The cut-off field `(a, y) ↦ β(a) ρ(U y) χ(y) (a - s₀) ξ(y)`. -/
def field (L : CtrlLift 𝔇 s₀ r) (β ρ : ℂ → ℝ) (χ : (Fin 𝔇.N → ℂ) → ℝ)
    (q : ℂ × (Fin 𝔇.N → ℂ)) : Fin 𝔇.N → ℂ :=
  (β q.1 * ρ (MvPolynomial.eval q.2 𝔇.U)) • (χ q.2 • ((q.1 - s₀) • L.ξ q.2))

/-- Its scalar coefficient. -/
def coef (β ρ : ℂ → ℝ) (χ : (Fin 𝔇.N → ℂ) → ℝ) (a : ℂ) (y : Fin 𝔇.N → ℂ) : ℂ :=
  ((β a * ρ (MvPolynomial.eval y 𝔇.U) * χ y : ℝ) : ℂ) * (a - s₀)

theorem field_eq (L : CtrlLift 𝔇 s₀ r) (β ρ : ℂ → ℝ) (χ : (Fin 𝔇.N → ℂ) → ℝ) (a : ℂ)
    (y : Fin 𝔇.N → ℂ) : field L β ρ χ (a, y) = coef (s₀ := s₀) β ρ χ a y • L.ξ y := by
  simp only [field, coef, smul_smul, ← Complex.coe_smul]
  congr 1; push_cast; ring

theorem field_contDiff (L : CtrlLift 𝔇 s₀ r) {β ρ : ℂ → ℝ} {χ : (Fin 𝔇.N → ℂ) → ℝ}
    (hβ : ContDiff ℝ ∞ β) (hρ : ContDiff ℝ ∞ ρ) (hχ : ContDiff ℝ ∞ χ)
    (hχs : tsupport χ ⊆ L.G₀) : ContDiff ℝ ∞ (field L β ρ χ) := by
  have hU : ContDiff ℝ ∞ fun y : Fin 𝔇.N → ℂ => MvPolynomial.eval y 𝔇.U :=
    (contDiff_mvEval 𝔇.U).restrict_scalars ℝ
  refine ((hβ.comp contDiff_fst).mul (hρ.comp (hU.comp contDiff_snd))).smul ?_
  refine contDiff_smul_of_tsupport (U := Prod.snd ⁻¹' L.G₀) (L.isOpen.preimage continuous_snd)
    (hχ.comp contDiff_snd) (tsupport_comp_snd.trans (preimage_mono hχs)) ?_
  exact ((contDiff_fst.sub contDiff_const).contDiffOn).smul
    (L.smooth.comp contDiff_snd.contDiffOn fun q hq => hq)

theorem field_supp (L : CtrlLift 𝔇 s₀ r) {β ρ : ℂ → ℝ} {χ : (Fin 𝔇.N → ℂ) → ℝ}
    (hβc : HasCompactSupport β) (hχc : HasCompactSupport χ) :
    HasCompactSupport (field L β ρ χ) := by
  refine HasCompactSupport.intro (hβc.isCompact.prod hχc.isCompact) fun q hq => ?_
  rw [mem_prod, not_and_or] at hq
  rcases hq with h | h
  · simp [field, image_eq_zero_of_notMem_tsupport h]
  · simp [field, image_eq_zero_of_notMem_tsupport h]

/-! ## Standing data for one compact set -/

/-- The cut-offs used for one compact set: `β` in the parameter, `ρ` in `U`, `χ` in space, and the
a-priori bound `R` for trajectories from points with `‖(y, 1/h(y))‖ ≤ M`. -/
structure Setup (L : CtrlLift 𝔇 s₀ r) where
  β : ℂ → ℝ
  ρ : ℂ → ℝ
  χ : (Fin 𝔇.N → ℂ) → ℝ
  hβ : ContDiff ℝ ∞ β
  hρ : ContDiff ℝ ∞ ρ
  hχ : ContDiff ℝ ∞ χ
  hβc : HasCompactSupport β
  hρc : HasCompactSupport ρ
  hχc : HasCompactSupport χ
  β01 : ∀ x, 0 ≤ β x ∧ β x ≤ 1
  ρ01 : ∀ x, 0 ≤ ρ x ∧ ρ x ≤ 1
  χ01 : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1
  χs : tsupport χ ⊆ L.G₀
  ρs : ∀ w, ρ w ≠ 0 → dist w s₀ ≤ 3 * r
  ρ1 : ∀ w, dist w s₀ < 2 * r → ρ w = 1
  β1 : ∀ a ∈ ball s₀ r, β a = 1
  M : ℝ
  M0 : 0 ≤ M
  χ1 : ∀ z ∈ 𝔇.Y, ‖z‖ ≤ gronwallBound M (2 * r * max L.C 0) (r * max L.C 0) 1 →
    ‖(MvPolynomial.eval z 𝔇.h)⁻¹‖ ≤ gronwallBound M (2 * r * max L.C 0) (r * max L.C 0) 1 →
    dist (MvPolynomial.eval z 𝔇.U) s₀ ≤ 3 * r → χ z = 1

namespace Setup

variable {L : CtrlLift 𝔇 s₀ r} (S : Setup L)

/-- The coefficient. -/
abbrev c (a : ℂ) (y : Fin 𝔇.N → ℂ) : ℂ := coef (s₀ := s₀) S.β S.ρ S.χ a y

theorem c_ne {a : ℂ} {y : Fin 𝔇.N → ℂ} (h : S.c a y ≠ 0) :
    y ∈ L.G₀ ∧ dist (MvPolynomial.eval y 𝔇.U) s₀ ≤ 3 * r := by
  simp only [c, coef] at h
  have h1 : S.β a * S.ρ (MvPolynomial.eval y 𝔇.U) * S.χ y ≠ 0 := fun h0 => h (by simp [h0])
  exact ⟨S.χs (ne_zero_mem_tsupport (right_ne_zero_of_mul h1)),
    S.ρs _ (right_ne_zero_of_mul (left_ne_zero_of_mul h1))⟩

theorem norm_c_le (a : ℂ) (y : Fin 𝔇.N → ℂ) : ‖S.c a y‖ ≤ ‖a - s₀‖ := by
  simp only [c, coef, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have h0 : 0 ≤ S.β a * S.ρ (MvPolynomial.eval y 𝔇.U) * S.χ y :=
    mul_nonneg (mul_nonneg (S.β01 _).1 (S.ρ01 _).1) (S.χ01 _).1
  have h1 : S.β a * S.ρ (MvPolynomial.eval y 𝔇.U) * S.χ y ≤ 1 :=
    mul_le_one₀ (mul_le_one₀ (S.β01 a).2 (S.ρ01 _).1 (S.ρ01 _).2) (S.χ01 y).1 (S.χ01 y).2
  rw [abs_of_nonneg (S.β01 a).1, abs_of_nonneg (S.ρ01 _).1, abs_of_nonneg (S.χ01 _).1]
  exact mul_le_of_le_one_left (norm_nonneg _) h1

/-- The field as a function of `y`, for a fixed parameter. -/
abbrev X (a : ℂ) : (Fin 𝔇.N → ℂ) → Fin 𝔇.N → ℂ := fun y => field L S.β S.ρ S.χ (a, y)

variable {a : ℂ} {y : Fin 𝔇.N → ℂ} {α : ℝ → Fin 𝔇.N → ℂ}

theorem deriv_poly (hα : IsTraj (S.X a) y α) (P : MvPolynomial (Fin 𝔇.N) ℂ) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt (fun s => MvPolynomial.eval (α s) P)
      (S.c a (α t) * polyD P (α t) (L.ξ (α t))) (Icc 0 1) t := by
  have := ((hasFDerivAt_eval P (α t)).restrictScalars ℝ).comp_hasDerivWithinAt t (hα.2 t ht)
  simp only [X, field_eq, ContinuousLinearMap.coe_restrictScalars', map_smul, smul_eq_mul]
    at this
  exact this

/-- `Y`'s equations are constant along trajectories. -/
theorem eqs_zero (hα : IsTraj (S.X a) y α) (hy : y ∈ 𝔇.Y) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (i : Fin 𝔇.k) : MvPolynomial.eval (α t) (𝔇.eqs i) = 0 := by
  have hd : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (fun s => MvPolynomial.eval (α s) (𝔇.eqs i))
      0 (Icc 0 1) s := fun s hs => by
    have := S.deriv_poly hα (𝔇.eqs i) hs
    by_cases hc : S.c a (α s) = 0
    · rwa [hc, zero_mul] at this
    · rwa [L.tangent _ (S.c_ne hc).1, mul_zero] at this
  have := constant_of_has_deriv_right_zero (f := fun s => MvPolynomial.eval (α s) (𝔇.eqs i))
    (a := 0) (b := 1) (fun s hs => (hd s hs).continuousWithinAt)
    (fun s hs => (hd s (Ico_subset_Icc_self hs)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem hs)) t ht
  rw [this, hα.1]; exact hy.1 i

/-- The coefficient of the linear equation satisfied by `h` along trajectories. -/
def hcoef (a : ℂ) (y : Fin 𝔇.N → ℂ) : ℂ :=
  S.c a y * polyD 𝔇.h y (L.ξ y) / MvPolynomial.eval y 𝔇.h

theorem continuous_hcoef (a : ℂ) : Continuous (S.hcoef a) := by
  have heq : S.hcoef a = fun y => (((S.β a * S.ρ (MvPolynomial.eval y 𝔇.U) : ℝ) : ℂ) * (a - s₀)) *
      (S.χ y • (polyD 𝔇.h y (L.ξ y) / MvPolynomial.eval y 𝔇.h)) := by
    funext y; simp only [hcoef, c, coef, Complex.real_smul]; push_cast; ring
  rw [heq]
  have hU : Continuous fun y : Fin 𝔇.N → ℂ => MvPolynomial.eval y 𝔇.U :=
    MvPolynomial.continuous_eval _
  refine (((Complex.continuous_ofReal.comp (continuous_const.mul
    (S.hρ.continuous.comp hU))).mul continuous_const)).mul ?_
  exact continuous_smul_of_tsupport L.isOpen S.hχ.continuous S.χs
    ((continuous_polyD_apply _ L.smooth.continuousOn).div
      (MvPolynomial.continuous_eval _).continuousOn L.h_ne)

/-- `h` does not vanish along trajectories from `Y`. -/
theorem h_ne (hα : IsTraj (S.X a) y α) (hy : y ∈ 𝔇.Y) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    MvPolynomial.eval (α t) 𝔇.h ≠ 0 := by
  intro h0
  have hd : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (fun s => MvPolynomial.eval (α s) 𝔇.h)
      (S.hcoef a (α s) * MvPolynomial.eval (α s) 𝔇.h) (Icc 0 1) s := fun s hs => by
    have := S.deriv_poly hα 𝔇.h hs
    convert this using 1
    by_cases hc : S.c a (α s) = 0
    · simp [hcoef, hc]
    · have hne := L.h_ne _ (S.c_ne hc).1
      simp only [hcoef]; field_simp
  have := linODE_zero_bwd ((S.continuous_hcoef a).comp_continuousOn hα.continuousOn) hd ht h0
  simp only [hα.1] at this
  exact hy.2 this

theorem mem_Y (hα : IsTraj (S.X a) y α) (hy : y ∈ 𝔇.Y) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    α t ∈ 𝔇.Y :=
  ⟨fun i => S.eqs_zero hα hy ht i, S.h_ne hα hy ht⟩

/-- **The a-priori bound** (Grönwall in the coordinates `(y, 1/h(y))`). -/
theorem bound (hα : IsTraj (S.X a) y α) (hy : y ∈ 𝔇.Y) (ha : a ∈ ball s₀ r) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖(α t, (MvPolynomial.eval (α t) 𝔇.h)⁻¹)‖ ≤
      gronwallBound ‖(y, (MvPolynomial.eval y 𝔇.h)⁻¹)‖ (2 * r * max L.C 0) (r * max L.C 0) t := by
  have hr : 0 < r := pos_of_mem_ball ha
  set C₀ := max L.C 0 with hC₀
  have hC₀0 : 0 ≤ C₀ := le_max_right _ _
  have har : ‖a - s₀‖ < r := by rw [← dist_eq_norm]; exact ha
  set H : ℝ → ℂ := fun s => MvPolynomial.eval (α s) 𝔇.h
  set Z : ℝ → (Fin 𝔇.N → ℂ) × ℂ := fun s => (α s, (H s)⁻¹)
  have hZd : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt Z
      (S.c a (α s) • L.ξ (α s),
        -(S.c a (α s) * polyD 𝔇.h (α s) (L.ξ (α s))) / H s ^ 2) (Icc 0 1) s := fun s hs => by
    have h1 := hα.2 s hs
    simp only [X, field_eq] at h1
    exact h1.prodMk ((S.deriv_poly hα 𝔇.h hs).fun_inv (S.h_ne hα hy hs))
  have hbd : ∀ s ∈ Ico (0 : ℝ) 1,
      ‖((S.c a (α s) • L.ξ (α s),
        -(S.c a (α s) * polyD 𝔇.h (α s) (L.ξ (α s))) / H s ^ 2) : (Fin 𝔇.N → ℂ) × ℂ)‖ ≤
      (2 * r * C₀) * ‖Z s‖ + r * C₀ := fun s hs => by
    have hsI := Ico_subset_Icc_self hs
    have hZ1 : ‖α s‖ ≤ ‖Z s‖ := norm_fst_le (Z s)
    have hZ2 : ‖(H s)⁻¹‖ ≤ ‖Z s‖ := norm_snd_le (Z s)
    have hZ0 : 0 ≤ ‖Z s‖ := norm_nonneg _
    by_cases hc : S.c a (α s) = 0
    · simp only [hc, zero_smul, zero_mul, neg_zero, zero_div]
      rw [show ((0 : Fin 𝔇.N → ℂ), (0 : ℂ)) = 0 from rfl, norm_zero]; positivity
    obtain ⟨hG, hd⟩ := S.c_ne hc
    have hgr := L.growth _ (S.mem_Y hα hy hsI) hd
    have hcn := S.norm_c_le a (α s)
    have hHne := S.h_ne hα hy hsI
    have hX : 1 + ‖α s‖ + ‖(H s)⁻¹‖ ≤ 1 + 2 * ‖Z s‖ := by linarith
    calc _ ≤ ‖S.c a (α s) • L.ξ (α s)‖ +
          ‖-(S.c a (α s) * polyD 𝔇.h (α s) (L.ξ (α s))) / H s ^ 2‖ :=
          norm_prod_le_iff.2 ⟨le_add_of_nonneg_right (norm_nonneg _),
            le_add_of_nonneg_left (norm_nonneg _)⟩
      _ = ‖S.c a (α s)‖ * (‖L.ξ (α s)‖ +
          ‖(MvPolynomial.eval (α s) 𝔇.h)⁻¹‖ ^ 2 * ‖polyD 𝔇.h (α s) (L.ξ (α s))‖) := by
          rw [norm_smul, norm_div, norm_neg, norm_mul, norm_pow, norm_inv]; ring
      _ ≤ ‖S.c a (α s)‖ * (L.C * (1 + ‖α s‖ + ‖(H s)⁻¹‖)) :=
          mul_le_mul_of_nonneg_left hgr (norm_nonneg _)
      _ ≤ ‖S.c a (α s)‖ * (C₀ * (1 + 2 * ‖Z s‖)) := by
          refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
          calc L.C * (1 + ‖α s‖ + ‖(H s)⁻¹‖) ≤ C₀ * (1 + ‖α s‖ + ‖(H s)⁻¹‖) :=
                mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
            _ ≤ C₀ * (1 + 2 * ‖Z s‖) := mul_le_mul_of_nonneg_left hX hC₀0
      _ ≤ r * (C₀ * (1 + 2 * ‖Z s‖)) :=
          mul_le_mul_of_nonneg_right (hcn.trans har.le) (by positivity)
      _ = 2 * r * C₀ * ‖Z s‖ + r * C₀ := by ring
  have hgr := norm_le_gronwallBound_of_norm_deriv_right_le (f := Z)
    (δ := ‖(y, (MvPolynomial.eval y 𝔇.h)⁻¹)‖) (fun s hs => (hZd s hs).continuousWithinAt)
    (fun s hs => (hZd s (Ico_subset_Icc_self hs)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem hs))
    (le_of_eq (by simp only [Z, H, hα.1])) hbd t ht
  simp only [Z, H] at hgr
  rwa [sub_zero] at hgr

/-- Along trajectories from points with `‖(y, 1/h(y))‖ ≤ M`, `χ = 1` wherever `ρ(U) ≠ 0`. -/
theorem chi_one (hα : IsTraj (S.X a) y α) (hy : y ∈ 𝔇.Y) (ha : a ∈ ball s₀ r)
    (hyM : ‖(y, (MvPolynomial.eval y 𝔇.h)⁻¹)‖ ≤ S.M) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hρ : S.ρ (MvPolynomial.eval (α t) 𝔇.U) ≠ 0) : S.χ (α t) = 1 := by
  have hr : 0 < r := pos_of_mem_ball ha
  have hC0 : 0 ≤ max L.C 0 := le_max_right _ _
  have hb := (S.bound hα hy ha ht).trans ((gronwallBound_le_of_le hyM ht.1).trans
    (gronwallBound_mono S.M0 (by positivity) (by positivity) ht.2))
  exact S.χ1 _ (S.mem_Y hα hy ht) ((norm_fst_le _).trans hb) ((norm_snd_le _).trans hb)
    (S.ρs _ hρ)

theorem c_eq (hα : IsTraj (S.X a) y α) (hy : y ∈ 𝔇.Y) (ha : a ∈ ball s₀ r)
    (hyM : ‖(y, (MvPolynomial.eval y 𝔇.h)⁻¹)‖ ≤ S.M) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    S.c a (α t) = (S.ρ (MvPolynomial.eval (α t) 𝔇.U) : ℂ) * (a - s₀) := by
  simp only [c, coef, S.β1 a ha, one_mul]
  by_cases hρ : S.ρ (MvPolynomial.eval (α t) 𝔇.U) = 0
  · simp [hρ]
  · rw [S.chi_one hα hy ha hyM ht hρ, mul_one]

/-- **`U` along a trajectory solves `w' = ρ(w) (a - s₀)`.** -/
theorem U_deriv (hα : IsTraj (S.X a) y α) (hy : y ∈ 𝔇.Y) (ha : a ∈ ball s₀ r)
    (hyM : ‖(y, (MvPolynomial.eval y 𝔇.h)⁻¹)‖ ≤ S.M) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt (fun s => MvPolynomial.eval (α s) 𝔇.U)
      ((S.ρ (MvPolynomial.eval (α t) 𝔇.U) : ℂ) * (a - s₀)) (Icc 0 1) t := by
  have := S.deriv_poly hα 𝔇.U ht
  have hcc : S.c a (α t) * polyD 𝔇.U (α t) (L.ξ (α t)) = S.c a (α t) := by
    by_cases hc : S.c a (α t) = 0
    · rw [hc, zero_mul]
    · rw [L.lift _ (S.c_ne hc).1, mul_one]
  rwa [hcc, S.c_eq hα hy ha hyM ht] at this

/-- **The fibre condition.** -/
theorem fibre (hα : IsTraj (S.X a) y α) (hy : y ∈ 𝔇.Y) (ha : a ∈ ball s₀ r)
    (hyM : ‖(y, (MvPolynomial.eval y 𝔇.h)⁻¹)‖ ≤ S.M) {u : ℂ} (hu : u ∈ ball s₀ r) :
    MvPolynomial.eval (α 1) 𝔇.U = u + (a - s₀) ↔ MvPolynomial.eval y 𝔇.U = u := by
  set v : ℂ → ℂ := fun w => (S.ρ w : ℂ) * (a - s₀) with hv
  have hvd : ContDiff ℝ ∞ v := (Complex.ofRealCLM.contDiff.comp S.hρ).mul contDiff_const
  have hvc : HasCompactSupport v := HasCompactSupport.intro S.hρc.isCompact fun w hw => by
    simp [hv, image_eq_zero_of_notMem_tsupport hw]
  obtain ⟨K, hK⟩ := cs_lip hvd hvc
  have hW : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (fun s => MvPolynomial.eval (α s) 𝔇.U)
      (v (MvPolynomial.eval (α t) 𝔇.U)) (Icc 0 1) t := fun t ht => S.U_deriv hα hy ha hyM ht
  have har : ‖a - s₀‖ < r := by rw [← dist_eq_norm]; exact ha
  have hur : ‖u - s₀‖ < r := by rw [← dist_eq_norm]; exact hu
  set w : ℝ → ℂ := fun t => u + (t : ℂ) * (a - s₀) with hw
  have hwd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt w (v (w t)) (Icc 0 1) t := fun t ht => by
    have hd : dist (w t) s₀ < 2 * r := by
      rw [dist_eq_norm, show w t - s₀ = (u - s₀) + (t : ℂ) * (a - s₀) by simp [hw]; ring]
      calc ‖(u - s₀) + (t : ℂ) * (a - s₀)‖ ≤ ‖u - s₀‖ + ‖(t : ℂ) * (a - s₀)‖ := norm_add_le _ _
        _ = ‖u - s₀‖ + |t| * ‖a - s₀‖ := by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        _ < r + 1 * r := by
            rw [abs_of_nonneg ht.1]
            have := mul_le_mul ht.2 har.le (norm_nonneg _) zero_le_one
            linarith
        _ = 2 * r := by ring
    have := (((hasDerivAt_id t).ofReal_comp).mul_const (a - s₀)).const_add u
    simp only [hv, S.ρ1 _ hd]
    convert this.hasDerivWithinAt using 1 <;> simp [hw]
  constructor
  · intro h1
    have := ode_unique_bwd hK hW hwd (by rw [h1]; simp [hw]) ⟨le_rfl, zero_le_one⟩
    simpa [hw, hα.1] using this
  · intro h0
    have := ode_unique_fwd hK hW hwd (by simp [hw, hα.1, h0]) ⟨zero_le_one, le_rfl⟩
    simpa [hw] using this

/-- **The faces are preserved.** -/
theorem face (hα : IsTraj (S.X a) y α) (hy : y ∈ 𝔇.Y) (hD : y ∈ 𝔇.D) : α 1 ∈ 𝔇.D := by
  have h1I : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  obtain ⟨j, hj⟩ := hD.2
  set f : ℝ → ℂ := fun s => α s (Fin.castAdd 𝔇.k j) with hf
  have hfd : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt f
      (S.c a (α s) * L.ξ (α s) (Fin.castAdd 𝔇.k j)) (Icc 0 1) s := fun s hs => by
    have := hasDerivWithinAt_pi.1 (hα.2 s hs) (Fin.castAdd 𝔇.k j)
    simpa [X, field_eq] using this
  have hz : ∀ s, 𝔇.z (α s) j = f s := fun s => rfl
  -- the continuous coefficients
  have hcont : ∀ g : (Fin 𝔇.N → ℂ) → ℂ, Continuous g →
      Continuous fun y => S.c a y * g y * L.b j y := fun g hg => by
    have heq : (fun y => S.c a y * g y * L.b j y) = fun y =>
        (((S.β a * S.ρ (MvPolynomial.eval y 𝔇.U) : ℝ) : ℂ) * (a - s₀)) * g y *
          (S.χ y • L.b j y) := by
      funext y; simp only [c, coef, Complex.real_smul]; push_cast; ring
    rw [heq]
    exact (((Complex.continuous_ofReal.comp (continuous_const.mul
      (S.hρ.continuous.comp (MvPolynomial.continuous_eval _)))).mul continuous_const).mul
        hg).mul (continuous_smul_of_tsupport L.isOpen S.hχ.continuous S.χs (L.cont_b j))
  refine ⟨S.mem_Y hα hy h1I, j, ?_⟩
  rcases hj with h0 | h1
  · left
    have hc := hcont (fun y => 𝔇.z y j - 1) ((continuous_apply _).sub continuous_const)
    have := linODE_zero_fwd (f := f) (hc.comp_continuousOn hα.continuousOn) (fun s hs => by
      convert hfd s hs using 1
      by_cases hcs : S.c a (α s) = 0
      · simp [hcs]
      · simp only [Function.comp_apply]; rw [L.face _ (S.c_ne hcs).1, hz]; ring)
      (by simp only [hf, hα.1]; exact h0) 1 h1I
    exact this
  · right
    have hc := hcont (fun y => 𝔇.z y j) (continuous_apply _)
    have := linODE_zero_fwd (f := fun s => f s - 1) (hc.comp_continuousOn hα.continuousOn)
      (fun s hs => by
        have := (hfd s hs).sub_const 1
        convert this using 1
        by_cases hcs : S.c a (α s) = 0
        · simp [hcs]
        · simp only [Function.comp_apply]; rw [L.face _ (S.c_ne hcs).1, hz]; ring)
      (by simp only [hf, hα.1]; rw [← sub_eq_zero] at h1; exact h1) 1 h1I
    exact sub_eq_zero.1 this

end Setup

end CtrlIso

open CtrlIso in
/-- **`LocTrivHyp` from controlled lifts.** -/
theorem locTrivHyp_of_ctrlLift {𝔇 : CubeDatum} (h : CtrlLiftHyp 𝔇) : LocTrivHyp 𝔇 := by
  obtain ⟨E, hE, hlift⟩ := h
  refine ⟨E, hE, fun s₀ hs₀ => ?_⟩
  obtain ⟨r, hr, ⟨L⟩⟩ := hlift s₀ hs₀
  refine ⟨r, hr, fun K hK hKY => ?_⟩
  have hev : ∀ P : MvPolynomial (Fin 𝔇.N) ℂ, Continuous fun y : Fin 𝔇.N → ℂ =>
      MvPolynomial.eval y P := fun P => MvPolynomial.continuous_eval _
  have hKc : ContinuousOn (fun y : Fin 𝔇.N → ℂ => (y, (MvPolynomial.eval y 𝔇.h)⁻¹)) K :=
    continuousOn_id.prodMk ((hev _).continuousOn.inv₀ fun y hy => (hKY hy).2)
  obtain ⟨M₁, hM₁⟩ := hK.exists_bound_of_continuousOn hKc
  set M := max M₁ 0 with hM
  set R := gronwallBound M (2 * r * max L.C 0) (r * max L.C 0) 1 with hR
  set Kc : Set (Fin 𝔇.N → ℂ) := (⋂ i, {z | MvPolynomial.eval z (𝔇.eqs i) = 0}) ∩
    {z | ‖z‖ ≤ R} ∩ {z | 1 ≤ R * ‖MvPolynomial.eval z 𝔇.h‖} ∩
    {z | dist (MvPolynomial.eval z 𝔇.U) s₀ ≤ 3 * r} with hKcdef
  have hKcl : IsClosed Kc :=
    (((isClosed_iInter fun i => isClosed_eq (hev _) continuous_const).inter
      (isClosed_le continuous_norm continuous_const)).inter
      (isClosed_le continuous_const (continuous_const.mul (hev _).norm))).inter
      (isClosed_le ((hev _).dist continuous_const) continuous_const)
  have hKcc : IsCompact Kc := Metric.isCompact_of_isClosed_isBounded hKcl
    (isBounded_closedBall (x := (0 : Fin 𝔇.N → ℂ)) (r := R) |>.subset fun z hz =>
      mem_closedBall_zero_iff.2 hz.1.1.2)
  have hKcY : ∀ z ∈ Kc, z ∈ 𝔇.Y := fun z hz => ⟨fun i => mem_iInter.1 hz.1.1.1 i, fun h0 => by
    have := hz.1.2; simp only [Set.mem_ofPred_eq, h0, norm_zero, mul_zero] at this; linarith⟩
  have hKcG : Kc ⊆ L.G₀ := fun z hz => L.cover z (hKcY z hz) hz.2
  obtain ⟨χ, hχ, hχc, hχs, hχ01, hχ1⟩ := exists_cutoff_compact hKcc L.isOpen hKcG
  let ρb : ContDiffBump s₀ := ⟨2 * r, 3 * r, by positivity, by linarith⟩
  let βb : ContDiffBump s₀ := ⟨r, 2 * r, hr, by linarith⟩
  let S : Setup L :=
    { β := βb, ρ := ρb, χ := χ, hβ := βb.contDiff, hρ := ρb.contDiff, hχ := hχ,
      hβc := βb.hasCompactSupport, hρc := ρb.hasCompactSupport, hχc := hχc,
      β01 := fun x => ⟨βb.nonneg, βb.le_one⟩, ρ01 := fun x => ⟨ρb.nonneg, ρb.le_one⟩,
      χ01 := hχ01, χs := hχs,
      ρs := fun w hw => by
        have : w ∈ Function.support ρb := hw
        rw [ρb.support_eq, mem_ball] at this
        exact this.le
      ρ1 := fun w hw => ρb.one_of_mem_closedBall (mem_closedBall.2 hw.le)
      β1 := fun a ha => βb.one_of_mem_closedBall (mem_closedBall.2 (mem_ball.1 ha).le)
      M := M, M0 := le_max_right _ _
      χ1 := fun z hz hz1 hz2 hz3 => by
        apply hχ1
        have hne : ‖MvPolynomial.eval z 𝔇.h‖ ≠ 0 := norm_ne_zero_iff.2 hz.2
        have h1 : 1 ≤ R * ‖MvPolynomial.eval z 𝔇.h‖ := by
          rw [norm_inv] at hz2
          have := mul_le_mul_of_nonneg_right hz2 (norm_nonneg (MvPolynomial.eval z 𝔇.h))
          rwa [inv_mul_cancel₀ hne] at this
        exact ⟨⟨⟨mem_iInter.2 hz.1, hz1⟩, h1⟩, hz3⟩ }
  have hXd := field_contDiff L S.hβ S.hρ S.hχ S.χs
  have hXc := field_supp (ρ := S.ρ) L S.hβc S.hχc
  obtain ⟨C, hC⟩ := cs_bound hXd hXc
  obtain ⟨Kl, hKl⟩ := cs_lip hXd hXc
  refine ⟨fun a y => flow1 (S.X a) y, contDiff_flow1_param hXd hXc, ?_, ?_⟩
  · funext y
    have hz : ∀ y', field L S.β S.ρ S.χ (s₀, y') = 0 := fun y' => by simp [field]
    have := flow1_eq (fun y' => hC (s₀, y')) (lipschitz_slice hKl s₀) (y := y)
      (α := fun _ => y) ⟨rfl, fun t _ => by
        simpa [hz] using hasDerivWithinAt_const t (Icc (0 : ℝ) 1) y⟩
    simpa using this
  · intro a ha y hy
    have hα := isTraj_traj (fun y' => hC (a, y')) (lipschitz_slice hKl a) y
    have hyM : ‖(y, (MvPolynomial.eval y 𝔇.h)⁻¹)‖ ≤ S.M := (hM₁ y hy).trans (le_max_left _ _)
    exact ⟨S.mem_Y hα (hKY hy) ⟨zero_le_one, le_rfl⟩, fun hD => S.face hα (hKY hy) hD,
      fun u hu => S.fibre hα (hKY hy) ha hyM hu⟩

/-- **`LocSysHyp` from controlled lifts** (via `locSysHyp_of_locTriv`). -/
theorem locSysHyp_of_ctrlLift {𝔇 : CubeDatum} (h : CtrlLiftHyp 𝔇) : LocSysHyp 𝔇 :=
  TrivHyp.locSysHyp_of_locTriv (locTrivHyp_of_ctrlLift h)

end SemialgMoments.ArithVar.VarN
