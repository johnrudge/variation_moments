module

public import SemialgMoments.Families.LiftQ
public import SemialgMoments.New.ArithVarNTrivChains
public import SemialgMoments.New.ArithVarNLineLocSys

/-!
# Suspension: periods of the complement pair as fibre periods

For a cube datum `𝔇` (variety `Y`, form `ω = b dz`, observable `U`) the complement
`Y ∖ F_s` is the fibre over `s` of the cube datum `susp 𝔇` on
`Y' = {(y, w, v) : y ∈ Y, v (w + c₀ - U(y)) = 1}`, with observable `U' = w + c₀` and form
`b v dz ∧ dw`: the fibre `F'_s ≅ Y ∖ F_s` via `w = s - c₀`, `v = 1/(s - U)`, and the residue form
of `b v dz ∧ dw` along `U'` is `b dz/(s - U) = ω_s`. So periods of `ω_s` over chains in `Y ∖ F_s`
relative to `D` are fibre periods of `susp 𝔇`, a cube datum of dimension one more.

* `ratDatum c u c₀`: the suspension of a point: its fibre period at `s` is `c/(s - u)`.
* **`ratDatum_afib`**: `2πi c/(s - u)` is a fibre-period germ of `ratDatum` at every `s₀ ≠ u`.
* **`susp_afib`**: `2πi ∫_σ ω_s` is a fibre-period germ of `susp 𝔇` at every `s₀ ∉ U(σ)`.
-/

@[expose] public section
noncomputable section

open Filter Topology Metric Set MeasureTheory Problem26 MvPolynomial

namespace SemialgMoments.ArithVar.VarN

/-! ## A smooth inverse -/

/-- A smooth step: `0` for `t ≤ 1/2`, `1` for `t ≥ 1`. -/
def sTr (t : ℝ) : ℝ := Real.smoothTransition (2 * t - 1)

theorem den_ge (t : ℝ) : 1 / 2 ≤ sTr t * t + (1 - sTr t) / 2 := by
  unfold sTr
  by_cases ht : t ≤ 1 / 2
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith)]; norm_num
  · have h0 := Real.smoothTransition.nonneg (2 * t - 1)
    nlinarith

/-- A smooth function equal to `1/t` for `t ≥ 1`. -/
def phiInv (t : ℝ) : ℝ := (sTr t * t + (1 - sTr t) / 2)⁻¹

theorem contDiff_sTr : ContDiff ℝ (⊤ : ℕ∞) sTr :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)

theorem contDiff_phiInv : ContDiff ℝ (⊤ : ℕ∞) phiInv :=
  ((contDiff_sTr.mul contDiff_id).add ((contDiff_const.sub contDiff_sTr).div_const _)).inv
    fun t => (lt_of_lt_of_le (by norm_num) (den_ge t)).ne'

/-- A smooth function `ℂ → ℂ` equal to `c⁻¹` for `‖c‖ ≥ 1`. -/
def chi (c : ℂ) : ℂ := starRingEnd ℂ c * (phiInv (Complex.normSq c) : ℂ)

theorem contDiff_normSq : ContDiff ℝ (⊤ : ℕ∞) fun c : ℂ => Complex.normSq c := by
  have : (fun c : ℂ => Complex.normSq c) = fun c => c.re * c.re + c.im * c.im := by
    funext c; exact Complex.normSq_apply c
  rw [this]
  have hre : ContDiff ℝ (⊤ : ℕ∞) fun c : ℂ => c.re := Complex.reCLM.contDiff
  have him : ContDiff ℝ (⊤ : ℕ∞) fun c : ℂ => c.im := Complex.imCLM.contDiff
  exact (hre.mul hre).add (him.mul him)

theorem contDiff_chi : ContDiff ℝ (⊤ : ℕ∞) chi := by
  have h1 : ContDiff ℝ (⊤ : ℕ∞) fun c : ℂ => starRingEnd ℂ c := Complex.conjCLE.contDiff
  have h2 : ContDiff ℝ (⊤ : ℕ∞) fun c : ℂ => (phiInv (Complex.normSq c) : ℂ) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_phiInv.comp contDiff_normSq)
  exact h1.mul h2

theorem chi_eq {c : ℂ} (h : 1 ≤ ‖c‖) : chi c = c⁻¹ := by
  have hn : 1 ≤ Complex.normSq c := by
    rw [Complex.normSq_eq_norm_sq]; nlinarith
  have hs : sTr (Complex.normSq c) = 1 := Real.smoothTransition.one_of_one_le (by linarith)
  rw [chi, phiInv, hs, Complex.inv_def]
  congr 2
  ring

/-- `chiD δ c = c⁻¹` for `‖c‖ ≥ δ`. -/
def chiD (δ : ℝ) (c : ℂ) : ℂ := (δ : ℂ)⁻¹ * chi (c / δ)

theorem contDiff_chiD (δ : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (chiD δ) :=
  contDiff_const.mul (contDiff_chi.comp (contDiff_id.div_const _))

theorem chiD_eq {δ : ℝ} (hδ : 0 < δ) {c : ℂ} (h : δ ≤ ‖c‖) : chiD δ c = c⁻¹ := by
  have hδ' : (δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hδ.ne'
  have hc : c ≠ 0 := by
    intro h0; rw [h0, norm_zero] at h; linarith
  rw [chiD, chi_eq]
  · field_simp
  · rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ, le_div_iff₀ hδ, one_mul]
    exact h

/-! ## Polynomials over `ℚ̄` -/

/-- All coefficients are algebraic. -/
def QP {σ : Type*} (p : MvPolynomial σ ℂ) : Prop := ∀ d, p.coeff d ∈ KZ.Qbar

section QP

variable {σ : Type*} {p p' : MvPolynomial σ ℂ}

theorem QP.add (hp : QP p) (hq : QP p') : QP (p + p') := fun d => by
  simp only [MvPolynomial.coeff_add]; exact add_mem (hp d) (hq d)

theorem QP.sub (hp : QP p) (hq : QP p') : QP (p - p') := fun d => by
  simp only [MvPolynomial.coeff_sub]; exact sub_mem (hp d) (hq d)

theorem QP.mul (hp : QP p) (hq : QP p') : QP (p * p') := fun d => by
  classical
  simp only [MvPolynomial.coeff_mul]; exact sum_mem fun x _ => mul_mem (hp _) (hq _)

theorem qp_C {c : ℂ} (hc : c ∈ KZ.Qbar) : QP (C c : MvPolynomial σ ℂ) := fun d => by
  classical
  simp only [MvPolynomial.coeff_C]; split_ifs
  · exact hc
  · exact zero_mem _

theorem qp_X (i : σ) : QP (X i : MvPolynomial σ ℂ) := fun d => by
  classical
  simp only [MvPolynomial.coeff_X]; split_ifs
  · exact one_mem _
  · exact zero_mem _

theorem qp_one : QP (1 : MvPolynomial σ ℂ) := by
  have := qp_C (σ := σ) (one_mem KZ.Qbar); rwa [map_one] at this

theorem qp_natCast (c : ℕ) : QP (C (c : ℂ) : MvPolynomial σ ℂ) := qp_C (natCast_mem _ c)

theorem QP.ren {τ : Type*} {f : σ → τ} (hf : Function.Injective f) (hp : QP p) :
    QP (MvPolynomial.rename f p) := fun d => by
  classical
  by_cases h : (MvPolynomial.rename f p).coeff d = 0
  · rw [h]; exact zero_mem _
  obtain ⟨u, rfl, -⟩ := MvPolynomial.coeff_rename_ne_zero _ _ _ h
  simp only [MvPolynomial.coeff_rename_mapDomain f hf]
  exact hp u

end QP

theorem pderiv_rename_notMem {σ τ : Type*} {f : σ → τ} {v : τ} (hf : ∀ x, f x ≠ v)
    (p : MvPolynomial σ ℂ) : pderiv v (rename f p) = 0 := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p a h =>
    rw [map_mul, rename_X, Derivation.leibniz, h, pderiv_X, Pi.single_eq_of_ne (hf a)]
    simp

/-! ## The suspension of a point -/

theorem qbar_I : Complex.I ∈ KZ.Qbar :=
  mem_algebraicClosure_iff.mpr (Complex.isIntegral_I ℚ).isAlgebraic

/-- The rational datum: `Y = {(w, v) : v (w + c₀ - u) = 1}`, `U = w + c₀`, `b = c v`. -/
abbrev ratDatum (c u : ℂ) (c₀ : ℕ) (hc₀ : ‖u‖ + 1 ≤ c₀) :
    CubeDatum where
  q := 0
  k := 1
  eqs := fun _ => X 1 * (X 0 + C (c₀ : ℂ) - C u) - 1
  h := 1
  U := X 0 + C (c₀ : ℂ)
  b := C c * X 1
  etale := fun y hy _ => by
    have h1 := hy 0
    simp only [map_sub, map_mul, map_add, eval_X, eval_C, map_one] at h1
    have hw : y 0 + c₀ - u ≠ 0 := by
      intro h; rw [h, mul_zero] at h1; norm_num at h1
    rw [Matrix.det_unique]
    simp only [Matrix.of_apply]
    have : Fin.natAdd (0 + 1) (default : Fin 1) = (1 : Fin 2) := rfl
    rw [this]
    simp [Derivation.leibniz, pderiv_X, Pi.single_apply]
    exact hw
  σ := fun x => ![(x 0 : ℂ), chi ((x 0 : ℂ) + c₀ - u)]
  σ_smooth := by
    refine contDiff_pi.2 fun i => ?_
    fin_cases i
    · exact Complex.ofRealCLM.contDiff.comp (contDiff_apply ℝ ℝ 0)
    · refine contDiff_chi.comp ?_
      exact ((Complex.ofRealCLM.contDiff.comp (contDiff_apply ℝ ℝ 0)).add contDiff_const).sub
        contDiff_const
  σ_mem := fun x hx => by
    refine ⟨fun _ => ?_, by simp⟩
    have hre : 1 ≤ ‖(x 0 : ℂ) + c₀ - u‖ := by
      have h0 : 0 ≤ x 0 := hx.1 0
      have := Complex.re_le_norm ((x 0 : ℂ) + c₀ - u)
      have hu' := Complex.re_le_norm u
      simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.natCast_re] at this
      linarith
    have hne : (x 0 : ℂ) + c₀ - u ≠ 0 := by
      intro h; rw [h, norm_zero] at hre; linarith
    simp only [map_sub, map_mul, map_add, eval_X, eval_C, map_one, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, chi_eq hre]
    rw [inv_mul_cancel₀ hne, sub_self]
  σ_z := fun x _ i => by
    fin_cases i; rfl

theorem ratDatum_alg {c u : ℂ} (hc : c ∈ KZ.Qbar) (hu : u ∈ KZ.Qbar) (c₀ : ℕ) (hc₀ : ‖u‖ + 1 ≤ c₀) :
    (ratDatum c u c₀ hc₀).Alg where
  qbar_eqs := fun _ => ((qp_X 1).mul (((qp_X 0).add (qp_natCast c₀)).sub (qp_C hu))).sub qp_one
  qbar_h := qp_one
  qbar_U := (qp_X 0).add (qp_natCast c₀)
  qbar_b := (qp_C hc).mul (qp_X 1)


/-- A fibre family of `ratDatum` near `s₀ ≠ u`: the point `(s - c₀, 1/(s - u))`. -/
def ratFam {c u : ℂ} {c₀ : ℕ} {hc₀ : ‖u‖ + 1 ≤ c₀}
    (s₀ : ℂ) (hs₀ : s₀ ≠ u) : (ratDatum c u c₀ hc₀).FibFam s₀ where
  m := 1
  coef := fun _ => 1
  Ψ := fun _ s _ => ![s - c₀, chiD (‖s₀ - u‖ / 2) (s - u)]
  smooth := fun _ => by
    refine contDiff_pi.2 fun i => ?_
    fin_cases i
    · exact contDiff_fst.sub contDiff_const
    · exact (contDiff_chiD _).comp (contDiff_fst.sub contDiff_const)
  mem := by
    have hδ : 0 < ‖s₀ - u‖ / 2 := by
      have : 0 < ‖s₀ - u‖ := norm_pos_iff.2 (sub_ne_zero.2 hs₀)
      linarith
    filter_upwards [ball_mem_nhds s₀ hδ] with s hs j x _
    have hn : ‖s₀ - u‖ / 2 ≤ ‖s - u‖ := by
      have h1 : ‖s₀ - u‖ ≤ ‖s₀ - s‖ + ‖s - u‖ := by
        have := norm_add_le (s₀ - s) (s - u); rwa [sub_add_sub_cancel] at this
      have h2 : ‖s₀ - s‖ < ‖s₀ - u‖ / 2 := by rw [norm_sub_rev]; exact mem_ball_iff_norm.1 hs
      linarith
    have hne : s - u ≠ 0 := by
      intro h; rw [h, norm_zero] at hn; linarith
    refine ⟨⟨fun _ => ?_, ?_⟩, ?_⟩
    · show eval (![s - (c₀ : ℂ), chiD (‖s₀ - u‖ / 2) (s - u)] : Fin 2 → ℂ)
        (X 1 * (X 0 + C (c₀ : ℂ) - C u) - 1) = 0
      simp only [map_sub, map_mul, map_add, eval_X, eval_C, map_one, Matrix.cons_val_zero,
        Matrix.cons_val_one, chiD_eq hδ hn]
      rw [show s - (c₀ : ℂ) + c₀ - u = s - u by ring, inv_mul_cancel₀ hne, sub_self]
    · show eval (![s - (c₀ : ℂ), chiD (‖s₀ - u‖ / 2) (s - u)] : Fin 2 → ℂ)
        (1 : MvPolynomial (Fin 2) ℂ) ≠ 0
      simp
    · show eval (![s - (c₀ : ℂ), chiD (‖s₀ - u‖ / 2) (s - u)] : Fin 2 → ℂ)
        (X 0 + C (c₀ : ℂ)) = s
      simp
  cycle := Eventually.of_forall fun _ => trivial

theorem ratDatum_afib {c u : ℂ} {c₀ : ℕ}
    {hc₀ : ‖u‖ + 1 ≤ c₀} {s₀ : ℂ} (hs₀ : s₀ ≠ u) :
    (ratDatum c u c₀ hc₀).Afib s₀ fun s => 2 * Real.pi * Complex.I * (c / (s - u)) := by
  refine ⟨ratFam s₀ hs₀, ?_⟩
  have hδ : 0 < ‖s₀ - u‖ / 2 := by
    have : 0 < ‖s₀ - u‖ := norm_pos_iff.2 (sub_ne_zero.2 hs₀)
    linarith
  filter_upwards [ball_mem_nhds s₀ hδ] with s hs
  have hn : ‖s₀ - u‖ / 2 ≤ ‖s - u‖ := by
    have h1 : ‖s₀ - u‖ ≤ ‖s₀ - s‖ + ‖s - u‖ := by
      have := norm_add_le (s₀ - s) (s - u); rwa [sub_add_sub_cancel] at this
    have h2 : ‖s₀ - s‖ < ‖s₀ - u‖ / 2 := by rw [norm_sub_rev]; exact mem_ball_iff_norm.1 hs
    linarith
  congr 1
  set δ := ‖s₀ - u‖ / 2 with hδdef
  show c / (s - u) = ∑ _j : Fin 1, ((1 : ℤ) : ℂ) * ∫ x in Icc (0 : Fin 0 → ℝ) 1,
    (ratDatum c u c₀ hc₀).fibDens (fun s _ => ![s - (c₀ : ℂ), chiD δ (s - u)]) s x
  rw [Fin.sum_univ_one, Int.cast_one, one_mul, LiftProof.integral_fin_zero]
  have hf : (fun s' : ℂ => (![s' - (c₀ : ℂ), chiD δ (s' - u)] : Fin 2 → ℂ)
      (Fin.castAdd 1 (0 : Fin 1))) = fun s' : ℂ => s' - (c₀ : ℂ) := by
    funext s'; rfl
  show c / (s - u) = eval (![s - (c₀ : ℂ), chiD δ (s - u)] : Fin 2 → ℂ) (C c * X 1) *
    (Matrix.of fun i : Fin 1 => Fin.cases
      (fderiv ℝ (fun s' : ℂ => (![s' - (c₀ : ℂ), chiD δ (s' - u)] : Fin 2 → ℂ) (Fin.castAdd 1 i))
        s 1)
      (fun j : Fin 0 => fderiv ℝ (fun x' : Fin 0 → ℝ =>
        (![s - (c₀ : ℂ), chiD δ (s - u)] : Fin 2 → ℂ) (Fin.castAdd 1 i)) 0 (Pi.single j 1))).det
  rw [Matrix.det_unique]
  simp only [Matrix.of_apply, Fin.default_eq_zero, Fin.cases_zero, hf, map_mul, eval_C,
    eval_X, Matrix.cons_val_one, chiD_eq hδ hn]
  rw [fderiv_sub_const, fderiv_fun_id, ContinuousLinearMap.id_apply, mul_one, div_eq_mul_inv]
  rfl

/-! ## The suspension of a cube datum -/

theorem contDiff_evalR {n : ℕ} (P : MvPolynomial (Fin n) ℂ) :
    ContDiff ℝ (⊤ : ℕ∞) fun y : Fin n → ℂ => MvPolynomial.eval y P := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using contDiff_const
  | add p q hp hq => simpa using hp.add hq
  | mul_X p l hp => simpa using hp.mul (contDiff_apply ℝ ℂ l)

theorem one_le_norm_shift {z : ℂ} {t : ℝ} (ht : 0 ≤ t) {c₀ : ℕ} (h : ‖z‖ + 1 ≤ c₀) :
    1 ≤ ‖(t : ℂ) + c₀ - z‖ := by
  have h1 := Complex.re_le_norm ((t : ℂ) + c₀ - z)
  have h2 := Complex.re_le_norm z
  simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.natCast_re] at h1
  linarith

namespace CubeDatum

variable (𝔇 : CubeDatum)

/-- The ambient dimension of the suspension. -/
abbrev N' : ℕ := 𝔇.q + 1 + 1 + (𝔇.k + 1)

/-- The old coordinates inside the new ones. -/
def sι : Fin 𝔇.N → Fin 𝔇.N' :=
  Fin.addCases (fun i => Fin.castAdd (𝔇.k + 1) (Fin.castSucc i))
    (fun j => Fin.natAdd (𝔇.q + 1 + 1) (Fin.castSucc j))

/-- The coordinate `w`. -/
def iw : Fin 𝔇.N' := Fin.castAdd (𝔇.k + 1) (Fin.last (𝔇.q + 1))

/-- The coordinate `v`. -/
def iv : Fin 𝔇.N' := Fin.natAdd (𝔇.q + 1 + 1) (Fin.last 𝔇.k)

@[simp] theorem sι_left (i : Fin (𝔇.q + 1)) :
    𝔇.sι (Fin.castAdd 𝔇.k i) = Fin.castAdd (𝔇.k + 1) (Fin.castSucc i) := by
  simp [sι]

@[simp] theorem sι_right (j : Fin 𝔇.k) :
    𝔇.sι (Fin.natAdd (𝔇.q + 1) j) = Fin.natAdd (𝔇.q + 1 + 1) (Fin.castSucc j) := by
  simp [sι]

theorem sι_val (a : Fin 𝔇.N) :
    ((𝔇.sι a : Fin 𝔇.N') : ℕ) = if (a : ℕ) < 𝔇.q + 1 then (a : ℕ) else a + 1 := by
  induction a using Fin.addCases with
  | left i => simp [i.isLt]
  | right j =>
    simp only [sι_right, Fin.val_natAdd, Fin.val_castSucc]
    split_ifs <;> omega

theorem sι_injective : Function.Injective 𝔇.sι := by
  intro a b h
  have := congrArg Fin.val h
  rw [sι_val, sι_val] at this
  ext; split_ifs at this <;> omega

theorem sι_ne_iv (a : Fin 𝔇.N) : 𝔇.sι a ≠ 𝔇.iv := by
  intro h
  have := congrArg Fin.val h
  rw [sι_val, show ((𝔇.iv : Fin 𝔇.N') : ℕ) = 𝔇.q + 1 + 1 + 𝔇.k from rfl] at this
  have ha : (a : ℕ) < 𝔇.q + 1 + 𝔇.k := a.isLt
  by_cases hlt : (a : ℕ) < 𝔇.q + 1
  · rw [ite_eq_left hlt] at this; omega
  · rw [ite_eq_right hlt] at this; omega

theorem sι_ne_iw (a : Fin 𝔇.N) : 𝔇.sι a ≠ 𝔇.iw := by
  intro h
  have := congrArg Fin.val h
  rw [sι_val, show ((𝔇.iw : Fin 𝔇.N') : ℕ) = 𝔇.q + 1 from rfl] at this
  split_ifs at this <;> omega

theorem iw_ne_iv : 𝔇.iw ≠ 𝔇.iv := by
  intro h
  have := congrArg Fin.val h
  rw [show ((𝔇.iv : Fin 𝔇.N') : ℕ) = 𝔇.q + 1 + 1 + 𝔇.k from rfl,
    show ((𝔇.iw : Fin 𝔇.N') : ℕ) = 𝔇.q + 1 from rfl] at this
  omega

/-- The point `(y, w, v)`. -/
def slift (y : Fin 𝔇.N → ℂ) (w v : ℂ) : Fin 𝔇.N' → ℂ :=
  Fin.addCases (fun i => Fin.lastCases w (fun i₀ => y (Fin.castAdd 𝔇.k i₀)) i)
    (fun j => Fin.lastCases v (fun j₀ => y (Fin.natAdd (𝔇.q + 1) j₀)) j)

variable {𝔇}

@[simp] theorem slift_sι (y : Fin 𝔇.N → ℂ) (w v : ℂ) (a : Fin 𝔇.N) :
    𝔇.slift y w v (𝔇.sι a) = y a := by
  induction a using Fin.addCases <;> simp [slift]

theorem slift_comp (y : Fin 𝔇.N → ℂ) (w v : ℂ) : 𝔇.slift y w v ∘ 𝔇.sι = y :=
  funext (slift_sι y w v)

@[simp] theorem slift_iw (y : Fin 𝔇.N → ℂ) (w v : ℂ) : 𝔇.slift y w v 𝔇.iw = w := by
  unfold slift iw; rw [Fin.addCases_left, Fin.lastCases_last]

@[simp] theorem slift_iv (y : Fin 𝔇.N → ℂ) (w v : ℂ) : 𝔇.slift y w v 𝔇.iv = v := by
  unfold slift iv; rw [Fin.addCases_right, Fin.lastCases_last]

@[simp] theorem slift_z (y : Fin 𝔇.N → ℂ) (w v : ℂ) (i : Fin (𝔇.q + 1)) :
    𝔇.slift y w v (Fin.castAdd (𝔇.k + 1) (Fin.castSucc i)) = y (Fin.castAdd 𝔇.k i) := by
  simp [slift]

@[simp] theorem slift_w (y : Fin 𝔇.N → ℂ) (w v : ℂ) :
    𝔇.slift y w v (Fin.castAdd (𝔇.k + 1) (Fin.last (𝔇.q + 1))) = w := by
  simp [slift]

theorem eval_slift_rename (y : Fin 𝔇.N → ℂ) (w v : ℂ) (p : MvPolynomial (Fin 𝔇.N) ℂ) :
    eval (𝔇.slift y w v) (rename 𝔇.sι p) = eval y p := by
  rw [eval_rename, slift_comp]

theorem contDiff_slift {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Y : E → Fin 𝔇.N → ℂ} {W V : E → ℂ} (hY : ContDiff ℝ (⊤ : ℕ∞) Y)
    (hW : ContDiff ℝ (⊤ : ℕ∞) W) (hV : ContDiff ℝ (⊤ : ℕ∞) V) :
    ContDiff ℝ (⊤ : ℕ∞) fun e => 𝔇.slift (Y e) (W e) (V e) := by
  refine contDiff_pi.2 fun a => ?_
  induction a using Fin.addCases with
  | left i =>
    induction i using Fin.lastCases with
    | last => simpa only [slift, Fin.addCases_left, Fin.lastCases_last] using hW
    | cast i₀ => simpa only [slift, Fin.addCases_left, Fin.lastCases_castSucc] using
        contDiff_pi.1 hY (Fin.castAdd 𝔇.k i₀)
  | right j =>
    induction j using Fin.lastCases with
    | last => simpa only [slift, Fin.addCases_right, Fin.lastCases_last] using hV
    | cast j₀ => simpa only [slift, Fin.addCases_right, Fin.lastCases_castSucc] using
        contDiff_pi.1 hY (Fin.natAdd (𝔇.q + 1) j₀)

variable (𝔇)

/-- The equations of the suspension. -/
def seqs (c₀ : ℕ) : Fin (𝔇.k + 1) → MvPolynomial (Fin 𝔇.N') ℂ :=
  Fin.lastCases (X 𝔇.iv * (X 𝔇.iw + C (c₀ : ℂ) - rename 𝔇.sι 𝔇.U) - 1)
    (fun i => rename 𝔇.sι (𝔇.eqs i))

theorem qp_seqs (h𝔇 : 𝔇.Alg) (c₀ : ℕ) (i : Fin (𝔇.k + 1)) : QP (𝔇.seqs c₀ i) := by
  induction i using Fin.lastCases with
  | last =>
    simp only [seqs, Fin.lastCases_last]
    exact ((qp_X _).mul (((qp_X _).add (qp_natCast c₀)).sub
      (QP.ren 𝔇.sι_injective h𝔇.qbar_U))).sub qp_one
  | cast i =>
    simp only [seqs, Fin.lastCases_castSucc]
    exact QP.ren 𝔇.sι_injective (h𝔇.qbar_eqs i)

theorem seqs_etale (c₀ : ℕ) (y : Fin 𝔇.N' → ℂ) (hy : ∀ i, eval y (𝔇.seqs c₀ i) = 0)
    (hh : eval y (rename 𝔇.sι 𝔇.h) ≠ 0) :
    (Matrix.of fun i j : Fin (𝔇.k + 1) =>
      eval y (pderiv (Fin.natAdd (𝔇.q + 1 + 1) j) (𝔇.seqs c₀ i))).det ≠ 0 := by
  have hy0 : ∀ i, eval (y ∘ 𝔇.sι) (𝔇.eqs i) = 0 := fun i => by
    have := hy (Fin.castSucc i)
    simpa [seqs, eval_rename] using this
  have hh0 : eval (y ∘ 𝔇.sι) 𝔇.h ≠ 0 := by simpa [eval_rename] using hh
  have hl := hy (Fin.last _)
  simp only [seqs, Fin.lastCases_last, map_sub, map_mul, map_add, eval_X, eval_C, map_one,
    eval_rename] at hl
  have hw : y 𝔇.iw + c₀ - eval (y ∘ 𝔇.sι) 𝔇.U ≠ 0 := by
    intro h; rw [h, mul_zero] at hl; norm_num at hl
  have hold := 𝔇.etale (y ∘ 𝔇.sι) hy0 hh0
  have h0 : ∀ i : Fin 𝔇.k, eval y (pderiv (Fin.natAdd (𝔇.q + 1 + 1) (Fin.last 𝔇.k))
      (𝔇.seqs c₀ (Fin.castSucc i))) = 0 := fun i => by
    simp only [seqs, Fin.lastCases_castSucc]
    rw [show Fin.natAdd (𝔇.q + 1 + 1) (Fin.last 𝔇.k) = 𝔇.iv from rfl,
      pderiv_rename_notMem (fun a => 𝔇.sι_ne_iv a), map_zero]
  have hll : eval y (pderiv (Fin.natAdd (𝔇.q + 1 + 1) (Fin.last 𝔇.k))
      (𝔇.seqs c₀ (Fin.last _))) = y 𝔇.iw + c₀ - eval (y ∘ 𝔇.sι) 𝔇.U := by
    simp only [seqs, Fin.lastCases_last]
    rw [show Fin.natAdd (𝔇.q + 1 + 1) (Fin.last 𝔇.k) = 𝔇.iv from rfl]
    simp only [map_sub, Derivation.leibniz, map_add, pderiv_X_self,
      pderiv_X_of_ne 𝔇.iw_ne_iv, pderiv_C, pderiv_rename_notMem (fun a => 𝔇.sι_ne_iv a),
      map_one, smul_eq_mul, add_zero, sub_zero, mul_zero, zero_add, mul_one, eval_X, eval_C,
      eval_rename, Derivation.map_one_eq_zero]
  have hsub : (Matrix.of fun i j : Fin (𝔇.k + 1) =>
      eval y (pderiv (Fin.natAdd (𝔇.q + 1 + 1) j) (𝔇.seqs c₀ i))).submatrix
      (Fin.last 𝔇.k).succAbove (Fin.last 𝔇.k).succAbove = Matrix.of fun i j : Fin 𝔇.k =>
      eval (y ∘ 𝔇.sι) (pderiv (Fin.natAdd (𝔇.q + 1) j) (𝔇.eqs i)) := by
    ext i j
    simp only [Matrix.submatrix_apply, Matrix.of_apply, Fin.succAbove_last, seqs,
      Fin.lastCases_castSucc]
    rw [← 𝔇.sι_right j, pderiv_rename 𝔇.sι_injective, eval_rename]
  rw [Matrix.det_succ_column _ (Fin.last _), Fin.sum_univ_castSucc]
  simp only [Matrix.of_apply, h0, mul_zero, zero_mul, Finset.sum_const_zero, zero_add, hll, hsub]
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)) hw) hold

variable {𝔇}

/-- The standard cube of the suspension. -/
def sσ (c₀ : ℕ) : Cub (𝔇.q + 1 + 1) 𝔇.N' := fun x =>
  𝔇.slift (𝔇.σ fun i => x (Fin.castSucc i)) (x (Fin.last _))
    (chi ((x (Fin.last _) : ℂ) + c₀ - eval (𝔇.σ fun i => x (Fin.castSucc i)) 𝔇.U))

theorem cube_castSucc {q : ℕ} {x : Fin (q + 1) → ℝ} (hx : x ∈ cube (q + 1)) :
    (fun i : Fin q => x (Fin.castSucc i)) ∈ cube q :=
  ⟨fun i => hx.1 _, fun i => hx.2 _⟩

variable (𝔇)

/-- **The suspension** of a cube datum. -/
abbrev susp (c₀ : ℕ) (hc₀ : ∀ x ∈ cube (𝔇.q + 1), ‖eval (𝔇.σ x) 𝔇.U‖ + 1 ≤ c₀) :
    CubeDatum where
  q := 𝔇.q + 1
  k := 𝔇.k + 1
  eqs := 𝔇.seqs c₀
  h := rename 𝔇.sι 𝔇.h
  U := X 𝔇.iw + C (c₀ : ℂ)
  b := rename 𝔇.sι 𝔇.b * X 𝔇.iv
  etale := fun y hy hh => 𝔇.seqs_etale c₀ y hy hh
  σ := sσ c₀
  σ_smooth := by
    have hc : ContDiff ℝ (⊤ : ℕ∞) fun x : Fin (𝔇.q + 1 + 1) → ℝ => fun i => x (Fin.castSucc i) :=
      contDiff_pi.2 fun i => contDiff_apply ℝ ℝ (Fin.castSucc i)
    have hσ := 𝔇.σ_smooth.comp hc
    have hl : ContDiff ℝ (⊤ : ℕ∞) fun x : Fin (𝔇.q + 1 + 1) → ℝ => ((x (Fin.last _) : ℝ) : ℂ) :=
      Complex.ofRealCLM.contDiff.comp (contDiff_apply ℝ ℝ _)
    exact contDiff_slift hσ hl (contDiff_chi.comp ((hl.add contDiff_const).sub
      ((contDiff_evalR 𝔇.U).comp hσ)))
  σ_mem := fun x hx => by
    have hx' := cube_castSucc hx
    have hm := 𝔇.σ_mem _ hx'
    have h1 := one_le_norm_shift (hx.1 (Fin.last _)) (hc₀ _ hx')
    have hne : ((x (Fin.last _) : ℂ) + c₀ - eval (𝔇.σ fun i => x (Fin.castSucc i)) 𝔇.U) ≠ 0 := by
      intro h; rw [h, norm_zero] at h1; linarith
    refine ⟨fun i => ?_, ?_⟩
    · induction i using Fin.lastCases with
      | last =>
        simp only [seqs, Fin.lastCases_last, sσ, map_sub, map_mul, map_add, eval_X, eval_C,
          map_one, eval_slift_rename, slift_iv, slift_iw, chi_eq h1]
        rw [inv_mul_cancel₀ hne, sub_self]
      | cast i =>
        simp only [seqs, Fin.lastCases_castSucc, sσ, eval_slift_rename]
        exact hm.1 i
    · simp only [sσ, eval_slift_rename]; exact hm.2
  σ_z := fun x hx i => by
    induction i using Fin.lastCases with
    | last => simp [sσ]
    | cast i => simpa [sσ] using 𝔇.σ_z _ (cube_castSucc hx) i

theorem susp_alg (h𝔇 : 𝔇.Alg) (c₀ : ℕ) (hc₀ : ∀ x ∈ cube (𝔇.q + 1), ‖eval (𝔇.σ x) 𝔇.U‖ + 1 ≤ c₀) :
    (𝔇.susp c₀ hc₀).Alg where
  qbar_eqs := 𝔇.qp_seqs h𝔇 c₀
  qbar_h := QP.ren 𝔇.sι_injective h𝔇.qbar_h
  qbar_U := (qp_X _).add (qp_natCast c₀)
  qbar_b := (QP.ren 𝔇.sι_injective h𝔇.qbar_b).mul (qp_X _)


/-! ## Fibre periods of the suspension -/

variable {𝔇}

/-- The cube `σ` lifted to the fibre `F'_s ≅ Y ∖ F_s`. -/
def sΨ (c₀ : ℕ) (δ : ℝ) : ℂ → Cub (𝔇.q + 1) 𝔇.N' := fun s x =>
  𝔇.slift (𝔇.σ x) (s - c₀) (chiD δ (s - eval (𝔇.σ x) 𝔇.U))

theorem smooth_sΨ (c₀ : ℕ) (δ : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) fun w : ℂ × (Fin (𝔇.q + 1) → ℝ) => sΨ c₀ δ w.1 w.2 := by
  have hσ : ContDiff ℝ (⊤ : ℕ∞) fun w : ℂ × (Fin (𝔇.q + 1) → ℝ) => 𝔇.σ w.2 :=
    𝔇.σ_smooth.comp contDiff_snd
  exact contDiff_slift hσ (contDiff_fst.sub contDiff_const)
    ((contDiff_chiD δ).comp (contDiff_fst.sub ((contDiff_evalR 𝔇.U).comp hσ)))

theorem dist_bound {s₀ s z : ℂ} {δ : ℝ} (hz : 2 * δ ≤ ‖s₀ - z‖) (hs : s ∈ ball s₀ δ) :
    δ ≤ ‖s - z‖ := by
  have h1 : ‖s₀ - z‖ ≤ ‖s₀ - s‖ + ‖s - z‖ := by
    have := norm_add_le (s₀ - s) (s - z); rwa [sub_add_sub_cancel] at this
  have h2 : ‖s₀ - s‖ < δ := by rw [norm_sub_rev]; exact mem_ball_iff_norm.1 hs
  linarith

theorem sΨ_mem {c₀ : ℕ} {hc₀ : ∀ x ∈ cube (𝔇.q + 1), ‖eval (𝔇.σ x) 𝔇.U‖ + 1 ≤ c₀} {δ : ℝ}
    (hδ : 0 < δ) {s : ℂ} {x : Fin (𝔇.q + 1) → ℝ} (hx : x ∈ cube (𝔇.q + 1))
    (hn : δ ≤ ‖s - eval (𝔇.σ x) 𝔇.U‖) : sΨ c₀ δ s x ∈ (susp 𝔇 c₀ hc₀).F s := by
  have hm := 𝔇.σ_mem x hx
  have hne : s - eval (𝔇.σ x) 𝔇.U ≠ 0 := by
    intro h; rw [h, norm_zero] at hn; linarith
  refine ⟨⟨fun i => ?_, ?_⟩, ?_⟩
  · induction i using Fin.lastCases with
    | last =>
      simp only [seqs, Fin.lastCases_last, sΨ, map_sub, map_mul, map_add, eval_X, eval_C,
        map_one, eval_slift_rename, slift_iv, slift_iw, chiD_eq hδ hn]
      rw [show s - (c₀ : ℂ) + c₀ - eval (𝔇.σ x) 𝔇.U = s - eval (𝔇.σ x) 𝔇.U by ring,
        inv_mul_cancel₀ hne, sub_self]
    | cast i =>
      simp only [seqs, Fin.lastCases_castSucc, sΨ, eval_slift_rename]
      exact hm.1 i
  · simp only [sΨ, eval_slift_rename]; exact hm.2
  · simp [sΨ]

theorem suppIn_sum {q N : ℕ} {ι : Type*} (s : Finset ι) {Z : ι → Chain q N}
    {S : Set (Fin N → ℂ)} (h : ∀ i ∈ s, SuppIn (Z i) S) : SuppIn (∑ i ∈ s, Z i) S := by
  classical
  intro c hc
  obtain ⟨i, hi, hci⟩ := Finset.mem_biUnion.1 (Finsupp.support_finsetSum hc)
  exact h i hi c hci

/-- The fibre family `(-1)^p σ` in `F'_s`. -/
def suspFam {c₀ : ℕ} {hc₀ : ∀ x ∈ cube (𝔇.q + 1), ‖eval (𝔇.σ x) 𝔇.U‖ + 1 ≤ c₀} {s₀ : ℂ}
    {δ : ℝ} (hδ : 0 < δ) (hs₀ : ∀ x ∈ cube (𝔇.q + 1), 2 * δ ≤ ‖s₀ - eval (𝔇.σ x) 𝔇.U‖) :
    (susp 𝔇 c₀ hc₀).FibFam s₀ where
  m := 1
  coef := fun _ => (-1) ^ (𝔇.q + 1)
  Ψ := fun _ => sΨ c₀ δ
  smooth := fun _ => smooth_sΨ c₀ δ
  mem := by
    filter_upwards [ball_mem_nhds s₀ hδ] with s hs j x hx
    exact sΨ_mem hδ hx (dist_bound (hs₀ x hx) hs)
  cycle := by
    filter_upwards [ball_mem_nhds s₀ hδ] with s hs
    change SuppIn (bdry (q := 𝔇.q) (N := 𝔇.N')
      (∑ _j : Fin 1, (((-1) ^ (𝔇.q + 1) : ℤ) • Finsupp.single (sΨ c₀ δ s) (1 : ℤ) :
        Chain (𝔇.q + 1) 𝔇.N'))) _
    rw [Fin.sum_univ_one, map_zsmul, LineLS.bdry_single, one_smul, bdryCube]
    have hsm : ContDiff ℝ (⊤ : ℕ∞) (sΨ (𝔇 := 𝔇) c₀ δ s) :=
      (smooth_sΨ (𝔇 := 𝔇) c₀ δ).comp (contDiff_const.prodMk contDiff_id)
    refine LineLS.SuppIn.zsmul (suppIn_sum _ fun i _ => ?_) _
    have hface : ∀ ε : ℝ, (ε = 0 ∨ ε = 1) → ∀ x ∈ cube 𝔇.q,
        face i ε (sΨ c₀ δ s) x ∈ (susp 𝔇 c₀ hc₀).D ∩ (susp 𝔇 c₀ hc₀).F s := by
      intro ε hε x hx
      have hεI : ε ∈ Icc (0 : ℝ) 1 := by rcases hε with rfl | rfl <;> norm_num
      have hm := TrivChains.insertNth_mem_cube i hεI hx
      refine ⟨⟨(sΨ_mem hδ hm (dist_bound (hs₀ _ hm) hs)).1, ⟨Fin.castSucc i, ?_⟩⟩,
        sΨ_mem hδ hm (dist_bound (hs₀ _ hm) hs)⟩
      simp only [face, CubeDatum.z, sΨ, slift_z]
      rw [𝔇.σ_z _ hm i, Fin.insertNth_apply_same]
      rcases hε with rfl | rfl <;> simp
    exact LineLS.SuppIn.zsmul (LineLS.SuppIn.sub
      (LineLS.suppIn_single 1 (TrivChains.contDiff_face hsm _ _) (hface 0 (Or.inl rfl)))
      (LineLS.suppIn_single 1 (TrivChains.contDiff_face hsm _ _) (hface 1 (Or.inr rfl)))) _

theorem det_susp (c₀ : ℕ) (hc₀ : ∀ x ∈ cube (𝔇.q + 1), ‖eval (𝔇.σ x) 𝔇.U‖ + 1 ≤ c₀) (δ : ℝ)
    (s : ℂ) (x : Fin (𝔇.q + 1) → ℝ) :
    (Matrix.of fun i : Fin (𝔇.q + 1 + 1) => Fin.cases
      (fderiv ℝ (fun s' : ℂ => (susp 𝔇 c₀ hc₀).z (sΨ c₀ δ s' x) i) s 1)
      (fun j : Fin (𝔇.q + 1) =>
        fderiv ℝ (fun x' => (susp 𝔇 c₀ hc₀).z (sΨ c₀ δ s x') i) x (Pi.single j 1))).det =
    (-1) ^ (𝔇.q + 1) * (Matrix.of fun i j : Fin (𝔇.q + 1) =>
      fderiv ℝ (fun x' => 𝔇.z (𝔇.σ x') i) x (Pi.single j 1)).det := by
  have hz : ∀ i : Fin (𝔇.q + 1), ∀ y : Fin (𝔇.q + 1) → ℝ, ∀ s' : ℂ,
      (susp 𝔇 c₀ hc₀).z (sΨ c₀ δ s' y) (Fin.castSucc i) = 𝔇.z (𝔇.σ y) i := by
    intro i y s'; simp [CubeDatum.z, sΨ]
  have hw : ∀ y : Fin (𝔇.q + 1) → ℝ, ∀ s' : ℂ,
      (susp 𝔇 c₀ hc₀).z (sΨ c₀ δ s' y) (Fin.last _) = s' - c₀ := by
    intro y s'; simp [CubeDatum.z, sΨ]
  rw [Matrix.det_succ_column_zero, Fin.sum_univ_castSucc]
  have h0 : ∀ i : Fin (𝔇.q + 1), fderiv ℝ (fun s' : ℂ =>
      (susp 𝔇 c₀ hc₀).z (sΨ c₀ δ s' x) (Fin.castSucc i)) s 1 = 0 := fun i => by
    simp only [hz, fderiv_const_apply, zero_apply]
  have h1 : fderiv ℝ (fun s' : ℂ => (susp 𝔇 c₀ hc₀).z (sΨ c₀ δ s' x) (Fin.last _)) s 1 = 1 := by
    simp only [hw]
    rw [fderiv_sub_const, fderiv_fun_id, ContinuousLinearMap.id_apply]
  simp only [Matrix.of_apply, Fin.cases_zero, h0, mul_zero, zero_mul, Finset.sum_const_zero,
    zero_add, h1, mul_one, Fin.val_last]
  congr 1
  congr 1
  ext i j
  simp only [Matrix.submatrix_apply, Matrix.of_apply, Fin.succAbove_last, Fin.cases_succ, hz]

/-- **The period of `ω_s` over the standard cube is a fibre period of the suspension.** -/
theorem susp_afib (c₀ : ℕ) (hc₀ : ∀ x ∈ cube (𝔇.q + 1), ‖eval (𝔇.σ x) 𝔇.U‖ + 1 ≤ c₀)
    {s₀ : ℂ} (hs₀ : ∀ x ∈ cube (𝔇.q + 1), s₀ ≠ eval (𝔇.σ x) 𝔇.U) :
    (susp 𝔇 c₀ hc₀).Afib s₀ fun s => 2 * Real.pi * Complex.I * 𝔇.per 𝔇.σc s := by
  have hcont : ContinuousOn (fun x => ‖s₀ - eval (𝔇.σ x) 𝔇.U‖) (cube (𝔇.q + 1)) :=
    (continuous_const.sub ((contDiff_evalR 𝔇.U).continuous.comp
      𝔇.σ_smooth.continuous)).norm.continuousOn
  obtain ⟨x₀, hx₀, hmin⟩ := (isCompact_Icc (a := (0 : Fin (𝔇.q + 1) → ℝ)) (b := 1)).exists_isMinOn
    ⟨0, fun _ => le_refl _, fun _ => zero_le_one⟩ hcont
  set δ := ‖s₀ - eval (𝔇.σ x₀) 𝔇.U‖ / 2 with hδdef
  have hδ : 0 < δ := by
    have : 0 < ‖s₀ - eval (𝔇.σ x₀) 𝔇.U‖ := norm_pos_iff.2 (sub_ne_zero.2 (hs₀ x₀ hx₀))
    linarith
  have hs₀' : ∀ x ∈ cube (𝔇.q + 1), 2 * δ ≤ ‖s₀ - eval (𝔇.σ x) 𝔇.U‖ := fun x hx => by
    have h := hmin hx
    rw [Set.mem_ofPred_eq] at h
    rw [hδdef]; linarith
  refine ⟨suspFam hδ hs₀', ?_⟩
  filter_upwards [ball_mem_nhds s₀ hδ] with s hs
  congr 1
  show 𝔇.per 𝔇.σc s = ∑ _j : Fin 1, (((-1) ^ (𝔇.q + 1) : ℤ) : ℂ) *
    ∫ x in cube (𝔇.q + 1), (susp 𝔇 c₀ hc₀).fibDens (sΨ c₀ δ) s x
  rw [Fin.sum_univ_one, per, σc, Finsupp.sum_single_index (by simp), Int.cast_one, one_mul]
  have he : ∀ x ∈ cube (𝔇.q + 1), (susp 𝔇 c₀ hc₀).fibDens (sΨ c₀ δ) s x =
      (-1) ^ (𝔇.q + 1) * 𝔇.perDens 𝔇.σ s x := fun x hx => by
    have hn := dist_bound (hs₀' x hx) hs
    rw [CubeDatum.fibDens, det_susp c₀ hc₀ δ s x, perDens]
    simp only [sΨ, map_mul, eval_slift_rename, eval_X, slift_iv, chiD_eq hδ hn]
    ring
  have hmeas : MeasurableSet (cube (𝔇.q + 1)) := measurableSet_Icc
  rw [setIntegral_congr_fun hmeas he,
    integral_const_mul, ← mul_assoc]
  push_cast
  rw [← mul_pow]; norm_num

end CubeDatum

end SemialgMoments.ArithVar.VarN
