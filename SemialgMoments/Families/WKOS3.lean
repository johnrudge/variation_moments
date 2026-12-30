module

public import SemialgMoments.Families.WKOS2

/-!
# The weighted KOS theorem, III: the curve estimate

Along a curve of good points at scale `R ≥ R₁(k) = (116(k+1))²` with monotone coordinates,
the projected value `F = Lκ(U ∘ y)` changes by at most `11 |ι| ε` (`curve_estimate`): each
antiderivative changes by at most `10R + 20√2 arsinh((R+1)R^k) ≤ 11R`.
-/

@[expose] public section
noncomputable section

open Set Filter Topology

namespace SemialgMoments.ArithVar.VarN.WKOS

open CubeDatum LerayCalc ExplLift QLin QLift SemialgMoments.Families.OMin

variable (𝔇 : CubeDatum)

theorem abs_arsinh_le {a B : ℝ} (h : |a| ≤ B) : |Real.arsinh a| ≤ Real.arsinh B := by
  rw [abs_le] at h ⊢
  constructor
  · have := Real.arsinh_le_arsinh.2 (show -B ≤ a by linarith)
    rw [Real.arsinh_neg] at this; linarith
  · exact Real.arsinh_le_arsinh.2 h.2

theorem arsinh_bound {k : ℕ} {R : ℝ} (hR : 1 ≤ R) :
    Real.arsinh ((R + 1) * R ^ k) ≤ 4 + 2 * (k + 1) * Real.sqrt R := by
  have hRk : 1 ≤ R ^ k := one_le_pow₀ hR
  have hx : 0 ≤ (R + 1) * R ^ k := by positivity
  refine (arsinh_le_log hx).trans ?_
  have h1 : 1 + 2 * ((R + 1) * R ^ k) ≤ 5 * R ^ (k + 1) := by
    rw [pow_succ]; nlinarith
  have h2 : Real.log (1 + 2 * ((R + 1) * R ^ k)) ≤ Real.log (5 * R ^ (k + 1)) :=
    Real.log_le_log (by positivity) h1
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at h2
  have h5 : Real.log 5 ≤ 4 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 5 by norm_num); linarith
  have hlogR : Real.log R ≤ 2 * Real.sqrt R := by
    have hs : 0 < Real.sqrt R := Real.sqrt_pos.2 (by linarith)
    have := Real.log_le_sub_one_of_pos hs
    rw [Real.log_sqrt (by linarith)] at this
    linarith
  have : ((k + 1 : ℕ) : ℝ) * Real.log R ≤ (k + 1) * (2 * Real.sqrt R) := by
    push_cast; exact mul_le_mul_of_nonneg_left hlogR (by positivity)
  linarith

/-- The threshold scale. -/
def R₁ (k : ℕ) : ℝ := (116 * (k + 1)) ^ 2

theorem arsinh_term_le {k : ℕ} {R : ℝ} (hR : R₁ k ≤ R) :
    20 * Real.sqrt 2 * Real.arsinh ((R + 1) * R ^ k) ≤ R := by
  have hk : (116 : ℝ) ≤ 116 * (k + 1) := by nlinarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have hR1 : 1 ≤ R := by unfold R₁ at hR; nlinarith
  have hA := arsinh_bound (k := k) hR1
  have hs2 : Real.sqrt 2 ≤ 29 / 20 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hsR : 116 * (k + 1) ≤ Real.sqrt R := by
    rw [Real.le_sqrt (by positivity) (by linarith)]; exact hR
  have hsq := Real.sq_sqrt (show (0 : ℝ) ≤ R by linarith)
  have hA0 : 0 ≤ Real.arsinh ((R + 1) * R ^ k) := Real.arsinh_nonneg_iff.2 (by positivity)
  have h1 : 20 * Real.sqrt 2 * Real.arsinh ((R + 1) * R ^ k) ≤
      29 * (4 + 2 * (k + 1) * Real.sqrt R) := by
    have : 20 * Real.sqrt 2 ≤ 29 := by linarith
    calc 20 * Real.sqrt 2 * Real.arsinh ((R + 1) * R ^ k) ≤ 29 * Real.arsinh ((R + 1) * R ^ k) :=
          mul_le_mul_of_nonneg_right this hA0
      _ ≤ 29 * (4 + 2 * (k + 1) * Real.sqrt R) := by linarith
  have hk1 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  nlinarith [Real.sqrt_nonneg R]

theorem Γp_range {m R : ℝ} (hm : 0 < m) (hR : 1 ≤ R) (p : ι 𝔇) {x x' : ℝ} (hx : |x| ≤ R)
    (hx' : |x'| ≤ R) :
    |Γp 𝔇 m p x - Γp 𝔇 m p x'| ≤ 10 * R + 20 * Real.sqrt 2 * Real.arsinh ((R + 1) / m) := by
  have hA0 : 0 ≤ Real.arsinh ((R + 1) / m) := Real.arsinh_nonneg_iff.2 (by positivity)
  have hs : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have hxx : |x - x'| ≤ 2 * R := (abs_sub _ _).trans (by linarith)
  have ha : ∀ z : ℝ, |z| ≤ R + 1 → |Real.arsinh (z / m)| ≤ Real.arsinh ((R + 1) / m) := fun z hz =>
    abs_arsinh_le (by rw [abs_div, abs_of_pos hm]; exact div_le_div_of_nonneg_right hz hm.le)
  have h1 := ha x (by linarith); have h2 := ha x' (by linarith)
  have h3 := ha (x - 1) ((abs_sub _ _).trans (by simp; linarith))
  have h4 := ha (x' - 1) ((abs_sub _ _).trans (by simp; linarith))
  have hid : |x - x'| ≤ 10 * R + 20 * Real.sqrt 2 * Real.arsinh ((R + 1) / m) := by
    nlinarith [mul_nonneg hs hA0]
  rcases p with ⟨l, b⟩ | b
  · simp only [Γp, Sum.elim_inl]
    split_ifs with hl hb
    · simp only [ΓIm]
      have e : 5 * x + 10 * Real.sqrt 2 * Real.arsinh (x / m) -
          (5 * x' + 10 * Real.sqrt 2 * Real.arsinh (x' / m)) =
          5 * (x - x') + 10 * Real.sqrt 2 * (Real.arsinh (x / m) - Real.arsinh (x' / m)) := by ring
      rw [e]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 5),
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ 10 * Real.sqrt 2)]
      have := (abs_sub _ _).trans (add_le_add h1 h2)
      nlinarith [mul_nonneg hs hA0]
    · simp only [ΓRe]
      have e : 5 * x + 5 * Real.sqrt 2 * Real.arsinh (x / m) +
          5 * Real.sqrt 2 * Real.arsinh ((x - 1) / m) -
          (5 * x' + 5 * Real.sqrt 2 * Real.arsinh (x' / m) +
            5 * Real.sqrt 2 * Real.arsinh ((x' - 1) / m)) =
          5 * (x - x') + 5 * Real.sqrt 2 * (Real.arsinh (x / m) - Real.arsinh (x' / m)) +
            5 * Real.sqrt 2 * (Real.arsinh ((x - 1) / m) - Real.arsinh ((x' - 1) / m)) := by ring
      rw [e]
      set P := 5 * (x - x')
      set Q := 5 * Real.sqrt 2 * (Real.arsinh (x / m) - Real.arsinh (x' / m))
      set S := 5 * Real.sqrt 2 * (Real.arsinh ((x - 1) / m) - Real.arsinh ((x' - 1) / m))
      have t1 : |P + Q + S| ≤ |P| + |Q| + |S| :=
        (abs_add_le _ _).trans (by linarith [abs_add_le P Q])
      refine t1.trans ?_
      have e1 : |P| = 5 * |x - x'| := by simp only [P]; rw [abs_mul]; norm_num
      have e2 : ∀ w, |5 * Real.sqrt 2 * w| = 5 * Real.sqrt 2 * |w| := fun w => by
        rw [abs_mul, abs_of_nonneg (by positivity)]
      rw [e1, e2, e2]
      have g1 := (abs_sub _ _).trans (add_le_add h1 h2)
      have g2 := (abs_sub _ _).trans (add_le_add h3 h4)
      nlinarith [mul_nonneg hs hA0]
    · exact hid
  · exact hid

theorem continuous_dec : Continuous (dec 𝔇) := continuous_pi fun l => by
  have e : (fun x => dec 𝔇 x l) = fun x : ι 𝔇 → ℝ => ((x (Sum.inl (l, false)) : ℝ) : ℂ) +
      ((x (Sum.inl (l, true)) : ℝ) : ℂ) * Complex.I := funext fun x => Complex.mk_eq_add_mul_I _ _
  rw [e]; fun_prop

theorem coord_le {κ : ℂ} {σ : Strat 𝔇} {k : ℕ} {ε R c : ℝ} {x : ι 𝔇 → ℝ}
    (hG : Good 𝔇 κ σ k ε R c x) (p : ι 𝔇) : |x p| ≤ R := by
  obtain ⟨-, -, hρ, -, -, -, h1, h2, -⟩ := hG
  have hρ' : 1 + ‖dec 𝔇 x‖ + ‖hinv 𝔇 (dec 𝔇 x)‖ ≤ R := hρ
  have hn1 := norm_nonneg (dec 𝔇 x)
  have hn2 := norm_nonneg (hinv 𝔇 (dec 𝔇 x))
  rcases p with ⟨l, b⟩ | b
  · have hl : ‖dec 𝔇 x l‖ ≤ ‖dec 𝔇 x‖ := norm_le_pi_norm _ l
    cases b
    · have : x (Sum.inl (l, false)) = (dec 𝔇 x l).re := rfl
      rw [this]; linarith [Complex.abs_re_le_norm (dec 𝔇 x l)]
    · have : x (Sum.inl (l, true)) = (dec 𝔇 x l).im := rfl
      rw [this]; linarith [Complex.abs_im_le_norm (dec 𝔇 x l)]
  · cases b
    · rw [h1]; linarith [Complex.abs_re_le_norm (hinv 𝔇 (dec 𝔇 x))]
    · rw [h2]; linarith [Complex.abs_im_le_norm (hinv 𝔇 (dec 𝔇 x))]

/-- **The curve estimate.** -/
theorem curve_estimate {κ : ℂ} (hκ : ‖κ‖ = 1) {σ : Strat 𝔇} {k : ℕ} {ε R u v : ℝ}
    {γ : ℝ → ι 𝔇 → ℝ} (huv : u ≤ v) (hR : R₁ k ≤ R)
    (hG : ∀ s ∈ Icc u v, Good 𝔇 κ σ k ε R s (γ s))
    (hγd : ∀ p, ∀ c ∈ Ioo u v, DifferentiableAt ℝ (fun t => γ t p) c)
    (hγc : ∀ p, ContinuousOn (fun t => γ t p) (Icc u v))
    (hmono : ∀ p, MonotoneOn (fun t => γ t p) (Icc u v) ∨ AntitoneOn (fun t => γ t p) (Icc u v)) :
    |Lκ κ (MvPolynomial.eval (dec 𝔇 (γ v)) 𝔇.U) - Lκ κ (MvPolynomial.eval (dec 𝔇 (γ u)) 𝔇.U)| ≤
      11 * Fintype.card (ι 𝔇) * ε := by
  have hGu := hG u ⟨le_rfl, huv⟩
  have hR1 : 1 ≤ R := hGu.2.2.2.2.2.2.2.2
  have hε : 0 < ε := lt_of_le_of_lt (by positivity) hGu.2.2.2.1
  set m : ℝ := (R ^ k)⁻¹
  have hm : 0 < m := by positivity
  have hcont : Continuous fun y : Fin 𝔇.N → ℂ => Lκ κ (MvPolynomial.eval y 𝔇.U) := by
    unfold Lκ
    exact Complex.continuous_re.comp (continuous_const.mul (MvPolynomial.continuous_eval _))
  have hFc : ContinuousOn (fun s => Lκ κ (MvPolynomial.eval (dec 𝔇 (γ s)) 𝔇.U)) (Icc u v) :=
    (hcont.comp (continuous_dec 𝔇)).comp_continuousOn (continuousOn_pi.2 hγc)
  have hFd : ∀ c ∈ Ioo u v,
      DifferentiableAt ℝ (fun s => Lκ κ (MvPolynomial.eval (dec 𝔇 (γ s)) 𝔇.U)) c := fun c hc => by
    have hy := hasDerivAt_dec 𝔇 (fun p => (hγd p c hc).hasDerivAt)
    have h1 := hasDerivAt_eval_curve 𝔇 𝔇.U hy.differentiableAt
    exact ((Complex.reCLM.hasFDerivAt).comp_hasDerivAt c (h1.const_mul κ)).differentiableAt
  have hb := length_bound_gen (F := fun s => Lκ κ (MvPolynomial.eval (dec 𝔇 (γ s)) 𝔇.U))
    (g := fun p t => γ t p) (Γ := Γp 𝔇 m) (Γ' := Γp' 𝔇 m) (η := ε / R) huv hFc hFd hγd hγc hmono
    (hasDerivAt_Γp 𝔇 hm) (Γp'_nonneg 𝔇 m)
    (fun c hc => speed_le 𝔇 hκ hc hG (fun p => hγd p c hc))
  have hRm : (R + 1) / m = (R + 1) * R ^ k := by simp only [m]; rw [div_inv_eq_mul]
  have hterm : ∀ p, |Γp 𝔇 m p (γ v p) - Γp 𝔇 m p (γ u p)| ≤ 11 * R := fun p => by
    have := Γp_range 𝔇 hm hR1 p (coord_le 𝔇 (hG v ⟨huv, le_rfl⟩) p) (coord_le 𝔇 hGu p)
    rw [hRm] at this
    linarith [arsinh_term_le hR]
  calc _ ≤ ε / R * ∑ p, |Γp 𝔇 m p (γ v p) - Γp 𝔇 m p (γ u p)| := hb
    _ ≤ ε / R * ∑ _p : ι 𝔇, 11 * R :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p _ => hterm p) (by positivity)
    _ = 11 * Fintype.card (ι 𝔇) * ε := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        field_simp

end SemialgMoments.ArithVar.VarN.WKOS
