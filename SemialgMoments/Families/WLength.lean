module

public import SemialgMoments.Families.SAInf

/-!
# The weighted length argument

* `length_bound_gen`: if `|F'| ≤ η Σ_p Γ_p'(g_p) |g_p'|` with monotone `g_p` and increasing `Γ_p`,
  then `|ΔF| ≤ η Σ_p |ΔΓ_p(g_p)|`.
* **`speed_bound`**: along a differentiable curve `y` in `Y` whose face coordinates stay fixed,
  `|dU(y')| ≤ √NQ · (5 Σ_j |z_j'|(1 + |z_j|⁻¹ + |z_j - 1|⁻¹) + Σ_i |w_i'| + |(1/h)'|)`.
-/

@[expose] public section
noncomputable section

open Set Filter Topology Matrix ComplexConjugate

namespace SemialgMoments.Families.OMin

/-- **General length bound.** -/
theorem length_bound_gen {ι : Type} [Fintype ι] {F : ℝ → ℝ} {g : ι → ℝ → ℝ}
    {Γ Γ' : ι → ℝ → ℝ} {u v η : ℝ} (huv : u ≤ v)
    (hF : ContinuousOn F (Icc u v)) (hFd : ∀ c ∈ Ioo u v, DifferentiableAt ℝ F c)
    (hgd : ∀ p, ∀ c ∈ Ioo u v, DifferentiableAt ℝ (g p) c)
    (hgc : ∀ p, ContinuousOn (g p) (Icc u v))
    (hmono : ∀ p, MonotoneOn (g p) (Icc u v) ∨ AntitoneOn (g p) (Icc u v))
    (hΓ : ∀ p x, HasDerivAt (Γ p) (Γ' p x) x) (hΓ0 : ∀ p x, 0 ≤ Γ' p x)
    (hle : ∀ c ∈ Ioo u v, |deriv F c| ≤ η * ∑ p, Γ' p (g p c) * |deriv (g p) c|) :
    |F v - F u| ≤ η * ∑ p, |Γ p (g p v) - Γ p (g p u)| := by
  classical
  set σ : ι → ℝ := fun p => if MonotoneOn (g p) (Icc u v) then 1 else -1
  have hσd : ∀ p, ∀ c ∈ Ioo u v, |deriv (g p) c| = σ p * deriv (g p) c := fun p c hc => by
    by_cases hm : MonotoneOn (g p) (Icc u v)
    · simp only [σ, ite_eq_left hm, one_mul]; exact abs_of_nonneg (abs_deriv_of_monotoneOn hc hm)
    · have ha := (hmono p).resolve_left hm
      simp only [σ, ite_eq_right hm]
      have : 0 ≤ deriv (fun t => -g p t) c := abs_deriv_of_monotoneOn hc ha.neg
      rw [deriv.fun_neg] at this
      rw [abs_of_nonpos (by linarith)]; ring
  have hΓmono : ∀ p, Monotone (Γ p) := fun p =>
    monotone_of_deriv_nonneg (fun x => (hΓ p x).differentiableAt) fun x => (hΓ p x).deriv ▸ hΓ0 p x
  have hσv : ∀ p, |Γ p (g p v) - Γ p (g p u)| = σ p * (Γ p (g p v) - Γ p (g p u)) := fun p => by
    by_cases hm : MonotoneOn (g p) (Icc u v)
    · simp only [σ, ite_eq_left hm, one_mul]
      exact abs_of_nonneg (sub_nonneg.2 (hΓmono p (hm ⟨le_rfl, huv⟩ ⟨huv, le_rfl⟩ huv)))
    · have ha := (hmono p).resolve_left hm
      simp only [σ, ite_eq_right hm]
      rw [abs_of_nonpos (sub_nonpos.2 (hΓmono p (ha ⟨le_rfl, huv⟩ ⟨huv, le_rfl⟩ huv)))]; ring
  have key := abs_sub_le_of_deriv_le (F := F) (G := fun t => η * ∑ p, σ p * Γ p (g p t))
    (F' := deriv F) (G' := fun c => η * ∑ p, σ p * (Γ' p (g p c) * deriv (g p) c)) huv hF
    (continuousOn_const.mul (continuousOn_finsetSum _ fun p _ => continuousOn_const.mul
      (((continuous_iff_continuousAt.2 fun x => (hΓ p x).continuousAt)).comp_continuousOn (hgc p))))
    (fun c hc => (hFd c hc).hasDerivAt)
    (fun c hc => HasDerivAt.const_mul η (HasDerivAt.fun_sum fun p _ =>
      ((hΓ p (g p c)).comp c (hgd p c hc).hasDerivAt).const_mul (σ p)))
    (fun c hc => by
      refine (hle c hc).trans (le_of_eq ?_)
      congr 1
      exact Finset.sum_congr rfl fun p _ => by rw [hσd p c hc]; ring)
  calc |F v - F u| ≤ η * ∑ p, σ p * Γ p (g p v) - η * ∑ p, σ p * Γ p (g p u) := key
    _ = η * ∑ p, |Γ p (g p v) - Γ p (g p u)| := by
      rw [← mul_sub, ← Finset.sum_sub_distrib]
      congr 1; exact Finset.sum_congr rfl fun p _ => by rw [hσv]; ring

end SemialgMoments.Families.OMin

namespace SemialgMoments.ArithVar.VarN.QLift

open CubeDatum LerayCalc ExplLift QLin

variable (𝔇 : CubeDatum)

theorem hasDerivAt_eval_curve (P : MvPolynomial (Fin 𝔇.N) ℂ) {y : ℝ → Fin 𝔇.N → ℂ} {c : ℝ}
    (hd : DifferentiableAt ℝ y c) :
    HasDerivAt (fun t => MvPolynomial.eval (y t) P) (polyD P (y c) (deriv y c)) c := by
  have := ((hasFDerivAt_eval P (y c)).restrictScalars ℝ).comp_hasDerivAt c hd.hasDerivAt
  exact this

theorem sq2_le_sq_sum {α : Type} [Fintype α] (x : α → ℂ) : sq2 x ≤ (∑ i, ‖x i‖) ^ 2 := by
  unfold sq2
  have h := Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ) (f := fun i => ‖x i‖)
    (fun i _ => norm_nonneg _)
  simpa using h

/-- **The weighted speed bound** along a curve in `Y`. -/
theorem speed_bound {y : ℝ → Fin 𝔇.N → ℂ} {c : ℝ} (hd : DifferentiableAt ℝ y c)
    (hY : ∀ᶠ t in 𝓝 c, y t ∈ 𝔇.Y)
    (hfix : ∀ j, (𝔇.z (y c) j = 0 ∨ 𝔇.z (y c) j = 1) → deriv y c (Fin.castAdd 𝔇.k j) = 0) :
    ‖polyD 𝔇.U (y c) (deriv y c)‖ ≤ Real.sqrt (NQy 𝔇 (y c)) *
      (∑ j, ‖deriv y c (Fin.castAdd 𝔇.k j)‖ *
          (5 * (1 + ‖𝔇.z (y c) j‖⁻¹ + ‖𝔇.z (y c) j - 1‖⁻¹)) +
        ∑ i, ‖deriv y c (Fin.natAdd (𝔇.q + 1) i)‖ +
        ‖deriv (fun t => (MvPolynomial.eval (y t) 𝔇.h)⁻¹) c‖) := by
  set y' := deriv y c
  have hyc : y c ∈ 𝔇.Y := hY.self_of_nhds
  have ht : ∀ i, polyD (𝔇.eqs i) (y c) y' = 0 := fun i => by
    have h1 := hasDerivAt_eval_curve 𝔇 (𝔇.eqs i) hd
    have h0 : (fun t => MvPolynomial.eval (y t) (𝔇.eqs i)) =ᶠ[𝓝 c] fun _ => (0 : ℂ) :=
      hY.mono fun t ht => ht.1 i
    exact h1.unique ((hasDerivAt_const c (0 : ℂ)).congr_of_eventuallyEq h0)
  set v : Fin (𝔇.q + 1) → ℂ := fun j => y' (Fin.castAdd 𝔇.k j)
  have hlift : y' = liftv 𝔇 (y c) v := tangent_eq_liftv 𝔇 (dJ_ne_of_mem_Y 𝔇 hyc) ht
  have hD : ∀ j, (((1 + ‖𝔇.z (y c) j‖ ^ 2 : ℝ)) : ℂ) ≠ 0 := fun j => by
    exact_mod_cast (show (1 + ‖𝔇.z (y c) j‖ ^ 2 : ℝ) ≠ 0 by positivity)
  have hcw0 : ∀ j, cw 𝔇 (y c) j = 0 → 𝔇.z (y c) j = 0 ∨ 𝔇.z (y c) j = 1 := fun j h => by
    unfold cw wt at h
    rcases mul_eq_zero.1 h with h | h
    · rcases mul_eq_zero.1 h with h | h
      · exact Or.inl h
      · exact Or.inr (sub_eq_zero.1 h)
    · exact absurd h (inv_ne_zero (hD j))
  set a : Fin (𝔇.q + 1) → ℂ := fun j => if cw 𝔇 (y c) j = 0 then 0 else v j / cw 𝔇 (y c) j
  have hva : ∀ j, v j = cw 𝔇 (y c) j * a j := fun j => by
    by_cases h : cw 𝔇 (y c) j = 0
    · simp only [a, ite_eq_left h, mul_zero]; exact hfix j (hcw0 j h)
    · simp only [a, ite_eq_right h]; field_simp
  have hwx : wx (cw 𝔇 (y c)) a = v := funext fun j => (hva j).symm
  have hdU := dU_sq_le 𝔇 (y c) v a hva
  rw [← hlift] at hdU
  -- the three parts of `Q`
  set A := ∑ j, ‖a j‖
  set B := ∑ i, ‖(Mz 𝔇 (y c) *ᵥ wx (cw 𝔇 (y c)) a) i‖
  set C := ‖ℓv 𝔇 (y c) ⬝ᵥ wx (cw 𝔇 (y c)) a‖
  have hQ : Qf (cw 𝔇 (y c)) (Mz 𝔇 (y c)) (ℓv 𝔇 (y c)) a ≤ (A + B + C) ^ 2 := by
    have h1 := sq2_le_sq_sum a
    have h2 := sq2_le_sq_sum (Mz 𝔇 (y c) *ᵥ wx (cw 𝔇 (y c)) a)
    have hA : 0 ≤ A := Finset.sum_nonneg fun _ _ => norm_nonneg _
    have hB : 0 ≤ B := Finset.sum_nonneg fun _ _ => norm_nonneg _
    have hC : 0 ≤ C := norm_nonneg _
    unfold Qf
    nlinarith [mul_nonneg hA hB, mul_nonneg hA hC, mul_nonneg hB hC]
  have hNQ0 : 0 ≤ NQy 𝔇 (y c) := NQ_nonneg _ _ _ _
  have hmain : ‖polyD 𝔇.U (y c) y'‖ ≤ Real.sqrt (NQy 𝔇 (y c)) * (A + B + C) := by
    have hABC : 0 ≤ A + B + C := by positivity
    rw [← Real.sqrt_sq hABC, ← Real.sqrt_mul hNQ0]
    exact Real.le_sqrt_of_sq_le (hdU.trans (mul_le_mul_of_nonneg_left hQ hNQ0))
  refine hmain.trans (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
  -- compare the parts
  have hA : A ≤ ∑ j, ‖y' (Fin.castAdd 𝔇.k j)‖ * (5 * (1 + ‖𝔇.z (y c) j‖⁻¹ + ‖𝔇.z (y c) j - 1‖⁻¹)) :=
    Finset.sum_le_sum fun j _ => by
      by_cases h : cw 𝔇 (y c) j = 0
      · simp only [a, ite_eq_left h, norm_zero]; positivity
      · simp only [a, ite_eq_right h, norm_div]
        rw [div_eq_mul_inv]
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        have hz0 : 𝔇.z (y c) j ≠ 0 := fun hz => h (by unfold cw wt; rw [hz]; ring)
        have hz1 : 𝔇.z (y c) j ≠ 1 := fun hz => h (by unfold cw wt; rw [hz]; ring)
        exact inv_norm_cw_le hz0 hz1
  have hB : B = ∑ i, ‖y' (Fin.natAdd (𝔇.q + 1) i)‖ := Finset.sum_congr rfl fun i _ => by
    rw [Mz_wx, hwx, ← hlift, norm_neg]
  have hC : C = ‖deriv (fun t => (MvPolynomial.eval (y t) 𝔇.h)⁻¹) c‖ := by
    have hh : MvPolynomial.eval (y c) 𝔇.h ≠ 0 := hyc.2
    have h1 := (hasDerivAt_eval_curve 𝔇 𝔇.h hd).inv hh
    have e : (fun t => (MvPolynomial.eval (y t) 𝔇.h)⁻¹) = (fun t => MvPolynomial.eval (y t) 𝔇.h)⁻¹ :=
      rfl
    rw [e, h1.deriv]
    simp only [C]
    rw [ℓv_wx, hwx, ← hlift, norm_div, norm_neg, norm_mul, norm_pow, norm_inv, norm_pow]
    field_simp
    rfl
  rw [hB, hC]
  linarith

end SemialgMoments.ArithVar.VarN.QLift
