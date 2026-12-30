module

public import SemialgMoments.ThmE.Analytic.AlgNils

/-!
# The Nilsson ring is stable under `d/dt`

* `Nils.deriv`: the derivative of a Nilsson function (in the logarithmic coordinate) is Nilsson.
* `IsContinuation.deriv`, `derivO`: differentiation of continuable germs.
* `NilsAt.deriv`, `derivN`: the Nilsson ring is stable under `d/dt`.
-/

@[expose] public section
noncomputable section

open Filter Topology Set Metric Complex Polynomial unitInterval
open scoped Classical

namespace SemialgMoments.ThmE.Analytic

open SemialgMoments.Monodromy

/-! ### Derivatives of Nilsson functions -/

theorem CoeffAn.zero {r : ℝ} : CoeffAn (0 : (ℂ → ℂ)[X]) r := fun j => by
  rw [coeff_zero]; exact analyticOnNhd_const

theorem CoeffAn.X_pow {r : ℝ} (n : ℕ) : CoeffAn ((Polynomial.X : (ℂ → ℂ)[X]) ^ n) r := fun j => by
  rw [coeff_X_pow]
  split_ifs
  · exact analyticOnNhd_const
  · exact analyticOnNhd_const

theorem CoeffAn.sum {ι : Type*} (s : Finset ι) {P : ι → (ℂ → ℂ)[X]} {r : ℝ}
    (h : ∀ i ∈ s, CoeffAn (P i) r) : CoeffAn (∑ i ∈ s, P i) r := by
  induction s using Finset.induction_on with
  | empty => simpa using CoeffAn.zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem ev_sum {ι : Type*} (s : Finset ι) (P : ι → (ℂ → ℂ)[X]) (q w : ℂ) :
    ev (∑ i ∈ s, P i) q w = ∑ i ∈ s, ev (P i) q w := by
  simp [ev, Polynomial.map_sum, Polynomial.eval_finsetSum]

theorem ev_monomial (a : ℂ → ℂ) (n : ℕ) (q w : ℂ) :
    ev (Polynomial.C a * Polynomial.X ^ n) q w = a q * w ^ n := by
  simp [ev]

/-- **Derivative of a Nilsson function.** -/
theorem Nils.deriv {u : ℂ → ℂ} (hu : Nils u) : Nils (deriv u) := by
  obtain ⟨R⟩ := hu
  set d := R.PP.natDegree
  set c : ℕ → ℂ → ℂ := fun j => R.PP.coeff j
  set e : ℂ := (R.ex : ℂ)
  have he : e ≠ 0 := by simp [e, R.ex_pos.ne']
  set N : ℂ := (R.NN : ℂ)
  set a : ℕ → ℂ → ℂ := fun j q => -(N / e) * c j q + q * _root_.deriv (c j) q / e
  set b : ℕ → ℂ → ℂ := fun j q => (j : ℂ) * c j q
  set P' : (ℂ → ℂ)[X] := ∑ j ∈ Finset.range (d + 1),
    (Polynomial.C (a j) * Polynomial.X ^ j + Polynomial.C (b j) * Polynomial.X ^ (j - 1))
  have han : CoeffAn P' R.rad := by
    refine CoeffAn.sum _ fun j _ => ?_
    have hc : AnalyticOnNhd ℂ (c j) (ball 0 R.rad) := R.an j
    have ha : AnalyticOnNhd ℂ (a j) (ball 0 R.rad) := fun q hq =>
      (analyticAt_const.mul (hc q hq)).add
        ((analyticAt_id.mul (hc.deriv q hq)).div analyticAt_const he)
    have hb : AnalyticOnNhd ℂ (b j) (ball 0 R.rad) := fun q hq => analyticAt_const.mul (hc q hq)
    exact ((CoeffAn.C ha).mul (CoeffAn.X_pow j)).add ((CoeffAn.C hb).mul (CoeffAn.X_pow _))
  set cut' := min R.cut (R.ex * Real.log R.rad)
  refine ⟨⟨R.ex, R.ex_pos, R.NN, P', R.rad, R.rad_pos, R.rad_le, han, cut', fun w hw => ?_⟩⟩
  have hw1 : w.re < R.cut := lt_of_lt_of_le hw (min_le_left _ _)
  have hq : cexp (w / e) ∈ ball (0 : ℂ) R.rad := by
    rw [mem_ball_zero_iff]; exact norm_tau R.ex_pos R.rad_pos (lt_of_lt_of_le hw (min_le_right _ _))
  -- `u` near `w`
  set g : ℂ → ℂ := fun w => cexp (-(N / e) * w) *
    ∑ j ∈ Finset.range (d + 1), c j (cexp (w / e)) * w ^ j
  have hug : u =ᶠ[𝓝 w] g := by
    filter_upwards [(isOpen_lt continuous_re continuous_const).mem_nhds hw1] with y hy
    rw [R.spec y hy, ev_eq_sum]
  have hE : HasDerivAt (fun w => cexp (-(N / e) * w)) (cexp (-(N / e) * w) * (-(N / e))) w := by
    have := ((hasDerivAt_id w).const_mul (-(N / e))).cexp
    simpa using this
  have hQ : HasDerivAt (fun w => cexp (w / e)) (cexp (w / e) * (1 / e)) w := by
    have := ((hasDerivAt_id w).div_const e).cexp
    simpa using this
  have hterm : ∀ j ∈ Finset.range (d + 1), HasDerivAt (fun w => c j (cexp (w / e)) * w ^ j)
      (_root_.deriv (c j) (cexp (w / e)) * (cexp (w / e) * (1 / e)) * w ^ j +
        c j (cexp (w / e)) * ((j : ℂ) * w ^ (j - 1))) w := by
    intro j _
    have h1 : HasDerivAt (fun w => c j (cexp (w / e)))
        (_root_.deriv (c j) (cexp (w / e)) * (cexp (w / e) * (1 / e))) w :=
      ((R.an j _ hq).differentiableAt.hasDerivAt).comp w hQ
    exact h1.mul (hasDerivAt_pow j w)
  have hg := hE.mul (HasDerivAt.fun_sum hterm)
  rw [(hg.congr_of_eventuallyEq hug).deriv, ev_sum]
  simp only [ev_add, ev_monomial]
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [a, b, N, e]
  field_simp
  ring

/-! ### Derivatives of continuable germs -/

theorem _root_.SemialgMoments.Monodromy.IsContinuation.deriv {γ : I → ℂ} {F : I → ℂ → ℂ}
    (hF : IsContinuation γ F) : IsContinuation γ (fun t => _root_.deriv (F t)) :=
  ⟨fun t => (hF.analyticAt t).deriv, fun t => by
    filter_upwards [hF.locally_eq t] with s hs
    exact hs.deriv⟩

variable {S : Set ℂ} {t₀ : ℂ}

theorem Cont.deriv {f : ℂ → ℂ} (hf : Cont S t₀ f) : Cont S t₀ (_root_.deriv f) := by
  refine ⟨hf.1.deriv, fun x δ hδ => ?_⟩
  obtain ⟨F, hF, hF0⟩ := hf.2 x δ hδ
  exact ⟨_, hF.deriv, hF0.deriv⟩

/-- `d/dt` on continuable germs. -/
def derivO (φ : O S t₀) : O S t₀ := Analytic.mk (rep_cont φ).deriv

theorem rep_derivO (φ : O S t₀) : rep (derivO φ) =ᶠ[𝓝 t₀] _root_.deriv (rep φ) := rep_mk _

theorem rep_deriv_of_eq {φ : O S t₀} {f : ℂ → ℂ} (h : rep φ =ᶠ[𝓝 t₀] f) :
    rep (derivO φ) =ᶠ[𝓝 t₀] _root_.deriv f :=
  (rep_derivO φ).trans h.deriv

/-- **`NilsAt` is stable under `d/dt`**, for a chart with `1/e'` Nilsson. -/
theorem NilsAt.deriv {e : ℂ → ℂ} (hed : Differentiable ℂ e) {e' : ℂ → ℂ}
    (he' : ∀ w, HasDerivAt e (e' w) w) (he'0 : ∀ w, e' w ≠ 0) (hNe : Nils fun w => (e' w)⁻¹)
    {φ : O S t₀} (h : NilsAt φ e) : NilsAt (derivO φ) e := by
  obtain ⟨c, hS1, hN⟩ := h
  refine ⟨c, hS1, fun w₀ hw₀ δ hδ F hF hF0 => ?_⟩
  obtain ⟨G, hG, hG0⟩ := (rep_cont φ).2 _ δ hδ
  obtain ⟨u, hu, hua, hue⟩ := hN w₀ hw₀ δ hδ G hG hG0
  -- `F` is the derivative of `G`
  have hend : F 1 =ᶠ[𝓝 (e w₀)] _root_.deriv (G 1) := by
    have := hF.eventuallyEq δ.continuous hG.deriv (t₀ := 0)
      (by rw [δ.source]; exact hF0.trans ((rep_derivO φ).trans (hG0.symm.deriv))) 1
    simpa [δ.target] using this
  refine ⟨fun w => _root_.deriv u w * (e' w)⁻¹, hu.deriv.mul hNe,
    fun w hw => ((hua.deriv) w hw).mul (?_), ?_⟩
  · -- analyticity of `1/e'`: `e' = deriv e`
    have : (fun w => (e' w)⁻¹) = fun w => (_root_.deriv e w)⁻¹ :=
      funext fun w => by rw [(he' w).deriv]
    rw [this]
    exact ((hed.analyticAt w).deriv).inv (by rw [(he' w).deriv]; exact he'0 w)
  · -- the chain rule
    have hGa : AnalyticAt ℂ (G 1) (e w₀) := by simpa [δ.target] using hG.analyticAt 1
    have hev : ∀ᶠ w in 𝓝 w₀, AnalyticAt ℂ (G 1) (e w) :=
      hed.continuous.continuousAt.eventually (isOpen_analyticAt ℂ (G 1) |>.mem_nhds hGa)
    have hd := hue.deriv
    filter_upwards [hev, hd, hed.continuous.continuousAt.eventually hend] with w h1 h2 h3
    simp only [Function.comp_apply] at h3 ⊢
    have hc : HasDerivAt (G 1 ∘ e) (_root_.deriv (G 1) (e w) * e' w) w :=
      h1.differentiableAt.hasDerivAt.comp w (he' w)
    rw [hc.deriv] at h2
    rw [h3, ← h2]
    field_simp [he'0 w]

theorem nilsAt_chartAt_deriv {φ : O S t₀} {p : ℂ} (h : NilsAt φ (chartAt p)) :
    NilsAt (derivO φ) (chartAt p) := by
  refine h.deriv (differentiable_chartAt p) (e' := fun w => cexp w) (fun w => ?_)
    (fun w => Complex.exp_ne_zero w) ?_
  · exact (Complex.hasDerivAt_exp w).const_add p
  · exact Nils.exp_neg.congr (c := 0) fun w _ => by simp [Complex.exp_neg]

theorem nilsAt_chartInf_deriv {φ : O S t₀} (h : NilsAt φ chartInf) :
    NilsAt (derivO φ) chartInf := by
  refine h.deriv differentiable_chartInf (e' := fun w => -cexp (-w)) (fun w => ?_)
    (fun w => neg_ne_zero.2 (Complex.exp_ne_zero _)) ?_
  · have : chartInf = fun w => cexp (-w) := funext fun w => (Complex.exp_neg w).symm
    rw [this]
    have := ((hasDerivAt_id w).neg).cexp
    simpa using this
  · have := (Nils.const (-1)).mul Nils.exp
    exact this.congr (c := 0) fun w _ => by simp [Complex.exp_neg]

variable (hS : S.Finite)

theorem derivO_mem {φ : O S t₀} (h : φ ∈ NR t₀ hS) : derivO φ ∈ NR t₀ hS :=
  ⟨fun p hp => nilsAt_chartAt_deriv (h.1 p hp), nilsAt_chartInf_deriv h.2⟩

/-- `d/dt` on the Nilsson ring. -/
def derivN (φ : NR t₀ hS) : NR t₀ hS := ⟨derivO φ, derivO_mem hS φ.2⟩

end SemialgMoments.ThmE.Analytic
