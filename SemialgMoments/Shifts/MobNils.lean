module

public import SemialgMoments.Shifts.Dilate
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-!
# The Möbius substitution `t ↦ t/(1+bt)` on continuable Nilsson germs

`mob b z = z/(1+bz)`. Germs at `mob b t₁` continuing along paths avoiding `S` pull back to germs
at `t₁` continuing along paths avoiding `mobS b S` (the preimage of `S` together with the pole
`-1/b`) (`cont_mob`). In the logarithmic charts the substitution is
`w ↦ w + c + H(e^w)` with `H` holomorphic near `0` and `H 0 = 0`, and this coordinate change
preserves Nilsson functions (`Nils.comp_psi`). Hence the Nilsson conditions are preserved
(`nilsCond_mob`), provided `1/b` is among the punctures, since `∞` is mapped to `1/b`.
-/

@[expose] public section
noncomputable section

open Set Metric Complex Filter Topology unitInterval Polynomial
open scoped PowerSeries
open SemialgMoments.Monodromy SemialgMoments.PSEval

namespace SemialgMoments.ThmE.Analytic

/-! ### A holomorphic change of the logarithmic coordinate -/

theorem Nils.comp_psi {u : ℂ → ℂ} (hu : Nils u) (c : ℂ) {H : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (hH : AnalyticOnNhd ℂ H (ball 0 r)) {c₁ Kc : ℝ}
    (hre : ∀ w : ℂ, w.re < c₁ → (w + c + H (cexp w)).re < w.re + Kc) :
    Nils (fun w => u (w + c + H (cexp w))) := by
  obtain ⟨R⟩ := hu
  have he : (R.ex : ℂ) ≠ 0 := by exact_mod_cast R.ex_pos.ne'
  set K : ℂ → ℂ := fun q => c + H (q ^ R.ex) with hKdef
  set Λ : ℂ → ℂ := fun q => q * cexp (K q / R.ex) with hΛdef
  have hr1 : 0 < min r 1 := lt_min hr one_pos
  have hK : AnalyticOnNhd ℂ K (ball 0 (min r 1)) := by
    intro q hq
    have hq' : q ^ R.ex ∈ ball (0 : ℂ) r := by
      rw [mem_ball_zero_iff] at hq ⊢
      rw [norm_pow]
      have h1 : ‖q‖ < 1 := lt_of_lt_of_le hq (min_le_right _ _)
      have h2 : ‖q‖ < r := lt_of_lt_of_le hq (min_le_left _ _)
      calc ‖q‖ ^ R.ex ≤ ‖q‖ := pow_le_of_le_one (norm_nonneg _) h1.le R.ex_pos.ne'
        _ < r := h2
    exact analyticAt_const.add (AnalyticAt.comp (g := H) (f := fun y : ℂ => y ^ R.ex) (hH _ hq')
      (analyticAt_id.pow R.ex))
  have hΛ : AnalyticOnNhd ℂ Λ (ball 0 (min r 1)) := fun q hq =>
    analyticAt_id.mul ((hK q hq).div analyticAt_const he).cexp
  have hΛ0 : Λ 0 = 0 := by simp [Λ]
  obtain ⟨δ, hδ, hδΛ⟩ := Metric.continuousAt_iff.1
    (hΛ 0 (mem_ball_self hr1)).continuousAt R.rad R.rad_pos
  set r' : ℝ := min (min r 1) δ with hr'def
  have hr' : 0 < r' := lt_min hr1 hδ
  have hr'1 : r' ≤ min r 1 := min_le_left _ _
  have hΛball : ∀ q ∈ ball (0 : ℂ) r', Λ q ∈ ball (0 : ℂ) R.rad := by
    intro q hq
    have := hδΛ (show dist q 0 < δ from lt_of_lt_of_le hq (min_le_right _ _))
    rwa [hΛ0] at this
  set P' : (ℂ → ℂ)[X] := Polynomial.C (fun q => cexp (-((R.NN : ℂ) / R.ex) * K q)) *
    (R.PP.map (precomp Λ)).comp (X + Polynomial.C K)
  refine ⟨⟨R.ex, R.ex_pos, R.NN, P', r', hr', le_trans hr'1 (min_le_right _ _), ?_,
    min c₁ (R.cut - Kc), fun w hw => ?_⟩⟩
  · refine (CoeffAn.C fun q hq => (analyticAt_const.mul (hK q (ball_subset_ball hr'1 hq))).cexp).mul
      (CoeffAn.comp ?_ (CoeffAn.X.add (CoeffAn.C fun q hq => hK q (ball_subset_ball hr'1 hq))))
    intro j x hx
    rw [coeff_map]
    show AnalyticAt ℂ (fun y => R.PP.coeff j (Λ y)) x
    exact (R.an j _ (hΛball x hx)).comp (hΛ x (ball_subset_ball hr'1 hx))
  · have hw1 : w.re < c₁ := lt_of_lt_of_le hw (min_le_left _ _)
    have hw2 : w.re < R.cut - Kc := lt_of_lt_of_le hw (min_le_right _ _)
    have hψ : (w + c + H (cexp w)).re < R.cut := by linarith [hre w hw1]
    have hq : cexp (w / R.ex) ^ R.ex = cexp w := by
      rw [← Complex.exp_nat_mul]; congr 1; field_simp
    have hKq : K (cexp (w / R.ex)) = c + H (cexp w) := by simp only [K, hq]
    rw [R.spec _ hψ, ev_smul, ev_comp, ev_precomp]
    have h1 : ev (X + Polynomial.C K) (cexp (w / R.ex)) w = w + K (cexp (w / R.ex)) := by
      simp [ev]
    have h2 : Λ (cexp (w / R.ex)) = cexp ((w + c + H (cexp w)) / R.ex) := by
      simp only [Λ, hKq]; rw [← Complex.exp_add]; congr 1; field_simp <;> ring
    rw [h1, h2, hKq, ← mul_assoc, ← Complex.exp_add]
    congr 2
    · ring
    · ring

/-- A radius on which `e^w` is small and `H(e^w)` is small. -/
theorem exists_c₁ {H : ℂ → ℂ} {r : ℝ} (hr : 0 < r) (hH : AnalyticOnNhd ℂ H (ball 0 r))
    (hH0 : H 0 = 0) : ∃ c₁ : ℝ, ∀ w : ℂ, w.re < c₁ → cexp w ∈ ball (0 : ℂ) r ∧ ‖H (cexp w)‖ < 1 := by
  obtain ⟨δ, hδ, hδH⟩ := Metric.continuousAt_iff.1 (hH 0 (mem_ball_self hr)).continuousAt 1 one_pos
  set m := min r δ
  have hm : 0 < m := lt_min hr hδ
  refine ⟨Real.log m, fun w hw => ?_⟩
  have hn : ‖cexp w‖ < m := by
    rw [Complex.norm_exp]
    calc Real.exp w.re < Real.exp (Real.log m) := Real.exp_lt_exp.2 hw
      _ = m := Real.exp_log hm
  refine ⟨mem_ball_zero_iff.2 (lt_of_lt_of_le hn (min_le_left _ _)), ?_⟩
  have := hδH (show dist (cexp w) 0 < δ by
    rw [dist_zero_right]; exact lt_of_lt_of_le hn (min_le_right _ _))
  rwa [hH0, dist_zero_right] at this

/-! ### The Möbius map -/

variable {S : Set ℂ} {t₁ b : ℂ}

/-- `z ↦ z/(1+bz)`. -/
def mob (b z : ℂ) : ℂ := z / (1 + b * z)

/-- The pole and the preimage of `S`. -/
def mobS (b : ℂ) (S : Set ℂ) : Set ℂ := {z | 1 + b * z = 0} ∪ {z | mob b z ∈ S}

theorem pole_sub (b : ℂ) : {z : ℂ | 1 + b * z = 0} ⊆ {-b⁻¹} := by
  intro z hz
  have hb : b ≠ 0 := by rintro rfl; simp at hz
  simp only [mem_ofPred_eq] at hz
  simp only [mem_singleton_iff]
  field_simp
  linear_combination hz

theorem mob_inv {z : ℂ} (hz : 1 + b * z ≠ 0) : mob b z / (1 - b * mob b z) = z := by
  simp only [mob]
  have : 1 - b * (z / (1 + b * z)) = 1 / (1 + b * z) := by field_simp <;> ring
  rw [this, div_div_eq_mul_div, div_one, div_mul_cancel₀ _ hz]

theorem mobS_finite (b : ℂ) (hS : S.Finite) : (mobS b S).Finite := by
  refine ((finite_singleton _).subset (pole_sub b)).union ?_
  refine ((finite_singleton (-b⁻¹)).union (hS.image fun w => w / (1 - b * w))).subset ?_
  intro z hz
  by_cases h : 1 + b * z = 0
  · exact Or.inl (pole_sub b h)
  · exact Or.inr ⟨mob b z, hz, mob_inv h⟩

theorem analyticAt_mob {z : ℂ} (h : 1 + b * z ≠ 0) : AnalyticAt ℂ (mob b) z :=
  analyticAt_id.div (analyticAt_const.add (analyticAt_const.mul analyticAt_id)) h

/-- The image of a path avoiding the pole. -/
def mobPath (b : ℂ) {x y : ℂ} (δ : Path x y) (hδ : ∀ t, 1 + b * δ t ≠ 0) :
    Path (mob b x) (mob b y) :=
  mkPath (fun t => mob b (δ t))
    (δ.continuous.div (continuous_const.add (continuous_const.mul δ.continuous)) hδ)
    (by simp) (by simp)

theorem _root_.SemialgMoments.Monodromy.IsContinuation.pullbackMap' {γ : I → ℂ}
    {F : I → ℂ → ℂ} (hF : IsContinuation γ F) {e : ℂ → ℂ} {δ : I → ℂ}
    (he : ∀ t, AnalyticAt ℂ e (δ t)) (hγ : e ∘ δ = γ) :
    IsContinuation δ (fun t => F t ∘ e) := by
  have hγt : ∀ t, e (δ t) = γ t := fun t => congrFun hγ t
  constructor
  · intro t
    have := hF.analyticAt t
    rw [← hγt t] at this
    exact this.comp (he t)
  · intro t
    filter_upwards [hF.locally_eq t] with s hs
    rw [← hγt s] at hs
    exact (he s).continuousAt.eventually hs

theorem cont_mob (ht : 1 + b * t₁ ≠ 0) {f : ℂ → ℂ} (hf : Cont S (mob b t₁) f) :
    Cont (mobS b S) t₁ (fun z => f (mob b z)) := by
  refine ⟨hf.1.comp_of_eq (analyticAt_mob ht) rfl, fun x δ hδ => ?_⟩
  have hnz : ∀ t, 1 + b * δ t ≠ 0 := fun t h => hδ t (Or.inl h)
  obtain ⟨G, hG, hG0⟩ := hf.2 _ (mobPath b δ hnz) fun t h => hδ t (Or.inr h)
  refine ⟨fun t => G t ∘ mob b, hG.pullbackMap' (fun t => analyticAt_mob (hnz t)) rfl, ?_⟩
  exact hG0.comp_tendsto (analyticAt_mob ht).continuousAt.tendsto

/-- The pulled back germ. -/
def mobO (ht : 1 + b * t₁ ≠ 0) (φ : O S (mob b t₁)) : O (mobS b S) t₁ :=
  mk (cont_mob ht (rep_cont φ))

theorem rep_mobO (ht : 1 + b * t₁ ≠ 0) (φ : O S (mob b t₁)) :
    rep (mobO ht φ) =ᶠ[𝓝 t₁] fun z => rep φ (mob b z) := rep_mk _

/-- **Transport of the Nilsson condition.** -/
theorem nilsAt_mob (ht : 1 + b * t₁ ≠ 0) {φ : O S (mob b t₁)} {e e' : ℂ → ℂ}
    (he' : Continuous e') {c : ℂ} {H : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (hH : AnalyticOnNhd ℂ H (ball 0 r)) (hH0 : H 0 = 0) {c₁ : ℝ}
    (hc : ∀ w : ℂ, w.re < c₁ → 1 + b * e' w ≠ 0 ∧ mob b (e' w) = e (w + c + H (cexp w)))
    (h : NilsAt φ e) : NilsAt (mobO ht φ) e' := by
  obtain ⟨c₀, hav, hmain⟩ := h
  obtain ⟨c₂, hc₂⟩ := exists_c₁ hr hH hH0
  have hψre : ∀ w : ℂ, w.re < c₂ → (w + c + H (cexp w)).re < w.re + (c.re + 1) := by
    intro w hw
    have h1 := (hc₂ w hw).2
    have h2 : (H (cexp w)).re ≤ ‖H (cexp w)‖ := Complex.re_le_norm _
    simp only [add_re]; linarith
  have hψan : ∀ w : ℂ, w.re < c₂ → AnalyticAt ℂ (fun w => w + c + H (cexp w)) w := fun w hw =>
    (analyticAt_id.add analyticAt_const).add ((hH _ (hc₂ w hw).1).comp analyticAt_id.cexp)
  set cn := min (min c₁ c₂) (c₀ - (c.re + 1)) with hcn
  have hb1 : ∀ w : ℂ, w.re < cn → w.re < c₁ := fun w hw =>
    lt_of_lt_of_le hw ((min_le_left _ _).trans (min_le_left _ _))
  have hb2 : ∀ w : ℂ, w.re < cn → w.re < c₂ := fun w hw =>
    lt_of_lt_of_le hw ((min_le_left _ _).trans (min_le_right _ _))
  have hb3 : ∀ w : ℂ, w.re < cn → (w + c + H (cexp w)).re < c₀ := fun w hw => by
    have := hψre w (hb2 w hw)
    have : w.re < c₀ - (c.re + 1) := lt_of_lt_of_le hw (min_le_right _ _)
    linarith
  refine ⟨cn, fun w hw hm => ?_, fun w₀ hw₀ δ hδ F hF hF0 => ?_⟩
  · rcases hm with h1 | h2
    · exact (hc w (hb1 w hw)).1 h1
    · have h2' : mob b (e' w) ∈ S := h2
      rw [(hc w (hb1 w hw)).2] at h2'
      exact hav _ (hb3 w hw) h2'
  · have hnz : ∀ t, 1 + b * δ t ≠ 0 := fun t h => hδ t (Or.inl h)
    set δ' : Path (mob b t₁) (e (w₀ + c + H (cexp w₀))) :=
      (mobPath b δ hnz).cast rfl (hc w₀ (hb1 w₀ hw₀)).2.symm
    have hδ' : ∀ t, δ' t ∉ S := fun t h => hδ t (Or.inr h)
    obtain ⟨G, hG, hG0⟩ := (rep_cont φ).2 _ δ' hδ'
    obtain ⟨u₀, hu₀N, hu₀an, hu₀⟩ := hmain _ (hb3 w₀ hw₀) δ' hδ' G hG hG0
    have hG' : IsContinuation δ (fun t => G t ∘ mob b) :=
      hG.pullbackMap' (fun t => analyticAt_mob (hnz t)) rfl
    have h0 : (fun t => G t ∘ mob b) 0 =ᶠ[𝓝 (δ 0)] F 0 := by
      rw [δ.source]
      exact (hG0.comp_tendsto (analyticAt_mob ht).continuousAt.tendsto).trans
        ((rep_mobO ht φ).symm.trans hF0.symm)
    have h1 := hG'.eventuallyEq δ.continuous hF (t₀ := 0) h0 1
    rw [δ.target] at h1
    refine ⟨fun w => u₀ (w + c + H (cexp w)),
      hu₀N.comp_psi c hr hH (c₁ := c₂) (Kc := c.re + 1) hψre, fun w hw => ?_, ?_⟩
    · exact AnalyticAt.comp (g := u₀) (f := fun w => w + c + H (cexp w)) (hu₀an _ (hb3 w hw))
        (hψan w (hb2 w hw))
    · have h2 := h1.symm.comp_tendsto (he'.tendsto w₀)
      have h3 := hu₀.comp_tendsto (hψan w₀ (hb2 w₀ hw₀)).continuousAt.tendsto
      have h4 : ∀ᶠ w in 𝓝 w₀, w.re < c₁ :=
        (isOpen_lt continuous_re continuous_const).mem_nhds (hb1 w₀ hw₀)
      filter_upwards [h2, h3, h4] with w hw2 hw3 hw4
      simp only [Function.comp_apply] at hw2 hw3 ⊢
      rw [hw2, (hc w hw4).2, hw3]

/-! ### The charts -/

/-- `-log(1 + λ q)`. -/
def Hl (l : ℂ) (q : ℂ) : ℂ := -Complex.log (1 + l * q)

theorem hl_props (l : ℂ) :
    0 < (‖l‖ + 1)⁻¹ ∧ AnalyticOnNhd ℂ (Hl l) (ball 0 (‖l‖ + 1)⁻¹) ∧ Hl l 0 = 0 ∧
      ∀ q ∈ ball (0 : ℂ) (‖l‖ + 1)⁻¹, 1 + l * q ≠ 0 ∧ cexp (Hl l q) = (1 + l * q)⁻¹ := by
  have hpos : 0 < ‖l‖ + 1 := by positivity
  have hre : ∀ q ∈ ball (0 : ℂ) (‖l‖ + 1)⁻¹, 0 < (1 + l * q).re := by
    intro q hq
    rw [mem_ball_zero_iff] at hq
    have h1 : ‖l * q‖ < 1 := by
      rw [norm_mul]
      calc ‖l‖ * ‖q‖ ≤ ‖l‖ * (‖l‖ + 1)⁻¹ := mul_le_mul_of_nonneg_left hq.le (norm_nonneg _)
        _ < 1 := by rw [mul_inv_lt_iff₀ hpos]; linarith
    have h2 : |(l * q).re| ≤ ‖l * q‖ := Complex.abs_re_le_norm _
    simp only [add_re, one_re]
    linarith [neg_abs_le (l * q).re]
  refine ⟨inv_pos.2 hpos, fun q hq => ?_, by simp [Hl], fun q hq => ⟨fun h => ?_, ?_⟩⟩
  · exact ((analyticAt_const.add (analyticAt_const.mul analyticAt_id)).clog
      (Or.inl (hre q hq))).neg
  · have := hre q hq; rw [h] at this; simp at this
  · have hne : 1 + l * q ≠ 0 := fun h => by have := hre q hq; rw [h] at this; simp at this
    rw [Hl, Complex.exp_neg, Complex.exp_log hne]

theorem exp_psi (w c H : ℂ) : cexp (w + c + H) = cexp w * cexp c * cexp H := by
  rw [Complex.exp_add, Complex.exp_add]

theorem alg1 (b q : ℂ) (hb : b ≠ 0) (hq : q ≠ 0) (hn : 1 + -b * q ≠ 0) :
    (-b⁻¹ + q) / (1 + b * (-b⁻¹ + q)) = (q * -b ^ 2 * (1 + -b * q)⁻¹)⁻¹ := by
  rw [show 1 + b * (-b⁻¹ + q) = b * q by rw [mul_add, mul_neg, mul_inv_cancel₀ hb]; ring,
    mul_inv, inv_inv]
  field_simp
  ring

theorem alg2 (b p q : ℂ) (hs : 1 + b * p ≠ 0) (hn : 1 + b * p + b * q ≠ 0) :
    (p + q) / (1 + b * (p + q)) =
      p / (1 + b * p) + q * ((1 + b * p) ^ 2)⁻¹ * (1 + b / (1 + b * p) * q)⁻¹ := by
  rw [show 1 + b / (1 + b * p) * q = (1 + b * p + b * q) / (1 + b * p) by field_simp, inv_div,
    show 1 + b * (p + q) = 1 + b * p + b * q by ring]
  have hs' : 1 + p * b ≠ 0 := by rwa [mul_comm p b]
  have hn' : 1 + p * b + q * b ≠ 0 := by rwa [mul_comm p b, mul_comm q b]
  field_simp
  ring

theorem alg3 (b q : ℂ) (hb : b ≠ 0) (hq : q ≠ 0) (hbq : q + b ≠ 0) :
    q⁻¹ / (1 + b * q⁻¹) = b⁻¹ + q * -(b ^ 2)⁻¹ * (1 + b⁻¹ * q)⁻¹ := by
  rw [show 1 + b⁻¹ * q = (q + b) / b by field_simp <;> ring,
    show 1 + b * q⁻¹ = (q + b) / q by field_simp <;> ring, inv_div]
  field_simp
  ring

/-- **The Nilsson conditions are preserved.** -/
theorem nilsCond_mob (ht : 1 + b * t₁ ≠ 0) (hinf : b ≠ 0 → b⁻¹ ∈ S) {φ : O S (mob b t₁)}
    (h : NilsCond S φ) : NilsCond (mobS b S) (mobO ht φ) := by
  refine ⟨fun p hp => ?_, ?_⟩
  · by_cases hp0 : 1 + b * p = 0
    · -- the pole goes to `∞`
      have hb : b ≠ 0 := by rintro rfl; simp at hp0
      have hp : p = -b⁻¹ := pole_sub b hp0
      obtain ⟨hr, hH, hH0, hq⟩ := hl_props (-b)
      refine nilsAt_mob ht (e := chartInf) (differentiable_chartAt p).continuous
        (c := Complex.log (-b ^ 2)) hr hH hH0 (c₁ := Real.log (‖-b‖ + 1)⁻¹)
        (fun w hw => ?_) h.2
      have hqw : cexp w ∈ ball (0 : ℂ) (‖-b‖ + 1)⁻¹ := by
        rw [mem_ball_zero_iff, Complex.norm_exp]
        calc Real.exp w.re < Real.exp (Real.log (‖-b‖ + 1)⁻¹) := Real.exp_lt_exp.2 hw
          _ = _ := Real.exp_log hr
      obtain ⟨hne, hex⟩ := hq _ hqw
      have hq0 : cexp w ≠ 0 := Complex.exp_ne_zero w
      have hb2 : -b ^ 2 ≠ 0 := by simpa using hb
      simp only [chartAt, chartInf]
      rw [exp_psi, hex, Complex.exp_log hb2, hp]
      have h2 : 1 + b * (-b⁻¹ + cexp w) = b * cexp w := by
        rw [mul_add, mul_neg, mul_inv_cancel₀ hb]; ring
      refine ⟨by rw [h2]; exact mul_ne_zero hb hq0, ?_⟩
      simp only [mob]
      exact alg1 b (cexp w) hb hq0 hne
    · -- a finite puncture
      have hmp : mob b p ∈ S := by
        rcases hp with h' | h'
        · exact absurd h' hp0
        · exact h'
      set l : ℂ := b / (1 + b * p)
      obtain ⟨hr, hH, hH0, hq⟩ := hl_props l
      have hκ : ((1 + b * p) ^ 2)⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero _ hp0)
      refine nilsAt_mob ht (e := chartAt (mob b p)) (differentiable_chartAt p).continuous
        (c := Complex.log ((1 + b * p) ^ 2)⁻¹) hr hH hH0 (c₁ := Real.log (‖l‖ + 1)⁻¹)
        (fun w hw => ?_) (h.1 _ hmp)
      have hqw : cexp w ∈ ball (0 : ℂ) (‖l‖ + 1)⁻¹ := by
        rw [mem_ball_zero_iff, Complex.norm_exp]
        calc Real.exp w.re < Real.exp (Real.log (‖l‖ + 1)⁻¹) := Real.exp_lt_exp.2 hw
          _ = _ := Real.exp_log hr
      obtain ⟨hne, hex⟩ := hq _ hqw
      have hfac : 1 + b * (p + cexp w) = (1 + b * p) * (1 + l * cexp w) := by
        simp only [l]; field_simp <;> ring
      simp only [chartAt]
      rw [exp_psi, hex, Complex.exp_log hκ]
      have hn : 1 + b * p + b * cexp w ≠ 0 := by
        have := mul_ne_zero hp0 hne
        rw [← hfac] at this
        intro h0; apply this; linear_combination h0
      refine ⟨by rw [hfac]; exact mul_ne_zero hp0 hne, ?_⟩
      simp only [mob]
      exact alg2 b p (cexp w) hp0 hn
  · -- `∞`
    by_cases hb : b = 0
    · subst hb
      obtain ⟨hr, hH, hH0, hq⟩ := hl_props 0
      refine nilsAt_mob ht (e := chartInf) differentiable_chartInf.continuous (c := 0) hr hH hH0
        (c₁ := 0) (fun w _ => ?_) h.2
      simp [mob, chartInf, Hl]
    · obtain ⟨hr, hH, hH0, hq⟩ := hl_props b⁻¹
      have hb2 : -(b ^ 2)⁻¹ ≠ 0 := by simpa using hb
      refine nilsAt_mob ht (e := chartAt b⁻¹) differentiable_chartInf.continuous
        (c := Complex.log (-(b ^ 2)⁻¹)) hr hH hH0 (c₁ := Real.log (‖b⁻¹‖ + 1)⁻¹)
        (fun w hw => ?_) (h.1 _ (hinf hb))
      have hqw : cexp w ∈ ball (0 : ℂ) (‖b⁻¹‖ + 1)⁻¹ := by
        rw [mem_ball_zero_iff, Complex.norm_exp]
        calc Real.exp w.re < Real.exp (Real.log (‖b⁻¹‖ + 1)⁻¹) := Real.exp_lt_exp.2 hw
          _ = _ := Real.exp_log hr
      obtain ⟨hne, hex⟩ := hq _ hqw
      have hq0 : cexp w ≠ 0 := Complex.exp_ne_zero w
      have hbq : cexp w + b ≠ 0 := by
        intro h0; apply hne; field_simp; linear_combination h0
      simp only [chartAt, chartInf]
      rw [exp_psi, hex, Complex.exp_log hb2]
      have h1 : 1 + b * (cexp w)⁻¹ = (cexp w + b) / cexp w := by field_simp <;> ring
      refine ⟨by rw [h1]; exact div_ne_zero hbq hq0, ?_⟩
      simp only [mob]
      exact alg3 b (cexp w) hb hq0 hbq

/-- The pulled back Nilsson germ. -/
def mobN (ht : 1 + b * t₁ ≠ 0) (hinf : b ≠ 0 → b⁻¹ ∈ S) (hS : S.Finite)
    (φ : NR (mob b t₁) hS) : NR t₁ (mobS_finite b hS) :=
  ⟨mobO ht (φ : O S (mob b t₁)), nilsCond_mob ht hinf φ.2⟩

end SemialgMoments.ThmE.Analytic

end
