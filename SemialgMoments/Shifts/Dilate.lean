module

public import SemialgMoments.ThmE.Analytic.ComplexData

/-!
# Dilations of continuable Nilsson germs

For `a ≠ 0` the substitution `t ↦ a t` maps germs at `a t₁` continuing along paths avoiding `S`
to germs at `t₁` continuing along paths avoiding `a⁻¹ S` (`cont_dil`), preserves the Nilsson
conditions (`nilsAt_dil`, via `Nils.comp_add`), and maps the convergent series of `CR` to
convergent series of `CR` (`rescale_mem_CR`).
-/

@[expose] public section
noncomputable section

open Set Metric Complex Filter Topology unitInterval Polynomial
open scoped PowerSeries
open SemialgMoments.Monodromy SemialgMoments.PSEval

namespace SemialgMoments.ThmE.Analytic

/-! ### Translation of Nilsson functions -/

theorem ev_comp (A B : (ℂ → ℂ)[X]) (q w : ℂ) : ev (A.comp B) q w = ev A q (ev B q w) := by
  simp only [ev, Polynomial.map_comp, eval_comp]

theorem CoeffAn.zero' {r : ℝ} : CoeffAn (0 : (ℂ → ℂ)[X]) r := fun j => by
  rw [coeff_zero]; exact analyticOnNhd_const

theorem CoeffAn.fsum {ι : Type*} (s : Finset ι) {f : ι → (ℂ → ℂ)[X]} {r : ℝ}
    (h : ∀ i ∈ s, CoeffAn (f i) r) : CoeffAn (∑ i ∈ s, f i) r := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using CoeffAn.zero'
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem CoeffAn.pow {Q : (ℂ → ℂ)[X]} {r : ℝ} (hQ : CoeffAn Q r) (n : ℕ) : CoeffAn (Q ^ n) r := by
  induction n with
  | zero => rw [pow_zero, ← Polynomial.C_1]; exact CoeffAn.C analyticOnNhd_const
  | succ n ih => rw [pow_succ]; exact ih.mul hQ

theorem CoeffAn.comp {P Q : (ℂ → ℂ)[X]} {r : ℝ} (hP : CoeffAn P r) (hQ : CoeffAn Q r) :
    CoeffAn (P.comp Q) r := by
  rw [comp_eq_sum_left, Polynomial.sum]
  exact CoeffAn.fsum _ fun j _ => (CoeffAn.C (hP j)).mul (hQ.pow j)

/-- Nilsson functions are stable under translation. -/
theorem Nils.comp_add {u : ℂ → ℂ} (hu : Nils u) (c : ℂ) : Nils (fun w => u (w + c)) := by
  obtain ⟨R⟩ := hu
  have he : (R.ex : ℂ) ≠ 0 := by exact_mod_cast R.ex_pos.ne'
  set k : ℂ := cexp (c / R.ex)
  have hk : 0 < ‖k‖ := norm_pos_iff.2 (Complex.exp_ne_zero _)
  set P' : (ℂ → ℂ)[X] := Polynomial.C (fun _ => cexp (-((R.NN : ℂ) / R.ex) * c)) *
    (R.PP.map (precomp (fun q => k * q))).comp (X + Polynomial.C (fun _ => c))
  have hr : 0 < min (R.rad / ‖k‖) 1 := lt_min (div_pos R.rad_pos hk) one_pos
  refine ⟨⟨R.ex, R.ex_pos, R.NN, P', min (R.rad / ‖k‖) 1, hr, min_le_right _ _, ?_,
    R.cut - c.re, fun w hw => ?_⟩⟩
  · refine (CoeffAn.C analyticOnNhd_const).mul (CoeffAn.comp ?_ (CoeffAn.X.add
      (CoeffAn.C analyticOnNhd_const)))
    intro j x hx
    rw [coeff_map]
    show AnalyticAt ℂ (fun y => R.PP.coeff j (k * y)) x
    have hx' : k * x ∈ ball (0 : ℂ) R.rad := by
      rw [mem_ball_zero_iff] at hx ⊢
      rw [norm_mul]
      have := lt_of_lt_of_le hx (min_le_left _ _)
      rw [lt_div_iff₀ hk] at this
      linarith
    exact (R.an j _ hx').comp (analyticAt_const.mul analyticAt_id)
  · have hw' : (w + c).re < R.cut := by simp only [add_re]; linarith
    rw [R.spec _ hw', ev_smul, ev_comp, ev_precomp]
    have h1 : ev (X + Polynomial.C (fun _ => c)) (cexp (w / R.ex)) w = w + c := by
      simp [ev]
    have h2 : k * cexp (w / R.ex) = cexp ((w + c) / R.ex) := by
      rw [← Complex.exp_add]; congr 1; field_simp; ring
    rw [h1, h2, ← mul_assoc, ← Complex.exp_add]
    congr 2
    ring

/-! ### Dilated germs -/

variable {S : Set ℂ} {t₁ a : ℂ}

/-- The preimage of `S` under `z ↦ a z`. -/
def dilS (a : ℂ) (S : Set ℂ) : Set ℂ := {z | a * z ∈ S}

theorem dilS_finite (ha : a ≠ 0) (hS : S.Finite) : (dilS a S).Finite :=
  hS.preimage (mul_right_injective₀ ha).injOn

theorem continuous_mulL (a : ℂ) : Continuous fun z : ℂ => a * z := continuous_const.mul continuous_id

/-- The dilated path. -/
def dilPath (a : ℂ) {x y : ℂ} (δ : Path x y) : Path (a * x) (a * y) := δ.map (continuous_mulL a)

theorem dilPath_apply (a : ℂ) {x y : ℂ} (δ : Path x y) (t : I) : dilPath a δ t = a * δ t := rfl

theorem cont_dil {f : ℂ → ℂ} (hf : Cont S (a * t₁) f) : Cont (dilS a S) t₁ (fun z => f (a * z)) := by
  refine ⟨hf.1.comp_of_eq (analyticAt_const.mul analyticAt_id) rfl, fun x δ hδ => ?_⟩
  obtain ⟨G, hG, hG0⟩ := hf.2 _ (dilPath a δ) fun t => hδ t
  refine ⟨fun t => G t ∘ fun z => a * z, hG.pullbackMap (differentiable_const _ |>.mul
    differentiable_id) δ.continuous rfl, ?_⟩
  exact hG0.comp_tendsto ((continuous_mulL a).tendsto t₁)

/-- The dilated germ. -/
def dilO (φ : O S (a * t₁)) : O (dilS a S) t₁ := mk (cont_dil (rep_cont φ))

theorem rep_dilO (φ : O S (a * t₁)) :
    rep (dilO φ) =ᶠ[𝓝 t₁] fun z => rep φ (a * z) := rep_mk _

/-- **Transport of the Nilsson condition.** -/
theorem nilsAt_dil {φ : O S (a * t₁)} {e e' : ℂ → ℂ} {c : ℂ} (he' : Continuous e')
    (he : ∀ w, a * e' w = e (w + c)) (h : NilsAt φ e) : NilsAt (dilO φ) e' := by
  obtain ⟨c₀, hav, hmain⟩ := h
  refine ⟨c₀ - c.re, fun w hw => ?_, fun w₀ hw₀ δ hδ F hF hF0 => ?_⟩
  · show ¬ (a * e' w ∈ S)
    rw [he]; exact hav _ (by simp only [add_re]; linarith)
  · set δ' : Path (a * t₁) (e (w₀ + c)) := (dilPath a δ).cast rfl (he w₀).symm
    have hδ' : ∀ t, δ' t ∉ S := fun t => hδ t
    obtain ⟨G, hG, hG0⟩ := (rep_cont φ).2 _ δ' hδ'
    obtain ⟨u₀, hu₀N, hu₀an, hu₀⟩ := hmain (w₀ + c) (by simp only [add_re]; linarith) δ' hδ' G hG hG0
    have hG' : IsContinuation δ (fun t => G t ∘ fun z => a * z) :=
      hG.pullbackMap (differentiable_const _ |>.mul differentiable_id) δ.continuous rfl
    have h0 : (fun t => G t ∘ fun z => a * z) 0 =ᶠ[𝓝 (δ 0)] F 0 := by
      rw [δ.source]
      exact (hG0.comp_tendsto ((continuous_mulL a).tendsto t₁)).trans
        ((rep_dilO φ).symm.trans hF0.symm)
    have h1 := hG'.eventuallyEq δ.continuous hF (t₀ := 0) h0 1
    rw [δ.target] at h1
    refine ⟨fun w => u₀ (w + c), hu₀N.comp_add c, fun w hw => ?_, ?_⟩
    · exact (hu₀an _ (by simp only [Set.mem_ofPred_eq, add_re] at hw ⊢; linarith)).comp_of_eq
        (analyticAt_id.add analyticAt_const) rfl
    · have h2 := h1.symm.comp_tendsto (he'.tendsto w₀)
      have h3 := hu₀.comp_tendsto ((continuous_id.add continuous_const).tendsto w₀)
      filter_upwards [h2, h3] with w hw2 hw3
      simp only [Function.comp_apply, Pi.add_apply, id] at hw2 hw3 ⊢
      rw [hw2, he, hw3]

theorem exp_add_log (ha : a ≠ 0) (w : ℂ) : cexp (w + Complex.log a) = a * cexp w := by
  rw [Complex.exp_add, Complex.exp_log ha, mul_comm]

theorem nilsCond_dil (ha : a ≠ 0) {φ : O S (a * t₁)} (h : NilsCond S φ) :
    NilsCond (dilS a S) (dilO φ) := by
  refine ⟨fun p hp => nilsAt_dil (e := chartAt (a * p)) (c := Complex.log a)
    (differentiable_chartAt p).continuous (fun w => ?_) (h.1 _ hp),
    nilsAt_dil (e := chartInf) (c := -Complex.log a) differentiable_chartInf.continuous
      (fun w => ?_) h.2⟩
  · simp only [chartAt, exp_add_log ha]; ring
  · simp only [chartInf]
    rw [Complex.exp_add, Complex.exp_neg, Complex.exp_log ha]
    field_simp

/-- The dilated Nilsson germ. -/
def dilN (ha : a ≠ 0) (hS : S.Finite) (φ : NR (a * t₁) hS) : NR t₁ (dilS_finite ha hS) :=
  ⟨dilO (φ : O S (a * t₁)), nilsCond_dil ha φ.2⟩

theorem eval_rescale (p : ℂ⟦X⟧) (t : ℂ) :
    PSEval.eval (PowerSeries.rescale a p) t = PSEval.eval p (a * t) := by
  simp only [PSEval.eval, PowerSeries.coeff_rescale]
  exact tsum_congr fun n => by rw [mul_pow]; ring

/-- **Dilation of convergent Nilsson series.** -/
theorem rescale_mem_CR (ha : a ≠ 0) (hS : S.Finite) {ρ : ℝ} (hρ : ‖a * t₁‖ < ρ)
    {p : ℂ⟦X⟧} (hp : p ∈ CR (a * t₁) hS ρ hρ) :
    ∃ hρ' : ‖t₁‖ < ρ / ‖a‖,
      PowerSeries.rescale a p ∈ CR t₁ (dilS_finite ha hS) (ρ / ‖a‖) hρ' := by
  have hna : 0 < ‖a‖ := norm_pos_iff.2 ha
  have hρ' : ‖t₁‖ < ρ / ‖a‖ := by
    rw [lt_div_iff₀ hna, mul_comm, ← norm_mul]; exact hρ
  refine ⟨hρ', ?_, ?_⟩
  · have := hp.1
    unfold AbsConv at this ⊢
    refine this.congr fun n => ?_
    rw [PowerSeries.coeff_rescale, norm_mul, norm_pow, div_pow]
    field_simp
  · obtain ⟨φ, hφ⟩ := hp.2
    refine ⟨dilN ha hS φ, ?_⟩
    refine (rep_dilO (φ : O S (a * t₁))).trans ?_
    have := hφ.comp_tendsto ((continuous_mulL a).tendsto t₁)
    refine this.trans (Eventually.of_forall fun z => ?_)
    simp only [Function.comp_apply, eval_rescale]

end SemialgMoments.ThmE.Analytic

end
