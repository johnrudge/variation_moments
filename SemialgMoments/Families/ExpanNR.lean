module

public import SemialgMoments.Families.ExpanAlg
public import SemialgMoments.Families.ThmDRay
public import SemialgMoments.Families.DiffDesc

/-!
# The expansion homomorphism on the Nilsson ring

For `w ∈ NR`, continue `w` down the ray `(0, τ]` (it is holomorphic on a slit disc about `0`)
and expand it at `0+` (Lemma mg(1)).

* `RayRep.mono`: ray representatives move down the ray.
* `exists_rayData`: every `w` has a ray representative on a slit disc, with an expansion (eqB).
* `rayData_agree`: two ray representatives of `w` agree near `0+`.
* `expNR : NR →+* HS`, injective; `expFN : FN →+* HS`.
-/

@[expose] public section
noncomputable section

open Filter Topology Set Metric Complex Polynomial Finset
open scoped Classical

namespace SemialgMoments.ThmE.Analytic

open SemialgMoments.Monodromy SemialgMoments.ArithVar unitInterval

variable {S : Set ℂ} (hS : S.Finite) {τ : ℝ}

local notation "FNτ" => FN (t₀ := (τ : ℂ)) hS
local notation "NRτ" => NR (τ : ℂ) hS

/-- **Ray representatives move down the ray.** -/
theorem RayRep.mono (hray : RayFree S τ) {t₁ t₂ : ℝ} (h2 : 0 < t₂) (h21 : t₂ ≤ t₁)
    (h1τ : t₁ ≤ τ) {w : O S (τ : ℂ)} {Φ : ℂ → ℂ}
    (hΦ : ∀ r : ℝ, t₂ ≤ r → r ≤ t₁ → AnalyticAt ℂ Φ r) (h : RayRep t₁ w Φ) :
    RayRep t₂ w Φ := by
  intro G hG hG0
  rcases eq_or_lt_of_le (h21.trans h1τ) with hτ | hτ
  · have h1 : t₁ = t₂ := le_antisymm (hτ ▸ h1τ) h21
    subst h1
    exact h G hG hG0
  set s₁ : ℝ := (τ - t₁) / (τ - t₂) with hs₁
  have hd : 0 < τ - t₂ := by linarith
  have hs0 : 0 ≤ s₁ := div_nonneg (by linarith) hd.le
  have hs1 : s₁ ≤ 1 := (div_le_one hd).2 (by linarith)
  have hkey : s₁ * (t₂ - τ) = t₁ - τ := by
    rw [hs₁, div_mul_eq_mul_div, div_eq_iff hd.ne']; ring
  -- the first part of the segment
  let φ : I → I := fun s => ⟨(s : ℝ) * s₁, mul_nonneg s.2.1 hs0,
    mul_le_one₀ s.2.2 hs0 hs1⟩
  have hφc : Continuous φ := by fun_prop
  have hpath1 : (⇑(raySeg τ t₂) ∘ φ) = ⇑(raySeg τ t₁) := by
    funext s
    simp only [Function.comp_apply, raySeg_apply, φ]
    congr 1
    rw [mul_assoc, hkey]
  have hGφ := hG.comp hφc
  rw [hpath1] at hGφ
  have hφ0 : φ 0 = 0 := Subtype.ext (by simp [φ])
  have hstart : (G ∘ φ) 0 =ᶠ[𝓝 (τ : ℂ)] rep w := by
    simp only [Function.comp_apply, hφ0]; exact hG0
  have hmid := h (G ∘ φ) hGφ hstart
  -- the second part
  let ψ : I → I := fun s => ⟨s₁ + (s : ℝ) * (1 - s₁),
    add_nonneg hs0 (mul_nonneg s.2.1 (by linarith)),
    by nlinarith [s.2.1, s.2.2]⟩
  have hψc : Continuous ψ := by fun_prop
  have hGψ := hG.comp hψc
  have hpts : ∀ s : I, ∃ r : ℝ, t₂ ≤ r ∧ r ≤ t₁ ∧ (⇑(raySeg τ t₂) ∘ ψ) s = (r : ℂ) := by
    intro s
    refine ⟨τ + (s₁ + (s : ℝ) * (1 - s₁)) * (t₂ - τ), ?_, ?_, ?_⟩
    · have : (s₁ + (s : ℝ) * (1 - s₁)) ≤ 1 := by nlinarith [s.2.1, s.2.2]
      nlinarith
    · have : s₁ ≤ s₁ + (s : ℝ) * (1 - s₁) := by nlinarith [s.2.1, s.2.2]
      nlinarith
    · simp only [Function.comp_apply, raySeg_apply, ψ]
  have hc : IsContinuation (⇑(raySeg τ t₂) ∘ ψ) (fun _ => Φ) :=
    isContinuation_const fun s => by
      obtain ⟨r, hr1, hr2, hr⟩ := hpts s
      rw [hr]; exact hΦ r hr1 hr2
  have hψ0 : ψ 0 = φ 1 := Subtype.ext (by simp [φ, ψ])
  have hψ1 : ψ 1 = 1 := Subtype.ext (by simp [ψ])
  have hpt0 : (⇑(raySeg τ t₂) ∘ ψ) 0 = (t₁ : ℂ) := by
    simp only [Function.comp_apply, hψ0]
    have := congrFun hpath1 1
    simp only [Function.comp_apply] at this
    rw [this, (raySeg τ t₁).target]
  have h0 : (G ∘ ψ) 0 =ᶠ[𝓝 ((⇑(raySeg τ t₂) ∘ ψ) 0)] Φ := by
    rw [hpt0]
    simp only [Function.comp_apply, hψ0]
    exact hmid
  have hend := hGψ.eventuallyEq ((raySeg τ t₂).continuous.comp hψc) hc h0 1
  simp only [Function.comp_apply, hψ1, (raySeg τ t₂).target] at hend
  exact hend

/-- Ray data for `w`: a representative on a slit disc, at every small base point, with an
expansion (eqB). -/
def RayData (w : O S (τ : ℂ)) (R : ℝ) (Φ : ℂ → ℂ) : Prop :=
  0 < R ∧ AnalyticOnNhd ℂ Φ (slitDisc R) ∧
    (∀ t : ℝ, 0 < t → t ≤ τ → t < R → RayRep t w Φ) ∧ HasExp (fun r : ℝ => Φ r)

theorem cexp_log_div {r : ℝ} (hr : 0 < r) (a : ℝ) :
    cexp (a * ((Real.log r : ℝ) : ℂ)) = ((r ^ a : ℝ) : ℂ) := by
  rw [← ofReal_mul, ← ofReal_exp, Real.rpow_def_of_pos hr, mul_comm]

/-- A Nilsson function gives an expansion on the ray. -/
theorem hasExp_of_nils {u : ℂ → ℂ} (hu : Nils u) :
    HasExp (fun r : ℝ => u (log (r : ℂ))) := by
  obtain ⟨R⟩ := hu
  refine ⟨R.ex, -(R.NN : ℤ), R.PP.natDegree, fun j => R.PP.coeff j, R.ex_pos,
    fun j => R.an j 0 (mem_ball_self R.rad_pos), ?_⟩
  have hcut : ∀ᶠ r in 𝓝[>] (0 : ℝ), r < Real.exp R.cut :=
    nhdsWithin_le_nhds (Iio_mem_nhds (Real.exp_pos _))
  filter_upwards [hcut, self_mem_nhdsWithin] with r hr (hr0 : 0 < r)
  have hlog : log (r : ℂ) = ((Real.log r : ℝ) : ℂ) := (ofReal_log hr0.le).symm
  have hre : (log (r : ℂ)).re < R.cut := by
    rw [hlog, ofReal_re]; exact (Real.log_lt_iff_lt_exp hr0).2 hr
  rw [R.spec _ hre, hlog]
  have hex : (R.ex : ℂ) ≠ 0 := by exact_mod_cast R.ex_pos.ne'
  have e1 : cexp (-((R.NN : ℂ) / R.ex) * ((Real.log r : ℝ) : ℂ)) =
      ((r ^ (((-(R.NN : ℤ) : ℤ) : ℝ) / (R.ex : ℝ)) : ℝ) : ℂ) := by
    rw [← cexp_log_div hr0]; congr 1; push_cast; ring
  have e2 : cexp (((Real.log r : ℝ) : ℂ) / R.ex) = ((r ^ ((1 : ℝ) / (R.ex : ℝ)) : ℝ) : ℂ) := by
    rw [← cexp_log_div hr0]; congr 1; push_cast; ring
  rw [e1, e2, ev, Polynomial.eval_eq_sum_range' (n := R.PP.natDegree + 1)
    (lt_of_le_of_lt (Polynomial.natDegree_map_le) (Nat.lt_succ_self _)), Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Polynomial.coeff_map]
  simp only [Pi.evalRingHom_apply]
  ring

/-- **Every element of the Nilsson ring has ray data.** -/
theorem exists_rayData (hray : RayFree S τ) (hτ : 0 < τ) (h0S : (0 : ℂ) ∈ S) (w : NRτ) :
    ∃ R Φ, RayData (w : O S (τ : ℂ)) R Φ := by
  obtain ⟨c, -, hN⟩ := w.2.1 0 h0S
  set t₁ : ℝ := min τ (Real.exp c) / 2 with ht₁
  have hm : 0 < min τ (Real.exp c) := lt_min hτ (Real.exp_pos c)
  have h1 : 0 < t₁ := by positivity
  have h2 : t₁ ≤ τ := by have := min_le_left τ (Real.exp c); linarith
  have h3 : t₁ < Real.exp c := by have := min_le_right τ (Real.exp c); linarith
  have hlog : Real.log t₁ < c := (Real.log_lt_iff_lt_exp h1).2 h3
  have hw₀ : ((Real.log t₁ : ℝ) : ℂ).re < c := by simpa using hlog
  have hend : chartAt 0 ((Real.log t₁ : ℝ) : ℂ) = (t₁ : ℂ) := by
    simp [chartAt, ← ofReal_exp, Real.exp_log h1]
  let δ : Path (τ : ℂ) (chartAt 0 ((Real.log t₁ : ℝ) : ℂ)) := (raySeg τ t₁).cast rfl hend
  have hδ : ∀ s, δ s ∉ S := fun s => raySeg_avoid hray h1 h2 s
  obtain ⟨F₀, hF₀, hF₀0⟩ := exists_segCont hray h1 h2 (w : O S (τ : ℂ))
  obtain ⟨u, hun, hua, hue⟩ := hN _ hw₀ δ hδ F₀ hF₀ hF₀0
  have hΦan : AnalyticOnNhd ℂ (fun z => u (log z)) (slitDisc (Real.exp c)) := by
    intro z hz
    have hz1 : z ∈ slitPlane := hz.1
    have hz2 : ‖z‖ < Real.exp c := mem_ball_zero_iff.1 hz.2
    have hz0 : z ≠ 0 := slitPlane_ne_zero hz1
    have hre : (log z).re < c := by
      rw [log_re]
      exact (Real.log_lt_iff_lt_exp (norm_pos_iff.2 hz0)).2 hz2
    exact (hua _ hre).comp (analyticAt_clog hz1)
  have hrep1 : RayRep t₁ (w : O S (τ : ℂ)) (fun z => u (log z)) := by
    intro F hF hF0
    have e0 := hF.eventuallyEq (raySeg τ t₁).continuous hF₀ (t₀ := 0)
      (by rw [(raySeg τ t₁).source]; exact hF0.trans hF₀0.symm) 1
    rw [(raySeg τ t₁).target] at e0
    refine e0.trans ?_
    have hmem : (t₁ : ℂ) ∈ slitPlane := ofReal_mem_slitPlane.2 h1
    have htend : Tendsto log (𝓝 (t₁ : ℂ)) (𝓝 ((Real.log t₁ : ℝ) : ℂ)) := by
      have := (continuousAt_clog hmem).tendsto
      rwa [← ofReal_log h1.le] at this
    filter_upwards [htend.eventually hue, isOpen_slitPlane.mem_nhds hmem] with z hz hzs
    simp only [Function.comp_apply, chartAt, zero_add, exp_log (slitPlane_ne_zero hzs)] at hz
    exact hz
  refine ⟨t₁, fun z => u (log z), h1, hΦan.mono (fun z hz => ⟨hz.1,
    ball_subset_ball h3.le hz.2⟩), fun t ht0 htτ htR => ?_, hasExp_of_nils hun⟩
  refine RayRep.mono hray ht0 htR.le h2 (fun r hr1 hr2 => ?_) hrep1
  exact hΦan _ (ofReal_mem_slitDisc (by linarith) (by linarith))

/-- The right half of a disc. -/
theorem halfDisc_props (m : ℝ) :
    IsOpen ({z : ℂ | 0 < z.re} ∩ ball 0 m) ∧ IsPreconnected ({z : ℂ | 0 < z.re} ∩ ball 0 m) :=
  ⟨(isOpen_lt continuous_const continuous_re).inter isOpen_ball,
    ((convex_halfSpace_re_gt 0).inter (convex_ball 0 m)).isPreconnected⟩

theorem halfDisc_sub_slit {m R : ℝ} (h : m ≤ R) :
    {z : ℂ | 0 < z.re} ∩ ball 0 m ⊆ slitDisc R :=
  fun _ hz => ⟨Or.inl hz.1, ball_subset_ball h hz.2⟩

theorem ofReal_mem_halfDisc {r m : ℝ} (hr : 0 < r) (hrm : r < m) :
    (r : ℂ) ∈ {z : ℂ | 0 < z.re} ∩ ball 0 m :=
  ⟨by simp [hr], by rw [mem_ball_zero_iff, norm_real, Real.norm_of_nonneg hr.le]; exact hrm⟩

/-- **Two ray representatives agree near `0+`.** -/
theorem rayData_agree (hray : RayFree S τ) (hτ : 0 < τ) {w : O S (τ : ℂ)} {R R' : ℝ}
    {Φ Φ' : ℂ → ℂ} (h : RayData w R Φ) (h' : RayData w R' Φ') :
    ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), Φ (r : ℂ) = Φ' (r : ℂ) := by
  set m : ℝ := min R R' with hmdef
  have hm : 0 < m := lt_min h.1 h'.1
  set t₀ : ℝ := min m τ / 2 with ht0def
  have ht0 : 0 < t₀ := by have := lt_min hm hτ; rw [ht0def]; positivity
  have htm : t₀ < m := by have := min_le_left m τ; have := lt_min hm hτ; linarith
  have htτ : t₀ ≤ τ := by have := min_le_right m τ; linarith
  have hr1 := h.2.2.1 t₀ ht0 htτ (lt_of_lt_of_le htm (min_le_left _ _))
  have hr2 := h'.2.2.1 t₀ ht0 htτ (lt_of_lt_of_le htm (min_le_right _ _))
  have hloc := RayRep.unique hray ht0 htτ hr1 hr2
  obtain ⟨hDo, hDc⟩ := halfDisc_props m
  have hident : EqOn Φ Φ' ({z : ℂ | 0 < z.re} ∩ ball 0 m) :=
    (h.2.1.mono (halfDisc_sub_slit (min_le_left _ _))).eqOn_of_preconnected_of_eventuallyEq
      (h'.2.1.mono (halfDisc_sub_slit (min_le_right _ _))) hDc (ofReal_mem_halfDisc ht0 htm) hloc
  have hsmall : ∀ᶠ r in 𝓝[>] (0 : ℝ), r < m := nhdsWithin_le_nhds (Iio_mem_nhds hm)
  filter_upwards [hsmall, self_mem_nhdsWithin] with r hr (hr0 : 0 < r)
  exact hident (ofReal_mem_halfDisc hr0 hr)

/-! ### The expansion homomorphism -/

section Hom

variable (hray : RayFree S τ) (hτ : 0 < τ) (h0S : (0 : ℂ) ∈ S)

theorem rep_one_eq : rep (1 : O S (τ : ℂ)) =ᶠ[𝓝 (τ : ℂ)] fun _ => (1 : ℂ) :=
  Germ.coe_eq.1 ((rep_coe (1 : O S (τ : ℂ))).trans Germ.coe_one.symm)

theorem eq_zero_of_rep {w : O S (τ : ℂ)} (h : rep w =ᶠ[𝓝 (τ : ℂ)] fun _ => (0 : ℂ)) : w = 0 :=
  Subtype.ext ((rep_coe w).symm.trans ((Germ.coe_eq.2 h).trans Germ.coe_zero))

include hray hτ in
theorem RayData.add {w w' : O S (τ : ℂ)} {R R' : ℝ} {Φ Φ' : ℂ → ℂ} (h : RayData w R Φ)
    (h' : RayData w' R' Φ') : RayData (w + w') (min R R') (Φ + Φ') :=
  ⟨lt_min h.1 h'.1, fun z hz => (h.2.1 z ⟨hz.1, ball_subset_ball (min_le_left _ _) hz.2⟩).add
      (h'.2.1 z ⟨hz.1, ball_subset_ball (min_le_right _ _) hz.2⟩),
    fun t ht0 htτ htR => RayRep.add hray ht0 htτ (h.2.2.1 t ht0 htτ (lt_of_lt_of_le htR
      (min_le_left _ _))) (h'.2.2.1 t ht0 htτ (lt_of_lt_of_le htR (min_le_right _ _))),
    h.2.2.2.add h'.2.2.2⟩

include hray hτ in
theorem RayData.mul {w w' : O S (τ : ℂ)} {R R' : ℝ} {Φ Φ' : ℂ → ℂ} (h : RayData w R Φ)
    (h' : RayData w' R' Φ') : RayData (w * w') (min R R') (Φ * Φ') :=
  ⟨lt_min h.1 h'.1, fun z hz => (h.2.1 z ⟨hz.1, ball_subset_ball (min_le_left _ _) hz.2⟩).mul
      (h'.2.1 z ⟨hz.1, ball_subset_ball (min_le_right _ _) hz.2⟩),
    fun t ht0 htτ htR => RayRep.mul hray ht0 htτ (h.2.2.1 t ht0 htτ (lt_of_lt_of_le htR
      (min_le_left _ _))) (h'.2.2.1 t ht0 htτ (lt_of_lt_of_le htR (min_le_right _ _))),
    h.2.2.2.mul h'.2.2.2⟩

include hray in
theorem rayData_one : RayData (1 : O S (τ : ℂ)) 1 (fun _ => 1) :=
  ⟨one_pos, fun _ _ => analyticAt_const, fun t ht0 htτ _ =>
    rayRep_of_analytic hray ht0 htτ (fun _ _ _ => analyticAt_const) rep_one_eq, HasExp.one⟩

/-- The expansion of an element of the Nilsson ring. -/
def expNRFun (w : NRτ) : HS :=
  if h : ∃ R Φ, RayData (w : O S (τ : ℂ)) R Φ then hahnG (fun r : ℝ => h.choose_spec.choose r)
  else 0

include hray hτ in
theorem expNRFun_eq {w : NRτ} {R : ℝ} {Φ : ℂ → ℂ} (h : RayData (w : O S (τ : ℂ)) R Φ) :
    expNRFun hS w = hahnG (fun r : ℝ => Φ r) := by
  have hex : ∃ R Φ, RayData (w : O S (τ : ℂ)) R Φ := ⟨R, Φ, h⟩
  rw [expNRFun, dite_eq_left hex]
  exact hahnG_congr hex.choose_spec.choose_spec.2.2.2
    (rayData_agree hray hτ hex.choose_spec.choose_spec h)

include hray hτ h0S in
/-- **The expansion homomorphism** `NR → HS`. -/
def expNR : NRτ →+* HS where
  toFun := expNRFun hS
  map_one' := by
    rw [expNRFun_eq hS hray hτ (rayData_one hray)]
    exact hahnG_one
  map_mul' w w' := by
    obtain ⟨R, Φ, h⟩ := exists_rayData hS hray hτ h0S w
    obtain ⟨R', Φ', h'⟩ := exists_rayData hS hray hτ h0S w'
    rw [expNRFun_eq hS hray hτ h, expNRFun_eq hS hray hτ h',
      expNRFun_eq hS hray hτ (w := w * w') (h.mul hray hτ h')]
    exact hahnG_mul h.2.2.2 h'.2.2.2
  map_zero' := by
    have h0 : RayData ((0 : NRτ) : O S (τ : ℂ)) 1 (fun _ => 0) :=
      ⟨one_pos, fun _ _ => analyticAt_const, fun t ht0 htτ _ =>
        rayRep_of_analytic hray ht0 htτ (fun _ _ _ => analyticAt_const)
          (Germ.coe_eq.1 ((rep_coe _).trans Germ.coe_zero.symm)),
        ⟨1, 0, 0, fun _ _ => 0, one_pos, fun _ => analyticAt_const,
          Eventually.of_forall fun r => by simp⟩⟩
    rw [expNRFun_eq hS hray hτ h0]
    have := hahnG_one
    have hz : hahnG (fun _ : ℝ => (0 : ℂ)) = hahnG (fun r : ℝ => (fun _ => (0 : ℂ)) r *
        (fun _ => (0 : ℂ)) r) := by simp
    have hE : HasExp (fun _ : ℝ => (0 : ℂ)) := h0.2.2.2
    have h2 := hahnG_add hE hE
    simp only [add_zero] at h2
    simpa using h2
  map_add' w w' := by
    obtain ⟨R, Φ, h⟩ := exists_rayData hS hray hτ h0S w
    obtain ⟨R', Φ', h'⟩ := exists_rayData hS hray hτ h0S w'
    rw [expNRFun_eq hS hray hτ h, expNRFun_eq hS hray hτ h',
      expNRFun_eq hS hray hτ (w := w + w') (h.add hray hτ h')]
    exact hahnG_add h.2.2.2 h'.2.2.2

theorem expNR_eq {w : NRτ} {R : ℝ} {Φ : ℂ → ℂ} (h : RayData (w : O S (τ : ℂ)) R Φ) :
    expNR hS hray hτ h0S w = hahnG (fun r : ℝ => Φ r) :=
  expNRFun_eq hS hray hτ h

/-- **The expansion homomorphism is injective.** -/
theorem expNR_injective : Function.Injective (expNR hS hray hτ h0S) := by
  rw [injective_iff_map_eq_zero]
  intro w hw
  obtain ⟨R, Φ, h⟩ := exists_rayData hS hray hτ h0S w
  rw [expNR_eq hS hray hτ h0S h] at hw
  have hz := eq_zero_of_hahnG h.2.2.2 hw
  -- a small base point
  obtain ⟨ε, hε, hεz⟩ : ∃ ε > 0, ∀ r : ℝ, 0 < r → r < ε → Φ r = 0 := by
    obtain ⟨U, hUo, h0U, hUs⟩ := mem_nhdsWithin.1 hz
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hUo 0 h0U
    exact ⟨ε, hε, fun r hr hrε => hUs ⟨hball (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hr]; exact hrε), hr⟩⟩
  set t : ℝ := min (min ε R) τ / 2 with htdef
  have hpos : 0 < min (min ε R) τ := lt_min (lt_min hε h.1) hτ
  have ht0 : 0 < t := by rw [htdef]; positivity
  have htε : t < ε := by have := min_le_left (min ε R) τ; have := min_le_left ε R; linarith
  have htR : t < R := by have := min_le_left (min ε R) τ; have := min_le_right ε R; linarith
  have htτ : t ≤ τ := by have := min_le_right (min ε R) τ; linarith
  -- `Φ` vanishes near `t`
  have hΦt : Φ =ᶠ[𝓝 (t : ℂ)] fun _ => 0 := by
    have han : AnalyticAt ℂ Φ t := h.2.1 _ (ofReal_mem_slitDisc ht0 htR)
    have hfreq : ∃ᶠ z in 𝓝[≠] (t : ℂ), Φ z = 0 := by
      have hreal : ∀ᶠ r : ℝ in 𝓝[≠] t, Φ r = 0 := by
        have hI : Ioo 0 ε ∈ 𝓝 t := Ioo_mem_nhds ht0 htε
        filter_upwards [nhdsWithin_le_nhds hI] with r hr
        exact hεz r hr.1 hr.2
      have htend : Tendsto (fun r : ℝ => (r : ℂ)) (𝓝[≠] t) (𝓝[≠] (t : ℂ)) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          ((continuous_ofReal.tendsto t).mono_left nhdsWithin_le_nhds) ?_
        filter_upwards [self_mem_nhdsWithin] with r hr
        exact fun h' => hr (ofReal_injective h')
      exact htend.frequently hreal.frequently
    exact (han.frequently_zero_iff_eventually_zero).1 hfreq
  -- go back up the ray
  have hrep := h.2.2.1 t ht0 htτ htR
  obtain ⟨F, hF, hF0⟩ := exists_segCont hray ht0 htτ (w : O S (τ : ℂ))
  have h1 := (hrep F hF hF0).trans hΦt
  have hc0 : IsContinuation (raySeg τ t) (fun _ => fun _ => (0 : ℂ)) :=
    isContinuation_const fun _ => analyticAt_const
  have hback := hF.eventuallyEq (raySeg τ t).continuous hc0 (t₀ := 1)
    (by rw [(raySeg τ t).target]; exact h1) 0
  rw [(raySeg τ t).source] at hback
  have hw0 := eq_zero_of_rep (hF0.symm.trans hback)
  exact Subtype.ext hw0

/-- **The expansion homomorphism on the function field.** -/
def expFN : FNτ →+* HS := IsFractionRing.lift (expNR_injective hS hray hτ h0S)

theorem expFN_algebraMap (w : NRτ) :
    expFN hS hray hτ h0S (algebraMap NRτ FNτ w) = expNR hS hray hτ h0S w :=
  IsFractionRing.lift_algebraMap _ _

end Hom

end SemialgMoments.ThmE.Analytic
