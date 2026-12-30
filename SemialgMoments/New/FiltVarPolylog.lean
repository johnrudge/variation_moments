module

public import SemialgMoments.Monodromy.Continuation
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Filtered variation, the sharp test: the variation of `Li_d` about `t = 1`

Advice note of 20 December, §3 ("Lower bound").  Everything here is unconditional.

* `polyG d t = Σ_{m ≥ 0} t^m/(m+1)^d`: the generating function of the moments `1/(m+1)^d`, and
  `polyLi d t = t · polyG d t = Li_d(t)`, on the unit disc.
* `Lf j`: `Li_{j+1}` on the universal cover of the punctured disc `0 < |1 - t| < 1`, in the
  coordinate `z = log(1 - t)`, `Re z < 0`.  It is built by integrating
  `L_{d}' = -L_{d-1} e^z/(1 - e^z)` on the half-plane (`exists_primitive_LHP`).
* `Lf_variation`: `L_d(z + 2πi) - L_d(z) = -2πi (log(1 - e^z))^{d-1}/(d-1)!`, **exactly**.  The
  constant of integration is fixed by letting `Re z → -∞` (the circuit shrinks to `t = 1`),
  using a polynomial growth bound for `L_{d-1}` on a vertical strip.
* `polyLi_continuation`, `polyG_continuation`: *every* analytic continuation (in the sense of
  `Monodromy.IsContinuation`) of `Li_d`, resp. of `G = π^k Li_d(t)/t`, along the positive circuit
  `s ↦ 1 - r e^{2πis}` (`0 < r < 1`, based at `1 - r ∈ (0,1)`) ends with the germ

  `Li_d(t) - 2πi (log t)^{d-1}/(d-1)!`, resp. `G(t) - 2πi π^k (log t)^{d-1}/((d-1)! t)`.
-/

@[expose] public section
noncomputable section

namespace SemialgMoments.FiltVar

open Complex Filter Topology Set Metric

/-! ## Primitives on the left half-plane -/

/-- The open left half-plane. -/
def LHP : Set ℂ := {z | z.re < 0}

theorem isOpen_LHP : IsOpen LHP := isOpen_lt continuous_re continuous_const

theorem convex_LHP : Convex ℝ LHP := convex_halfSpace_re_lt 0

theorem ball_subset_LHP (R : ℝ) : ball (-(R : ℂ)) R ⊆ LHP := by
  intro z hz
  rw [mem_ball, dist_eq_norm] at hz
  have h1 : |(z - -(R : ℂ)).re| ≤ ‖z - -(R : ℂ)‖ := abs_re_le_norm _
  have h2 : (z - -(R : ℂ)).re = z.re + R := by simp
  rw [h2] at h1
  show z.re < 0
  linarith [(abs_lt.1 (h1.trans_lt hz)).2]

/-- A radius `R ≥ 1` with `z ∈ B(-R, R)`. -/
def lhpRad (z : ℂ) : ℝ := normSq z / (-2 * z.re) + 1

theorem one_le_lhpRad {z : ℂ} (hz : z ∈ LHP) : 1 ≤ lhpRad z := by
  have hz' : z.re < 0 := hz
  have : 0 ≤ normSq z / (-2 * z.re) := div_nonneg (normSq_nonneg z) (by linarith)
  unfold lhpRad
  linarith

theorem mem_ball_lhpRad {z : ℂ} (hz : z ∈ LHP) : z ∈ ball (-(lhpRad z : ℂ)) (lhpRad z) := by
  have hz' : z.re < 0 := hz
  have hR := one_le_lhpRad hz
  rw [mem_ball, dist_eq_norm]
  refine lt_of_pow_lt_pow_left₀ 2 (by linarith) ?_
  rw [Complex.sq_norm, normSq_apply]
  have h0 : normSq z = z.re * z.re + z.im * z.im := normSq_apply z
  have hne : (-2 * z.re) ≠ 0 := by linarith
  have hkey : lhpRad z * (-2 * z.re) = normSq z + (-2 * z.re) := by
    unfold lhpRad
    rw [add_mul, div_mul_cancel₀ _ hne, one_mul]
  simp only [sub_neg_eq_add, add_re, ofReal_re, add_im, ofReal_im, add_zero]
  nlinarith

theorem neg_one_mem_ball {R : ℝ} (hR : 1 ≤ R) : (-1 : ℂ) ∈ ball (-(R : ℂ)) R := by
  rw [mem_ball, dist_eq_norm]
  have : (-1 : ℂ) - -(R : ℂ) = ((R - 1 : ℝ) : ℂ) := by push_cast; ring
  rw [this, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  linarith

/-- **Holomorphic functions on the left half-plane have primitives**, with prescribed value at
`-1`.  (Mathlib has this for discs; the half-plane is an increasing union of discs.) -/
theorem exists_primitive_LHP {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f LHP) (c : ℂ) :
    ∃ g : ℂ → ℂ, g (-1) = c ∧ ∀ z ∈ LHP, HasDerivAt g (f z) z := by
  have hex : ∀ R : ℝ, ∃ g : ℂ → ℂ, g (-1) = c ∧
      ∀ z ∈ ball (-(R : ℂ)) R, HasDerivAt g (f z) z := fun R =>
    ((hf.mono (ball_subset_LHP R)).isExactOn_ball).with_val_at (-1) c
  choose g hg1 hgd using hex
  have key : ∀ R R' : ℝ, 1 ≤ R → R ≤ R' → ∀ w ∈ ball (-(R : ℂ)) R, g R w = g R' w := by
    intro R R' h1 hRR'
    have hsub : ball (-(R : ℂ)) R ⊆ ball (-(R' : ℂ)) R' := by
      refine ball_subset_ball' ?_
      have : dist (-(R : ℂ)) (-(R' : ℂ)) = R' - R := by
        rw [dist_eq_norm]
        have : -(R : ℂ) - -(R' : ℂ) = ((R' - R : ℝ) : ℂ) := by push_cast; ring
        rw [this, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      rw [this]
      linarith
    exact IsOpen.eqOn_of_deriv_eq isOpen_ball (convex_ball _ _).isPreconnected
      (fun z hz => (hgd R z hz).differentiableAt.differentiableWithinAt)
      (fun z hz => (hgd R' z (hsub hz)).differentiableAt.differentiableWithinAt)
      (fun z hz => by rw [(hgd R z hz).deriv, (hgd R' z (hsub hz)).deriv])
      (neg_one_mem_ball h1) (by rw [hg1, hg1])
  refine ⟨fun z => g (lhpRad z) z, hg1 _, fun z hz => ?_⟩
  have hev : (fun w => g (lhpRad w) w) =ᶠ[𝓝 z] g (lhpRad z) := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_lhpRad hz), isOpen_LHP.mem_nhds hz]
      with w hw hwL
    rcases le_total (lhpRad w) (lhpRad z) with h | h
    · exact key _ _ (one_le_lhpRad hwL) h w (mem_ball_lhpRad hwL)
    · exact (key _ _ (one_le_lhpRad hz) h w hw).symm
  exact (hgd _ z (mem_ball_lhpRad hz)).congr_of_eventuallyEq hev

/-! ## The polylogarithm series on the unit disc -/

/-- `G_d(t) = Σ_{m ≥ 0} t^m/(m+1)^d`: the generating function of the moments `1/(m+1)^d`. -/
def polyG (d : ℕ) (t : ℂ) : ℂ := ∑' m : ℕ, t ^ m / ((m : ℂ) + 1) ^ d

/-- `Li_d(t) = Σ_{m ≥ 0} t^{m+1}/(m+1)^d`. -/
def polyLi (d : ℕ) (t : ℂ) : ℂ := ∑' m : ℕ, t ^ (m + 1) / ((m : ℂ) + 1) ^ d

theorem one_le_norm_succ_pow (m d : ℕ) : 1 ≤ ‖((m : ℂ) + 1) ^ d‖ := by
  have h : (m : ℂ) + 1 = ((m + 1 : ℕ) : ℂ) := by push_cast; ring
  rw [norm_pow, h, Complex.norm_natCast]
  exact one_le_pow₀ (by exact_mod_cast Nat.succ_pos m)

theorem norm_term_le (m d : ℕ) (t : ℂ) : ‖t ^ m / ((m : ℂ) + 1) ^ d‖ ≤ ‖t‖ ^ m := by
  rw [norm_div, norm_pow]
  exact div_le_self (pow_nonneg (norm_nonneg t) m) (one_le_norm_succ_pow m d)

theorem summable_polyG (d : ℕ) {t : ℂ} (ht : ‖t‖ < 1) :
    Summable (fun m : ℕ => t ^ m / ((m : ℂ) + 1) ^ d) :=
  Summable.of_norm_bounded (summable_geometric_of_lt_one (norm_nonneg t) ht)
    (fun m => norm_term_le m d t)

theorem polyLi_eq (d : ℕ) (t : ℂ) : polyLi d t = t * polyG d t := by
  rw [polyLi, polyG, ← tsum_mul_left]
  exact tsum_congr fun m => by rw [pow_succ]; ring

theorem polyLi_one {t : ℂ} (ht : ‖t‖ < 1) : polyLi 1 t = -Complex.log (1 - t) := by
  rw [polyLi, ← (hasSum_taylorSeries_neg_log' ht).tsum_eq]
  exact tsum_congr fun m => by rw [pow_one]

/-- `Li_{d+1}' = G_d = Li_d/t`. -/
theorem hasDerivAt_polyLi (d : ℕ) {t : ℂ} (ht : ‖t‖ < 1) :
    HasDerivAt (polyLi (d + 1)) (polyG d t) t := by
  obtain ⟨ρ, hρ1, hρ2⟩ := exists_between ht
  have hρ0 : 0 ≤ ρ := (norm_nonneg t).trans hρ1.le
  refine hasDerivAt_tsum_of_isPreconnected (u := fun n : ℕ => ρ ^ n) (t := ball (0 : ℂ) ρ)
    (g := fun (n : ℕ) (y : ℂ) => y ^ (n + 1) / ((n : ℂ) + 1) ^ (d + 1))
    (g' := fun (n : ℕ) (y : ℂ) => y ^ n / ((n : ℂ) + 1) ^ d) (y₀ := 0)
    (summable_geometric_of_lt_one hρ0 hρ2) isOpen_ball (convex_ball _ _).isPreconnected
    (fun n y _ => ?_) (fun n y hy => ?_) (mem_ball_self (lt_of_le_of_lt (norm_nonneg t) hρ1))
    (by simp) (by simpa using hρ1)
  · have hc : (n : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero n
    have h := (hasDerivAt_pow (n + 1) y).div_const (((n : ℂ) + 1) ^ (d + 1))
    convert h using 1
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, pow_succ]
    field_simp
  · refine (norm_term_le n d y).trans (pow_le_pow_left₀ (norm_nonneg y) ?_ n)
    exact (mem_ball_zero_iff.1 hy).le

/-! ## `Li_d` on the universal cover of the punctured disc at `t = 1` -/

/-- The kernel `e^z/(1 - e^z)`: with `t = 1 - e^z`, `dt/t = -kern z dz`. -/
def kern (z : ℂ) : ℂ := exp z / (1 - exp z)

theorem norm_exp_lt_one {z : ℂ} (hz : z ∈ LHP) : ‖exp z‖ < 1 := by
  rw [norm_exp]
  exact Real.exp_lt_one_iff.2 hz

theorem one_sub_exp_ne_zero {z : ℂ} (hz : z ∈ LHP) : 1 - exp z ≠ 0 := fun h => by
  have h1 : exp z = 1 := (sub_eq_zero.1 h).symm
  have h2 := norm_exp_lt_one hz
  rw [h1, norm_one] at h2
  exact lt_irrefl _ h2

theorem one_sub_exp_mem_slitPlane {z : ℂ} (hz : z ∈ LHP) : 1 - exp z ∈ slitPlane := by
  refine Or.inl ?_
  have h1 : |(exp z).re| ≤ ‖exp z‖ := abs_re_le_norm _
  have h2 := norm_exp_lt_one hz
  simp only [sub_re, one_re]
  linarith [(abs_lt.1 (h1.trans_lt h2)).2]

theorem differentiableOn_kern : DifferentiableOn ℂ kern LHP := fun _ hz =>
  (differentiableAt_exp.div ((differentiableAt_const _).sub differentiableAt_exp)
    (one_sub_exp_ne_zero hz)).differentiableWithinAt

theorem kern_add (z : ℂ) : kern (z + 2 * Real.pi * I) = kern z := by
  unfold kern
  rw [exp_add, exp_two_pi_mul_I, mul_one]

theorem add_two_pi_mem {z : ℂ} (hz : z ∈ LHP) : z + 2 * Real.pi * I ∈ LHP := by
  show (z + 2 * Real.pi * I).re < 0
  have : (z + 2 * Real.pi * I).re = z.re := by simp
  rw [this]
  exact hz

/-- A primitive on the half-plane with value `c` at `-1` (junk if `f` is not holomorphic). -/
def primLHP (f : ℂ → ℂ) (c : ℂ) : ℂ → ℂ :=
  open Classical in if h : DifferentiableOn ℂ f LHP then Classical.choose (exists_primitive_LHP h c) else fun _ => 0

theorem primLHP_spec {f : ℂ → ℂ} (h : DifferentiableOn ℂ f LHP) (c : ℂ) :
    primLHP f c (-1) = c ∧ ∀ z ∈ LHP, HasDerivAt (primLHP f c) (f z) z := by
  unfold primLHP
  rw [dite_eq_left_of_eq_true (eq_true h)]
  exact Classical.choose_spec (exists_primitive_LHP h c)

/-- `Lf j z = Li_{j+1}(1 - e^z)`, continued to the whole half-plane `Re z < 0`. -/
def Lf : ℕ → ℂ → ℂ
  | 0 => fun z => -z
  | j + 1 => primLHP (fun z => -(Lf j z * kern z)) (polyLi (j + 2) (1 - exp (-1)))

theorem differentiableOn_Lf : ∀ j : ℕ, DifferentiableOn ℂ (Lf j) LHP
  | 0 => differentiable_neg.differentiableOn
  | j + 1 => fun z hz =>
    ((primLHP_spec (((differentiableOn_Lf j).mul differentiableOn_kern).neg) _).2 z
      hz).differentiableAt.differentiableWithinAt

theorem hasDerivAt_Lf (j : ℕ) {z : ℂ} (hz : z ∈ LHP) :
    HasDerivAt (Lf (j + 1)) (-(Lf j z * kern z)) z :=
  (primLHP_spec (((differentiableOn_Lf j).mul differentiableOn_kern).neg) _).2 z hz

theorem Lf_neg_one (j : ℕ) : Lf (j + 1) (-1) = polyLi (j + 2) (1 - exp (-1)) :=
  (primLHP_spec (((differentiableOn_Lf j).mul differentiableOn_kern).neg) _).1

/-! ### Identification with the series near the negative real axis -/

/-- A convex neighbourhood of the negative real axis in the `z`-plane. -/
def Wset : Set ℂ := {z | z.re < 0 ∧ |z.im| < 1}

theorem Wset_subset : Wset ⊆ LHP := fun _ hz => hz.1

theorem isOpen_Wset : IsOpen Wset :=
  (isOpen_lt continuous_re continuous_const).inter
    (isOpen_lt (continuous_abs.comp continuous_im) continuous_const)

theorem convex_Wset : Convex ℝ Wset := by
  have h : Wset = {z : ℂ | z.re < 0} ∩ ({z : ℂ | -1 < z.im} ∩ {z : ℂ | z.im < 1}) := by
    ext z
    simp only [Wset, mem_ofPred_eq, mem_inter_iff, abs_lt]
  rw [h]
  exact (convex_halfSpace_re_lt 0).inter ((convex_halfSpace_im_gt _).inter (convex_halfSpace_im_lt _))

theorem neg_one_mem_Wset : (-1 : ℂ) ∈ Wset := by
  constructor <;> simp

theorem norm_one_sub_exp_lt {z : ℂ} (hz : z ∈ Wset) : ‖1 - exp z‖ < 1 := by
  obtain ⟨hre, him⟩ := hz
  have hq0 : 0 < Real.exp z.re := Real.exp_pos _
  have hq1 : Real.exp z.re < 1 := Real.exp_lt_one_iff.2 hre
  have hc : 1 / 2 < Real.cos z.im := by
    have h1 := Real.one_sub_sq_div_two_le_cos (x := z.im)
    have h2 : z.im ^ 2 < 1 := by
      have := abs_lt.1 him
      nlinarith
    linarith
  have hs := Real.sin_sq_add_cos_sq z.im
  refine lt_of_pow_lt_pow_left₀ 2 zero_le_one ?_
  rw [Complex.sq_norm, normSq_apply]
  simp only [sub_re, one_re, exp_re, sub_im, one_im, exp_im, zero_sub]
  nlinarith [mul_pos hq0 (mul_pos hq0 hq0)]

theorem Lf_eq_polyLi : ∀ j : ℕ, ∀ z ∈ Wset, Lf j z = polyLi (j + 1) (1 - exp z)
  | 0 => fun z hz => by
    rw [polyLi_one (norm_one_sub_exp_lt hz), sub_sub_cancel, log_exp, Lf]
    · linarith [(abs_lt.1 hz.2).1, Real.pi_gt_three]
    · linarith [(abs_lt.1 hz.2).2, Real.pi_gt_three]
  | j + 1 => by
    have hd : ∀ z ∈ Wset, HasDerivAt (fun z => polyLi (j + 2) (1 - exp z))
        (-(Lf j z * kern z)) z := by
      intro z hz
      have h1 := (hasDerivAt_polyLi (j + 1) (norm_one_sub_exp_lt hz)).comp z
        ((hasDerivAt_exp z).const_sub 1)
      have hne := one_sub_exp_ne_zero (Wset_subset hz)
      have e : polyG (j + 1) (1 - exp z) * -exp z = -(Lf j z * kern z) := by
        rw [Lf_eq_polyLi j z hz, polyLi_eq, kern]
        field_simp
      rw [← e]
      exact h1
    exact IsOpen.eqOn_of_deriv_eq isOpen_Wset convex_Wset.isPreconnected
      (fun z hz => (hasDerivAt_Lf j (Wset_subset hz)).differentiableAt.differentiableWithinAt)
      (fun z hz => (hd z hz).differentiableAt.differentiableWithinAt)
      (fun z hz => by rw [(hasDerivAt_Lf j (Wset_subset hz)).deriv, (hd z hz).deriv])
      neg_one_mem_Wset (Lf_neg_one j)

/-! ### Polynomial growth on a vertical strip -/

/-- The strip `Re z ≤ -1`, `0 ≤ Im z ≤ 2π`. -/
def Strip : Set ℂ := {z | z.re ≤ -1 ∧ 0 ≤ z.im ∧ z.im ≤ 2 * Real.pi}

theorem Strip_subset : Strip ⊆ LHP := fun z hz => by
  show z.re < 0
  linarith [hz.1]

theorem convex_Strip : Convex ℝ Strip := by
  have h : Strip = {z : ℂ | z.re ≤ -1} ∩ ({z : ℂ | 0 ≤ z.im} ∩ {z : ℂ | z.im ≤ 2 * Real.pi}) := by
    ext z
    simp only [Strip, mem_ofPred_eq, mem_inter_iff]
  rw [h]
  exact (convex_halfSpace_re_le _).inter ((convex_halfSpace_im_ge _).inter (convex_halfSpace_im_le _))

theorem exp_neg_one_lt_half : Real.exp (-1) < 1 / 2 := by
  have h := Real.add_one_lt_exp (x := 1) one_ne_zero
  rw [Real.exp_neg, inv_eq_one_div]
  exact one_div_lt_one_div_of_lt (by norm_num) (by linarith)

theorem norm_kern_le {z : ℂ} (hz : z.re ≤ -1) : ‖kern z‖ ≤ 2 * Real.exp z.re := by
  have hq : Real.exp z.re ≤ Real.exp (-1) := Real.exp_le_exp.2 hz
  have hq0 : 0 < Real.exp z.re := Real.exp_pos _
  have h1 : 1 / 2 ≤ ‖1 - exp z‖ := by
    have := norm_sub_norm_le (1 : ℂ) (exp z)
    rw [norm_one, norm_exp] at this
    linarith [exp_neg_one_lt_half]
  rw [kern, norm_div, norm_exp, div_le_iff₀ (by linarith)]
  nlinarith

theorem Lf_growth : ∀ j : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ Strip, ‖Lf j z‖ ≤ C * (1 + ‖z‖) ^ (j + 1)
  | 0 => ⟨1, zero_le_one, fun z _ => by
      rw [Lf, norm_neg, one_mul, zero_add, pow_one]
      linarith [norm_nonneg z]⟩
  | j + 1 => by
    obtain ⟨C, hC, hb⟩ := Lf_growth j
    refine ⟨‖Lf (j + 1) (-1)‖ + C, by positivity, fun z hz => ?_⟩
    have hz1 : 1 ≤ ‖z‖ := by
      have := abs_re_le_norm z
      have h2 : 1 ≤ |z.re| := by rw [abs_of_neg (by linarith [hz.1])]; linarith [hz.1]
      linarith
    have hconv : Convex ℝ (Strip ∩ closedBall (0 : ℂ) ‖z‖) :=
      convex_Strip.inter (convex_closedBall _ _)
    have hm1 : (-1 : ℂ) ∈ Strip ∩ closedBall (0 : ℂ) ‖z‖ := by
      refine ⟨⟨by simp, by simp, by simpa using Real.pi_pos.le⟩, ?_⟩
      simpa using hz1
    have hzm : z ∈ Strip ∩ closedBall (0 : ℂ) ‖z‖ := ⟨hz, by simp⟩
    have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := Lf (j + 1)) (f' := fun ζ => -(Lf j ζ * kern ζ)) (C := C * (1 + ‖z‖) ^ (j + 1))
      (fun ζ hζ => (hasDerivAt_Lf j (Strip_subset hζ.1)).hasDerivWithinAt)
      (fun ζ hζ => by
        have hn : ‖ζ‖ ≤ ‖z‖ := by simpa using hζ.2
        have hk : ‖kern ζ‖ ≤ 1 := by
          have := norm_kern_le hζ.1.1
          have h3 : Real.exp ζ.re ≤ Real.exp (-1) := Real.exp_le_exp.2 hζ.1.1
          linarith [exp_neg_one_lt_half]
        rw [norm_neg, norm_mul]
        calc ‖Lf j ζ‖ * ‖kern ζ‖ ≤ (C * (1 + ‖ζ‖) ^ (j + 1)) * 1 :=
              mul_le_mul (hb ζ hζ.1) hk (norm_nonneg _) (by positivity)
          _ ≤ C * (1 + ‖z‖) ^ (j + 1) := by
              rw [mul_one]
              exact mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ (by positivity) (by linarith) _) hC)
      hconv hm1 hzm
    have h4 : ‖z - (-1 : ℂ)‖ ≤ 1 + ‖z‖ := by
      have := norm_sub_le z (-1 : ℂ)
      rw [norm_neg, norm_one] at this
      linarith
    have h5 : (1 : ℝ) ≤ (1 + ‖z‖) ^ (j + 1 + 1) := one_le_pow₀ (by linarith)
    have h6 : ‖Lf (j + 1) z‖ ≤ ‖Lf (j + 1) (-1)‖ + ‖Lf (j + 1) z - Lf (j + 1) (-1)‖ := by
      have := norm_add_le (Lf (j + 1) (-1)) (Lf (j + 1) z - Lf (j + 1) (-1))
      rwa [add_sub_cancel] at this
    have h7 : C * (1 + ‖z‖) ^ (j + 1) * ‖z - (-1 : ℂ)‖ ≤ C * (1 + ‖z‖) ^ (j + 1 + 1) := by
      rw [pow_succ (1 + ‖z‖) (j + 1), ← mul_assoc]
      exact mul_le_mul_of_nonneg_left h4 (by positivity)
    have h8 : ‖Lf (j + 1) (-1)‖ ≤ ‖Lf (j + 1) (-1)‖ * (1 + ‖z‖) ^ (j + 1 + 1) :=
      le_mul_of_one_le_right (norm_nonneg _) h5
    rw [add_mul]
    linarith

/-! ### The variation -/

theorem tendsto_poly_mul_exp_atBot (n : ℕ) :
    Tendsto (fun x : ℝ => (8 + |x|) ^ n * Real.exp x) atBot (𝓝 0) := by
  have h1 : Tendsto (fun y : ℝ => 2 ^ n * (y ^ n * Real.exp (-y))) atTop (𝓝 0) := by
    simpa using (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n).const_mul ((2 : ℝ) ^ n)
  have h2 : Tendsto (fun y : ℝ => (8 + |y|) ^ n * Real.exp (-y)) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun y => by positivity) ?_ h1
    filter_upwards [eventually_ge_atTop (8 : ℝ)] with y hy
    have hy0 : 0 ≤ y := by linarith
    rw [abs_of_nonneg hy0, ← mul_assoc, ← mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith) (by linarith) n)
      (Real.exp_pos _).le
  have h3 := h2.comp tendsto_neg_atBot_atTop
  refine h3.congr fun x => ?_
  simp [Function.comp]

/-- The variation of `L_{j+2}` over a period tends to `0` at `-∞`: the circuit shrinks to
`t = 1`. -/
theorem tendsto_Lf_period (j : ℕ) :
    Tendsto (fun x : ℝ => Lf (j + 1) ((x : ℂ) + 2 * Real.pi * I) - Lf (j + 1) (x : ℂ)) atBot
      (𝓝 0) := by
  obtain ⟨C, hC, hb⟩ := Lf_growth j
  have hlim : Tendsto (fun x : ℝ => (C * 14) * ((8 + |x|) ^ (j + 1) * Real.exp x)) atBot (𝓝 0) := by
    simpa using (tendsto_poly_mul_exp_atBot (j + 1)).const_mul (C * 14)
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [eventually_le_atBot (-1 : ℝ)] with x hx
  have hpi := Real.pi_pos
  have hpi2 := Real.pi_lt_d2
  set s : Set ℂ := (Strip ∩ {ζ : ℂ | ζ.re ≤ x}) ∩ closedBall (0 : ℂ) (|x| + 2 * Real.pi)
  have hconv : Convex ℝ s :=
    (convex_Strip.inter (convex_halfSpace_re_le _)).inter (convex_closedBall _ _)
  have hx1 : (x : ℂ) ∈ s := by
    refine ⟨⟨⟨by simpa using hx, by simp, by simpa using hpi.le⟩, by simp⟩, ?_⟩
    rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs]
    linarith
  have hx2 : (x : ℂ) + 2 * Real.pi * I ∈ s := by
    refine ⟨⟨⟨by simpa using hx, by simp [hpi.le], by simp⟩, by simp⟩, ?_⟩
    rw [mem_closedBall_zero_iff]
    refine (norm_add_le _ _).trans ?_
    rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, norm_mul, norm_I, Complex.norm_real,
      Real.norm_of_nonneg hpi.le]
    simp
  have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := Lf (j + 1)) (f' := fun ζ => -(Lf j ζ * kern ζ))
    (C := C * (8 + |x|) ^ (j + 1) * (2 * Real.exp x))
    (fun ζ hζ => (hasDerivAt_Lf j (Strip_subset hζ.1.1)).hasDerivWithinAt)
    (fun ζ hζ => by
      have hn : ‖ζ‖ ≤ |x| + 2 * Real.pi := by simpa using hζ.2
      have hk : ‖kern ζ‖ ≤ 2 * Real.exp x :=
        (norm_kern_le hζ.1.1.1).trans
          (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hζ.1.2) zero_le_two)
      rw [norm_neg, norm_mul]
      refine mul_le_mul ((hb ζ hζ.1.1).trans ?_) hk (norm_nonneg _) (by positivity)
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) (by linarith) _) hC)
    hconv hx1 hx2
  refine hmv.trans ?_
  have hn2 : ‖(x : ℂ) + 2 * Real.pi * I - (x : ℂ)‖ ≤ 7 := by
    rw [add_sub_cancel_left, norm_mul, norm_mul, norm_I, Complex.norm_real,
      Real.norm_of_nonneg hpi.le]
    simp only [Complex.norm_ofNat, mul_one]
    linarith
  have hA : 0 ≤ C * (8 + |x|) ^ (j + 1) * (2 * Real.exp x) := by positivity
  calc C * (8 + |x|) ^ (j + 1) * (2 * Real.exp x) * ‖(x : ℂ) + 2 * Real.pi * I - (x : ℂ)‖
      ≤ C * (8 + |x|) ^ (j + 1) * (2 * Real.exp x) * 7 := mul_le_mul_of_nonneg_left hn2 hA
    _ = C * 14 * ((8 + |x|) ^ (j + 1) * Real.exp x) := by ring

theorem tendsto_log_one_sub_exp_atBot :
    Tendsto (fun x : ℝ => Complex.log (1 - exp (x : ℂ))) atBot (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ => (1 : ℂ) - exp (x : ℂ)) atBot (𝓝 1) := by
    have h : Tendsto (fun x : ℝ => ((Real.exp x : ℝ) : ℂ)) atBot (𝓝 ((0 : ℝ) : ℂ)) :=
      (Complex.continuous_ofReal.tendsto 0).comp Real.tendsto_exp_atBot
    have h' := (tendsto_const_nhds (x := (1 : ℂ))).sub h
    simp only [ofReal_zero, sub_zero] at h'
    refine h'.congr fun x => ?_
    rw [ofReal_exp]
  have h2 : ContinuousAt Complex.log 1 := continuousAt_clog (by simp)
  have h3 := h2.tendsto.comp h1
  rwa [Complex.log_one] at h3

/-- **The variation of `Li_d` on the universal cover, exactly.**
`L_d(z + 2πi) - L_d(z) = -2πi (log(1 - e^z))^{d-1}/(d-1)!` for `Re z < 0` (`d = j + 1`). -/
theorem Lf_variation : ∀ j : ℕ, ∀ z ∈ LHP,
    Lf j (z + 2 * Real.pi * I) - Lf j z
      = -(2 * Real.pi * I) * Complex.log (1 - exp z) ^ j / (j.factorial : ℂ)
  | 0 => fun z _ => by
    simp only [Lf, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one]
    ring
  | j + 1 => by
    set D : ℂ → ℂ := fun z => Lf (j + 1) (z + 2 * Real.pi * I) - Lf (j + 1) z
      - -(2 * Real.pi * I) * Complex.log (1 - exp z) ^ (j + 1) / ((j + 1).factorial : ℂ) with hD
    have hfac : ((j + 1).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
    have hfac' : (j.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
    have hderiv : ∀ z ∈ LHP, HasDerivAt D 0 z := by
      intro z hz
      have h1 : HasDerivAt (fun z => Lf (j + 1) (z + 2 * Real.pi * I))
          (-(Lf j (z + 2 * Real.pi * I) * kern z)) z := by
        have := (hasDerivAt_Lf j (add_two_pi_mem hz)).comp_add_const z (2 * Real.pi * I)
        rwa [kern_add] at this
      have h2 := hasDerivAt_Lf j hz
      have h3 : HasDerivAt (fun z => Complex.log (1 - exp z)) (-exp z / (1 - exp z)) z :=
        HasDerivAt.clog ((hasDerivAt_exp z).const_sub 1) (one_sub_exp_mem_slitPlane hz)
      have h4 := ((h3.pow (j + 1)).const_mul (-(2 * Real.pi * I))).div_const
        ((j + 1).factorial : ℂ)
      have h5 := (h1.sub h2).sub h4
      have hne := one_sub_exp_ne_zero hz
      have e : -(Lf j (z + 2 * Real.pi * I) * kern z) - -(Lf j z * kern z)
          - -(2 * Real.pi * I) * (((j + 1 : ℕ) : ℂ) * Complex.log (1 - exp z) ^ (j + 1 - 1)
            * (-exp z / (1 - exp z))) / ((j + 1).factorial : ℂ) = 0 := by
        have hv := Lf_variation j z hz
        have hLz : Lf j (z + 2 * Real.pi * I)
            = Lf j z + -(2 * Real.pi * I) * Complex.log (1 - exp z) ^ j / (j.factorial : ℂ) := by
          rw [← hv]; ring
        rw [hLz, Nat.add_sub_cancel, Nat.factorial_succ, kern]
        push_cast
        have hj : (j : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero j
        field_simp
        ring
      rw [e] at h5
      exact h5
    have hdiff : DifferentiableOn ℂ D LHP := fun z hz =>
      (hderiv z hz).differentiableAt.differentiableWithinAt
    have hconst : ∀ z ∈ LHP, ∀ x : ℝ, x < 0 → D z = D (x : ℂ) := fun z hz x hx =>
      isOpen_LHP.is_const_of_deriv_eq_zero convex_LHP.isPreconnected hdiff
        (fun w hw => (hderiv w hw).deriv) hz (show ((x : ℂ)).re < 0 by simpa using hx)
    have hlim : Tendsto (fun x : ℝ => D (x : ℂ)) atBot (𝓝 0) := by
      have h1 := tendsto_Lf_period j
      have h2 := ((tendsto_log_one_sub_exp_atBot.pow (j + 1)).const_mul
        (-(2 * Real.pi * I))).div_const ((j + 1).factorial : ℂ)
      have h3 := h1.sub h2
      simpa [hD] using h3
    intro z hz
    have hev : (fun x : ℝ => D (x : ℂ)) =ᶠ[atBot] fun _ => D z := by
      filter_upwards [eventually_lt_atBot (0 : ℝ)] with x hx
      exact (hconst z hz x hx).symm
    have hz0 : D z = 0 := tendsto_nhds_unique (tendsto_const_nhds.congr' hev.symm) hlim
    have := hz0
    simp only [hD] at this
    exact sub_eq_zero.1 this

/-! ## The circuit about `t = 1` and the continuation -/


/-- The simple positive circuit about `1` based at `1 - r`. -/
def circ (r : ℝ) (s : unitInterval) : ℂ := 1 - r * exp (2 * Real.pi * I * ((s : ℝ) : ℂ))

theorem continuous_circ (r : ℝ) : Continuous (circ r) := by
  unfold circ
  fun_prop

theorem circ_zero (r : ℝ) : circ r 0 = 1 - r := by simp [circ]

theorem circ_one (r : ℝ) : circ r 1 = 1 - r := by simp [circ, exp_two_pi_mul_I]

theorem one_sub_circ (r : ℝ) (s : unitInterval) :
    1 - circ r s = r * exp (2 * Real.pi * I * ((s : ℝ) : ℂ)) := by simp [circ]

theorem one_sub_circ_ne_zero {r : ℝ} (hr : 0 < r) (s : unitInterval) : 1 - circ r s ≠ 0 := by
  rw [one_sub_circ]
  exact mul_ne_zero (by exact_mod_cast hr.ne') (exp_ne_zero _)

theorem circ_ne_zero {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (s : unitInterval) : circ r s ≠ 0 := by
  intro h
  have h1 : (r : ℂ) * exp (2 * Real.pi * I * ((s : ℝ) : ℂ)) = 1 := by
    rw [← one_sub_circ, h, sub_zero]
  have h2 : ‖(r : ℂ) * exp (2 * Real.pi * I * ((s : ℝ) : ℂ))‖ = r := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le, norm_exp]
    simp
  rw [h1, norm_one] at h2
  linarith

/-- The branch of `log(1 - t)` near `circ r s` with value `log r + 2πis` there. -/
def logLift (r : ℝ) (s : unitInterval) (t : ℂ) : ℂ :=
  (Real.log r : ℂ) + 2 * Real.pi * I * ((s : ℝ) : ℂ) + Complex.log ((1 - t) / (1 - circ r s))

theorem logLift_self {r : ℝ} (hr : 0 < r) (s : unitInterval) :
    logLift r s (circ r s) = (Real.log r : ℂ) + 2 * Real.pi * I * ((s : ℝ) : ℂ) := by
  rw [logLift, div_self (one_sub_circ_ne_zero hr s), Complex.log_one, add_zero]

theorem logLift_self_mem {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (s : unitInterval) :
    logLift r s (circ r s) ∈ LHP := by
  rw [logLift_self hr0]
  show ((Real.log r : ℂ) + 2 * Real.pi * I * ((s : ℝ) : ℂ)).re < 0
  have : ((Real.log r : ℂ) + 2 * Real.pi * I * ((s : ℝ) : ℂ)).re = Real.log r := by simp
  rw [this]
  exact Real.log_neg hr0 hr1

theorem analyticAt_logLift {r : ℝ} (hr : 0 < r) (s : unitInterval) :
    AnalyticAt ℂ (logLift r s) (circ r s) := by
  unfold logLift
  refine analyticAt_const.add (AnalyticAt.clog ?_ ?_)
  · exact (analyticAt_const.sub analyticAt_id).div_const
  · rw [div_self (one_sub_circ_ne_zero hr s)]
    exact one_mem_slitPlane

/-- The local branches of `log(1 - t)` along the circuit fit together. -/
theorem logLift_locally_eq {r : ℝ} (hr : 0 < r) (s : unitInterval) :
    ∀ᶠ s' in 𝓝 s, logLift r s' =ᶠ[𝓝 (circ r s')] logLift r s := by
  have hpi := Real.pi_pos
  have hopen : IsOpen {s' : unitInterval | |(s' : ℝ) - (s : ℝ)| < 1 / 4} :=
    isOpen_lt (by fun_prop) continuous_const
  filter_upwards [hopen.mem_nhds (by simp : |(s : ℝ) - (s : ℝ)| < 1 / 4)] with s' hs'
  have hs'' := abs_lt.1 hs'
  have hne' := one_sub_circ_ne_zero hr s'
  have hne := one_sub_circ_ne_zero hr s
  have hU : IsOpen {t : ℂ | 0 < ((1 - t) / (1 - circ r s')).re} :=
    isOpen_lt continuous_const (by fun_prop)
  have hmem : circ r s' ∈ {t : ℂ | 0 < ((1 - t) / (1 - circ r s')).re} := by
    show 0 < ((1 - circ r s') / (1 - circ r s')).re
    rw [div_self hne']
    simp
  filter_upwards [hU.mem_nhds hmem] with t ht
  set u : ℂ := (1 - t) / (1 - circ r s') with hu
  set δ : ℝ := (s' : ℝ) - (s : ℝ) with hδ
  set v : ℂ := exp (2 * Real.pi * I * (δ : ℂ)) with hv
  have hu0 : u ≠ 0 := fun h => by
    have ht' : 0 < u.re := ht
    rw [h] at ht'
    simp at ht'
  have hv0 : v ≠ 0 := exp_ne_zero _
  have hlogv : Complex.log v = 2 * Real.pi * I * (δ : ℂ) := by
    refine log_exp ?_ ?_
    · have : (2 * Real.pi * I * (δ : ℂ)).im = 2 * Real.pi * δ := by simp
      rw [this]; nlinarith
    · have : (2 * Real.pi * I * (δ : ℂ)).im = 2 * Real.pi * δ := by simp
      rw [this]; nlinarith
  have hargv : v.arg = 2 * Real.pi * δ := by
    have := congrArg Complex.im hlogv
    rw [Complex.log_im] at this
    rw [this]; simp
  have hargu : |u.arg| < Real.pi / 2 := abs_arg_lt_pi_div_two_iff.2 (Or.inl ht)
  have huv : (1 - t) / (1 - circ r s) = u * v := by
    have hvv : v = (1 - circ r s') / (1 - circ r s) := by
      rw [one_sub_circ, one_sub_circ, hv, hδ]
      have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
      rw [mul_div_mul_left _ _ hr', ← Complex.exp_sub]
      congr 1
      push_cast
      ring
    rw [hvv, hu]
    field_simp
  have hlog : Complex.log (u * v) = Complex.log u + Complex.log v := by
    refine Complex.log_mul hu0 hv0 ?_
    rw [hargv]
    have := abs_lt.1 hargu
    constructor <;> nlinarith
  show logLift r s' t = logLift r s t
  unfold logLift
  rw [huv, hlog, hlogv, hδ]
  push_cast
  ring

theorem logLift_zero {r : ℝ} (hr : 0 < r) {t : ℂ} (ht : 1 - t ≠ 0) :
    logLift r 0 t = Complex.log (1 - t) := by
  have h1 : (1 - t) / (1 - circ r 0) = ((r⁻¹ : ℝ) : ℂ) * (1 - t) := by
    rw [circ_zero, sub_sub_cancel]
    push_cast
    rw [div_eq_inv_mul]
  rw [logLift, h1, log_ofReal_mul (inv_pos.2 hr) ht, Real.log_inv]
  push_cast
  simp

theorem logLift_one {r : ℝ} (hr : 0 < r) {t : ℂ} (ht : 1 - t ≠ 0) :
    logLift r 1 t = Complex.log (1 - t) + 2 * Real.pi * I := by
  have h1 : (1 - t) / (1 - circ r 1) = ((r⁻¹ : ℝ) : ℂ) * (1 - t) := by
    rw [circ_one, sub_sub_cancel]
    push_cast
    rw [div_eq_inv_mul]
  rw [logLift, h1, log_ofReal_mul (inv_pos.2 hr) ht, Real.log_inv]
  push_cast
  simp
  ring

/-- `Li_d` in the coordinate `log(1 - t)` is an analytic continuation along the circuit. -/
theorem isContinuation_Lf (j : ℕ) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    Monodromy.IsContinuation (circ r) (fun s t => Lf j (logLift r s t)) where
  analyticAt := fun s =>
    AnalyticAt.comp
      ((differentiableOn_Lf j).analyticAt (isOpen_LHP.mem_nhds (logLift_self_mem hr0 hr1 s)))
      (analyticAt_logLift hr0 s)
  locally_eq := fun s => (logLift_locally_eq hr0 s).mono fun _ h => h.fun_comp (Lf j)

/-- Near a point of `(0,1)`, `log(1 - t)` lies in `Wset` and `1 - t` is off the cut. -/
theorem eventually_log_mem {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    ∀ᶠ t in 𝓝 ((1 : ℂ) - r), Complex.log (1 - t) ∈ Wset ∧ 1 - t ∈ slitPlane := by
  have hsl : (1 : ℂ) - ((1 : ℂ) - r) ∈ slitPlane := by
    rw [sub_sub_cancel]
    exact Or.inl (by simpa using hr0)
  have hc : ContinuousAt (fun t : ℂ => Complex.log (1 - t)) ((1 : ℂ) - r) :=
    ContinuousAt.clog (by fun_prop) hsl
  have hc2 : ContinuousAt (fun t : ℂ => 1 - t) ((1 : ℂ) - r) := by fun_prop
  have hW : Complex.log (1 - ((1 : ℂ) - r)) ∈ Wset := by
    rw [sub_sub_cancel, ← Complex.ofReal_log hr0.le]
    exact ⟨by simpa using Real.log_neg hr0 hr1, by simp⟩
  exact (hc.eventually (isOpen_Wset.mem_nhds hW)).and
    (hc2.eventually (isOpen_slitPlane.mem_nhds hsl))

/-- **The variation of `Li_d` about `t = 1`.**  Every analytic continuation of `Li_d`
(`d = j + 1`) along the simple positive circuit about `1` based at `1 - r ∈ (0,1)` ends with the
germ `Li_d(t) - 2πi (log t)^{d-1}/(d-1)!`. -/
theorem polyLi_continuation (j : ℕ) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    {F : unitInterval → ℂ → ℂ} (hF : Monodromy.IsContinuation (circ r) F)
    (h0 : F 0 =ᶠ[𝓝 (circ r 0)] polyLi (j + 1)) :
    F 1 =ᶠ[𝓝 (circ r 1)] fun t =>
      polyLi (j + 1) t - 2 * Real.pi * I * Complex.log t ^ j / (j.factorial : ℂ) := by
  have hev := eventually_log_mem hr0 hr1
  have hstart : F 0 =ᶠ[𝓝 (circ r 0)] fun t => Lf j (logLift r 0 t) := by
    refine h0.trans ?_
    rw [circ_zero]
    filter_upwards [hev] with t ht
    rw [logLift_zero hr0 (slitPlane_ne_zero ht.2), Lf_eq_polyLi j _ ht.1,
      exp_log (slitPlane_ne_zero ht.2), sub_sub_cancel]
  have hall := Monodromy.IsContinuation.eventuallyEq (continuous_circ r) hF
    (isContinuation_Lf j hr0 hr1) hstart 1
  refine hall.trans ?_
  rw [circ_one]
  filter_upwards [hev] with t ht
  have hv := Lf_variation j _ (Wset_subset ht.1)
  rw [exp_log (slitPlane_ne_zero ht.2), sub_sub_cancel] at hv
  have hL := Lf_eq_polyLi j _ ht.1
  rw [exp_log (slitPlane_ne_zero ht.2), sub_sub_cancel] at hL
  show Lf j (logLift r 1 t) = _
  rw [logLift_one hr0 (slitPlane_ne_zero ht.2), ← hL]
  linear_combination hv

/-- Multiplying a continuation by a function analytic along the path. -/
theorem isContinuation_mul {γ : unitInterval → ℂ} {F : unitInterval → ℂ → ℂ} {A : ℂ → ℂ}
    (hA : ∀ s, AnalyticAt ℂ A (γ s)) (hF : Monodromy.IsContinuation γ F) :
    Monodromy.IsContinuation γ (fun s t => A t * F s t) where
  analyticAt := fun s => (hA s).mul (hF.analyticAt s)
  locally_eq := fun s => (hF.locally_eq s).mono fun _ h => EventuallyEq.rfl.mul h

/-- **The variation of `G(t) = π^k Li_d(t)/t = Σ π^k t^m/(m+1)^d` about `t = 1`** (`d = j + 1`):
every analytic continuation along the simple positive circuit about `1` based at `1 - r ∈ (0,1)`
ends with the germ `G(t) - 2πi π^k (log t)^{d-1}/((d-1)! t)`. -/
theorem polyG_continuation (k j : ℕ) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    {F : unitInterval → ℂ → ℂ} (hF : Monodromy.IsContinuation (circ r) F)
    (h0 : F 0 =ᶠ[𝓝 (circ r 0)] fun t => (Real.pi : ℂ) ^ k * polyG (j + 1) t) :
    F 1 =ᶠ[𝓝 (circ r 1)] fun t => (Real.pi : ℂ) ^ k * polyG (j + 1) t
      - 2 * Real.pi * I * (Real.pi : ℂ) ^ k * Complex.log t ^ j / ((j.factorial : ℂ) * t) := by
  have hA : ∀ s, AnalyticAt ℂ (fun t : ℂ => (Real.pi : ℂ) ^ k / t) (circ r s) := fun s =>
    analyticAt_const.div analyticAt_id (circ_ne_zero hr0 hr1 s)
  have hcont := isContinuation_mul hA (isContinuation_Lf j hr0 hr1)
  have hne : ∀ᶠ t in 𝓝 ((1 : ℂ) - r), t ≠ 0 := by
    refine (continuousAt_id (x := (1 : ℂ) - r)).eventually_ne ?_
    have : ((1 - r : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by linarith : (1 - r : ℝ) ≠ 0)
    simpa using this
  have hev := eventually_log_mem hr0 hr1
  have hstart : F 0 =ᶠ[𝓝 (circ r 0)] fun t => (Real.pi : ℂ) ^ k / t * Lf j (logLift r 0 t) := by
    refine h0.trans ?_
    rw [circ_zero]
    filter_upwards [hev, hne] with t ht ht0
    rw [logLift_zero hr0 (slitPlane_ne_zero ht.2), Lf_eq_polyLi j _ ht.1,
      exp_log (slitPlane_ne_zero ht.2), sub_sub_cancel, polyLi_eq]
    field_simp
  have hall := Monodromy.IsContinuation.eventuallyEq (continuous_circ r) hF hcont hstart 1
  refine hall.trans ?_
  rw [circ_one]
  filter_upwards [hev, hne] with t ht ht0
  have hv := Lf_variation j _ (Wset_subset ht.1)
  rw [exp_log (slitPlane_ne_zero ht.2), sub_sub_cancel] at hv
  have hL := Lf_eq_polyLi j _ ht.1
  rw [exp_log (slitPlane_ne_zero ht.2), sub_sub_cancel, polyLi_eq] at hL
  have hfac : (j.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  show (Real.pi : ℂ) ^ k / t * Lf j (logLift r 1 t) = _
  rw [logLift_one hr0 (slitPlane_ne_zero ht.2)]
  have hv' : Lf j (Complex.log (1 - t) + 2 * Real.pi * I)
      = t * polyG (j + 1) t + -(2 * Real.pi * I) * Complex.log t ^ j / (j.factorial : ℂ) := by
    rw [← hL, ← hv]; ring
  rw [hv']
  field_simp
  ring

/-- `G_d` is analytic on the unit disc. -/
theorem analyticAt_polyG (d : ℕ) {t : ℂ} (ht : ‖t‖ < 1) : AnalyticAt ℂ (polyG d) t := by
  have hd : DifferentiableOn ℂ (polyLi (d + 1)) (ball (0 : ℂ) 1) := fun z hz =>
    (hasDerivAt_polyLi d (mem_ball_zero_iff.1 hz)).differentiableAt.differentiableWithinAt
  have hmem : ball (0 : ℂ) 1 ∈ 𝓝 t := isOpen_ball.mem_nhds (mem_ball_zero_iff.2 ht)
  have ha : AnalyticAt ℂ (deriv (polyLi (d + 1))) t := (hd.analyticAt hmem).deriv
  refine ha.congr ?_
  filter_upwards [hmem] with z hz
  exact (hasDerivAt_polyLi d (mem_ball_zero_iff.1 hz)).deriv

/-- A continuation of `G = π^k Li_d(t)/t` along the circuit exists. -/
theorem exists_continuation_polyG (k j : ℕ) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    ∃ F : unitInterval → ℂ → ℂ, Monodromy.IsContinuation (circ r) F ∧
      F 0 =ᶠ[𝓝 (circ r 0)] fun t => (Real.pi : ℂ) ^ k * polyG (j + 1) t := by
  have hA : ∀ s, AnalyticAt ℂ (fun t : ℂ => (Real.pi : ℂ) ^ k / t) (circ r s) := fun s =>
    analyticAt_const.div analyticAt_id (circ_ne_zero hr0 hr1 s)
  refine ⟨_, isContinuation_mul hA (isContinuation_Lf j hr0 hr1), ?_⟩
  have hne : ∀ᶠ t in 𝓝 ((1 : ℂ) - r), t ≠ 0 := by
    refine (continuousAt_id (x := (1 : ℂ) - r)).eventually_ne ?_
    have : ((1 - r : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by linarith : (1 - r : ℝ) ≠ 0)
    simpa using this
  rw [circ_zero]
  filter_upwards [eventually_log_mem hr0 hr1, hne] with t ht ht0
  rw [logLift_zero hr0 (slitPlane_ne_zero ht.2), Lf_eq_polyLi j _ ht.1,
    exp_log (slitPlane_ne_zero ht.2), sub_sub_cancel, polyLi_eq]
  field_simp

/-- The branch of `log(1 - t)` itself is a continuation along the circuit. -/
theorem isContinuation_logLift {r : ℝ} (hr : 0 < r) :
    Monodromy.IsContinuation (circ r) (logLift r) where
  analyticAt := analyticAt_logLift hr
  locally_eq := logLift_locally_eq hr

/-- Adding a function analytic along the path to a continuation. -/
theorem isContinuation_add {γ : unitInterval → ℂ} {F : unitInterval → ℂ → ℂ} {A : ℂ → ℂ}
    (hA : ∀ s, AnalyticAt ℂ A (γ s)) (hF : Monodromy.IsContinuation γ F) :
    Monodromy.IsContinuation γ (fun s t => A t + F s t) where
  analyticAt := fun s => (hA s).add (hF.analyticAt s)
  locally_eq := fun s => (hF.locally_eq s).mono fun _ h => EventuallyEq.rfl.add h

end SemialgMoments.FiltVar
