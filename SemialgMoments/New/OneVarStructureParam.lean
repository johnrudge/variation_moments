module

public import SemialgMoments.New.OneVarStructureGlue

/-!
# Arcs from parametrised half-intervals

* `arcMoments_param`: if `ψ` parametrises a set `S = ψ((a, b))` increasingly and `f ∘ ψ`,
  `(g ∘ ψ) ψ'` are meromorphic at the two ends, the moments `∫_S f^m g` are arc moments.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology Metric Polynomial

namespace SemialgMoments.OneVar

open Monodromy

theorem CxAn.comp_real {h : ℝ → ℂ} {ψ : ℝ → ℝ} {u : ℝ} (H : CxAn h (ψ u))
    (hψ : CxAn (fun y => (ψ y : ℂ)) u) : CxAn (fun y => h (ψ y)) u := by
  obtain ⟨G, hG, hGe⟩ := H
  obtain ⟨Ψ, hΨ, hΨe⟩ := hψ
  have hΨu : Ψ (u : ℂ) = (ψ u : ℂ) := hΨe.self_of_nhds
  have hc : ContinuousAt ψ u := by
    have h1 : ContinuousAt (fun y => (ψ y : ℂ)) u := CxAn.continuousAt ⟨Ψ, hΨ, hΨe⟩
    have h2 := Complex.continuous_re.continuousAt.comp h1
    simpa [Function.comp_def] using h2
  refine ⟨G ∘ Ψ, AnalyticAt.comp (by rw [hΨu]; exact hG) hΨ, ?_⟩
  filter_upwards [hΨe, hc.eventually hGe] with y h1 h2
  simp only [Function.comp_apply, h1, h2]

theorem cxAn_ofReal_id (u : ℝ) : CxAn (fun y : ℝ => (y : ℂ)) u :=
  ⟨fun z => z, analyticAt_id, Eventually.of_forall fun _ => rfl⟩

theorem CxAn.meromorphic_left {h : ℝ → ℂ} {x : ℝ} (H : CxAn h x) (s : Set ℝ) :
    ∃ Fm : ℂ → ℂ, MeromorphicAt Fm (x : ℂ) ∧ ∀ᶠ u : ℝ in 𝓝[s] x, Fm (u : ℂ) = h u := by
  obtain ⟨G, hG, hGe⟩ := H
  exact ⟨G, hG.meromorphicAt, hGe.filter_mono nhdsWithin_le_nhds⟩

/-- The standing hypotheses on a piece `S`. -/
structure Good (f g : ℝ → ℂ) (p : ℂ[X][X]) (S : Set ℝ) : Prop where
  cf : ∀ x ∈ S, CxAn f x
  cg : ∀ x ∈ S, CxAn g x
  int : ∀ m : ℕ, IntegrableOn (fun x => f x ^ m * g x) S
  rel : ∀ x ∈ S, deriv f x ≠ 0 → (spec p (f x)).eval (g x / deriv f x) = 0

theorem Good.mono {f g : ℝ → ℂ} {p : ℂ[X][X]} {S T : Set ℝ} (h : Good f g p S) (hTS : T ⊆ S) :
    Good f g p T :=
  ⟨fun x hx => h.cf x (hTS hx), fun x hx => h.cg x (hTS hx), fun m => (h.int m).mono_set hTS,
    fun x hx => h.rel x (hTS hx)⟩

/-- **Arc moments of a parametrised piece.** -/
theorem arcMoments_param {a b : ℝ} (hab : a < b) {ψ dψ : ℝ → ℝ} {f g : ℝ → ℂ} {p : ℂ[X][X]}
    (hq : QPoly2 p) (hreg : (Regular p)ᶜ.Finite)
    (hψ : ∀ u ∈ Ioo a b, HasDerivAt ψ (dψ u) u) (hpos : ∀ u ∈ Ioo a b, 0 < dψ u)
    (hψc : ∀ u ∈ Ioo a b, CxAn (fun y => (ψ y : ℂ)) u)
    (hdψc : ∀ u ∈ Ioo a b, CxAn (fun y => (dψ y : ℂ)) u)
    (hG : Good f g p (ψ '' Ioo a b))
    (hma : ∃ Fm Gm : ℂ → ℂ, MeromorphicAt Fm (a : ℂ) ∧ MeromorphicAt Gm (a : ℂ) ∧
      ∀ᶠ u : ℝ in 𝓝[>] a, Fm (u : ℂ) = f (ψ u) ∧ Gm (u : ℂ) = g (ψ u) * dψ u)
    (hmb : ∃ Fm Gm : ℂ → ℂ, MeromorphicAt Fm (b : ℂ) ∧ MeromorphicAt Gm (b : ℂ) ∧
      ∀ᶠ u : ℝ in 𝓝[<] b, Fm (u : ℂ) = f (ψ u) ∧ Gm (u : ℂ) = g (ψ u) * dψ u)
    (hne : ∃ x ∈ ψ '' Ioo a b, g x ≠ 0)
    (hd : ∃ x ∈ ψ '' Ioo a b, deriv f x ≠ 0) :
    ArcMoments (fun m => ∫ x in ψ '' Ioo a b, f x ^ m * g x) := by
  have hmono : StrictMonoOn ψ (Ioo a b) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioo a b)
      (fun u hu => (hψ u hu).continuousAt.continuousWithinAt) fun u hu => ?_
    rw [interior_Ioo] at hu
    rw [(hψ u hu).deriv]; exact hpos u hu
  have hinj : InjOn ψ (Ioo a b) := hmono.injOn
  have hdw : ∀ u ∈ Ioo a b, HasDerivWithinAt ψ (dψ u) (Ioo a b) u :=
    fun u hu => (hψ u hu).hasDerivWithinAt
  have hmem : ∀ u ∈ Ioo a b, ψ u ∈ ψ '' Ioo a b := fun u hu => mem_image_of_mem ψ hu
  have hchg : ∀ m : ℕ, ∫ x in ψ '' Ioo a b, f x ^ m * g x
      = ∫ u in Ioo a b, f (ψ u) ^ m * (g (ψ u) * dψ u) := by
    intro m
    rw [integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hdw hinj]
    refine setIntegral_congr_fun measurableSet_Ioo fun u hu => ?_
    simp only [abs_of_pos (hpos u hu), Complex.real_smul]
    ring
  have hderiv : ∀ u ∈ Ioo a b, deriv (fun y => f (ψ y)) u = deriv f (ψ u) * dψ u := by
    intro u hu
    have h1 : HasDerivAt f (deriv f (ψ u)) (ψ u) :=
      (hG.cf _ (hmem u hu)).analyticAt.differentiableAt.hasDerivAt
    have h2 := HasDerivAt.scomp u h1 (hψ u hu)
    rw [show (fun y => f (ψ y)) = f ∘ ψ from rfl, h2.deriv, Complex.real_smul, mul_comm]
  obtain ⟨φ, ρ, hA, hcrit, hI⟩ := exists_arc hab (φ0 := fun u => f (ψ u))
    (ρ0 := fun u => g (ψ u) * dψ u) (p := p)
    (fun u hu => (hG.cf _ (hmem u hu)).comp_real (hψc u hu))
    (fun u hu => ((hG.cg _ (hmem u hu)).comp_real (hψc u hu)).mul (hdψc u hu))
    hma hmb
    (fun m => by
      have := (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo hdw hinj
        (fun x => f x ^ m * g x)).1 (hG.int m)
      refine this.congr_fun (fun u hu => ?_) measurableSet_Ioo
      simp only [abs_of_pos (hpos u hu), Complex.real_smul]
      ring)
    (by
      obtain ⟨_, ⟨u, hu, rfl⟩, hgu⟩ := hne
      exact ⟨u, hu, mul_ne_zero hgu (by exact_mod_cast (hpos u hu).ne')⟩)
    (fun u hu hdu => by
      rw [hderiv u hu] at hdu ⊢
      have hd1 : deriv f (ψ u) ≠ 0 := left_ne_zero_of_mul hdu
      have hd2 : (dψ u : ℂ) ≠ 0 := right_ne_zero_of_mul hdu
      have := hG.rel _ (hmem u hu) hd1
      rwa [mul_div_mul_right _ _ hd2])
    (by
      obtain ⟨_, ⟨u, hu, rfl⟩, hfu⟩ := hd
      refine ⟨u, hu, ?_⟩
      rw [hderiv u hu]
      exact mul_ne_zero hfu (by exact_mod_cast (hpos u hu).ne'))
  exact (ArcMoments.arc hA hreg hcrit hq).congr fun m => by rw [hchg m, hI m]

/-- Meromorphy of `f`, `g` in a Puiseux parameter at an end; `T N u` is the parametrisation
with ramification index `N`. -/
def EndMero (f g : ℝ → ℂ) (T : ℕ → ℝ → ℝ) : Prop :=
  ∃ (N : ℕ) (Ff Fg : ℂ → ℂ), 0 < N ∧ MeromorphicAt Ff 0 ∧ MeromorphicAt Fg 0 ∧
    ∀ᶠ u : ℝ in 𝓝[>] 0, Ff (u : ℂ) = f (T N u) ∧ Fg (u : ℂ) = g (T N u)

/-- A parametrised half-interval with the singular end at parameter `0`. -/
theorem half_generic {b : ℝ} (hb : 0 < b) {ψ dψ : ℝ → ℝ} {Ψ DΨ : ℂ → ℂ} {f g : ℝ → ℂ}
    {p : ℂ[X][X]} {S : Set ℝ} (hq : QPoly2 p) (hreg : (Regular p)ᶜ.Finite)
    (hψ : ∀ u : ℝ, 0 < u → HasDerivAt ψ (dψ u) u ∧ 0 < dψ u ∧ AnalyticAt ℂ Ψ (u : ℂ) ∧
      AnalyticAt ℂ DΨ (u : ℂ) ∧ Ψ (u : ℂ) = ψ u ∧ DΨ (u : ℂ) = dψ u)
    (hDΨ : MeromorphicAt DΨ 0) (hS : ψ '' Ioo 0 b = S) (hG : Good f g p S)
    (hfb : CxAn f (ψ b)) (hgb : CxAn g (ψ b))
    (hE : ∃ Ff Fg : ℂ → ℂ, MeromorphicAt Ff 0 ∧ MeromorphicAt Fg 0 ∧
      ∀ᶠ u : ℝ in 𝓝[>] 0, Ff (u : ℂ) = f (ψ u) ∧ Fg (u : ℂ) = g (ψ u))
    (hne : ∃ x ∈ S, g x ≠ 0) (hd : ∃ x ∈ S, deriv f x ≠ 0) :
    ArcMoments (fun m => ∫ x in S, f x ^ m * g x) := by
  subst hS
  have hψc : ∀ u : ℝ, 0 < u → CxAn (fun y => (ψ y : ℂ)) u := fun u hu =>
    ⟨Ψ, (hψ u hu).2.2.1, by
      filter_upwards [lt_mem_nhds hu] with y hy using (hψ y hy).2.2.2.2.1⟩
  have hdψc : ∀ u : ℝ, 0 < u → CxAn (fun y => (dψ y : ℂ)) u := fun u hu =>
    ⟨DΨ, (hψ u hu).2.2.2.1, by
      filter_upwards [lt_mem_nhds hu] with y hy using (hψ y hy).2.2.2.2.2⟩
  refine arcMoments_param hb hq hreg (fun u hu => (hψ u hu.1).1) (fun u hu => (hψ u hu.1).2.1)
    (fun u hu => hψc u hu.1) (fun u hu => hdψc u hu.1) hG ?_ ?_ hne hd
  · obtain ⟨Ff, Fg, hFf, hFg, he⟩ := hE
    refine ⟨Ff, fun z => Fg z * DΨ z, by simpa using hFf, ?_, ?_⟩
    · rw [Complex.ofReal_zero]; exact hFg.mul hDΨ
    · filter_upwards [he, self_mem_nhdsWithin] with u hu hu0
      exact ⟨hu.1, by rw [hu.2, (hψ u hu0).2.2.2.2.2]⟩
  · obtain ⟨F1, hF1, hF1e⟩ := (hfb.comp_real (hψc b hb)).meromorphic_left (Iio b)
    obtain ⟨G1, hG1, hG1e⟩ :=
      ((hgb.comp_real (hψc b hb)).mul (hdψc b hb)).meromorphic_left (Iio b)
    exact ⟨F1, G1, hF1, hG1, by filter_upwards [hF1e, hG1e] with u h1 h2 using ⟨h1, h2⟩⟩

theorem rpow_inv_pow {x : ℝ} (hx : 0 ≤ x) {N : ℕ} (hN : 0 < N) :
    (x ^ ((N : ℝ)⁻¹)) ^ N = x := Real.rpow_inv_natCast_pow hx hN.ne'

/-- Left half with a finite left end: `x = c + u^N`. -/
theorem half_left_fin {c d : ℝ} (hcd : c < d) {f g : ℝ → ℂ} {p : ℂ[X][X]} (hq : QPoly2 p)
    (hreg : (Regular p)ᶜ.Finite) (hG : Good f g p (Ioo c d)) (hfd : CxAn f d) (hgd : CxAn g d)
    (hE : EndMero f g (fun N u => c + u ^ N))
    (hne : ∃ x ∈ Ioo c d, g x ≠ 0) (hd : ∃ x ∈ Ioo c d, deriv f x ≠ 0) :
    ArcMoments (fun m => ∫ x in Ioo c d, f x ^ m * g x) := by
  obtain ⟨N, Ff, Fg, hN, hFf, hFg, he⟩ := hE
  have hdc : 0 < d - c := sub_pos.2 hcd
  set b : ℝ := (d - c) ^ ((N : ℝ)⁻¹) with hb
  have hb0 : 0 < b := Real.rpow_pos_of_pos hdc _
  have hbN : b ^ N = d - c := rpow_inv_pow hdc.le hN
  have hNi : (0 : ℝ) < (N : ℝ)⁻¹ := inv_pos.2 (Nat.cast_pos.2 hN)
  have hψb : c + b ^ N = d := by rw [hbN]; ring
  refine half_generic hb0 (ψ := fun u => c + u ^ N) (dψ := fun u => N * u ^ (N - 1))
    (Ψ := fun z => c + z ^ N) (DΨ := fun z => N * z ^ (N - 1)) hq hreg (fun u hu => ?_) ?_ ?_ hG
    (by rw [hψb]; exact hfd) (by rw [hψb]; exact hgd) ⟨Ff, Fg, hFf, hFg, he⟩ hne hd
  · refine ⟨(hasDerivAt_pow N u).const_add c, mul_pos (Nat.cast_pos.2 hN) (pow_pos hu _),
      analyticAt_const.add (analyticAt_id.pow N), analyticAt_const.mul (analyticAt_id.pow _),
      by push_cast; rfl, by push_cast; rfl⟩
  · exact (analyticAt_const.mul (analyticAt_id.pow _)).meromorphicAt
  · ext x
    constructor
    · rintro ⟨u, hu, rfl⟩
      have h1 : u ^ N < b ^ N := pow_lt_pow_left₀ hu.2 hu.1.le hN.ne'
      exact ⟨by linarith [pow_pos hu.1 N], by dsimp only; linarith⟩
    · intro hx
      have hxc : 0 < x - c := sub_pos.2 hx.1
      refine ⟨(x - c) ^ ((N : ℝ)⁻¹), ⟨Real.rpow_pos_of_pos hxc _,
        Real.rpow_lt_rpow hxc.le (by linarith [hx.2]) hNi⟩, ?_⟩
      dsimp only
      rw [rpow_inv_pow hxc.le hN]; ring

/-- Left half with left end `-∞`: `x = -u^(-N)`. -/
theorem half_left_inf {d : ℝ} (hd0 : d < 0) {f g : ℝ → ℂ} {p : ℂ[X][X]} (hq : QPoly2 p)
    (hreg : (Regular p)ᶜ.Finite) (hG : Good f g p (Iio d)) (hfd : CxAn f d) (hgd : CxAn g d)
    (hE : EndMero f g (fun N u => -(u ^ N)⁻¹))
    (hne : ∃ x ∈ Iio d, g x ≠ 0) (hd : ∃ x ∈ Iio d, deriv f x ≠ 0) :
    ArcMoments (fun m => ∫ x in Iio d, f x ^ m * g x) := by
  obtain ⟨N, Ff, Fg, hN, hFf, hFg, he⟩ := hE
  have hdc : 0 < (-d)⁻¹ := inv_pos.2 (neg_pos.2 hd0)
  set b : ℝ := ((-d)⁻¹) ^ ((N : ℝ)⁻¹) with hb
  have hb0 : 0 < b := Real.rpow_pos_of_pos hdc _
  have hbN : b ^ N = (-d)⁻¹ := rpow_inv_pow hdc.le hN
  have hNi : (0 : ℝ) < (N : ℝ)⁻¹ := inv_pos.2 (Nat.cast_pos.2 hN)
  have hψb : -(b ^ N)⁻¹ = d := by rw [hbN, inv_inv, neg_neg]
  refine half_generic hb0 (ψ := fun u => -(u ^ N)⁻¹) (dψ := fun u => N * (u ^ (N + 1))⁻¹)
    (Ψ := fun z => -(z ^ N)⁻¹) (DΨ := fun z => N * (z ^ (N + 1))⁻¹) hq hreg (fun u hu => ?_) ?_ ?_
    hG (by rw [hψb]; exact hfd) (by rw [hψb]; exact hgd) ⟨Ff, Fg, hFf, hFg, he⟩ hne hd
  · have hu0 : (u : ℂ) ≠ 0 := by exact_mod_cast hu.ne'
    refine ⟨?_, mul_pos (Nat.cast_pos.2 hN) (inv_pos.2 (pow_pos hu _)),
      ((analyticAt_id.pow N).inv (pow_ne_zero _ hu0)).neg,
      analyticAt_const.mul ((analyticAt_id.pow _).inv (pow_ne_zero _ hu0)),
      by push_cast; rfl, by push_cast; rfl⟩
    have h1 := ((hasDerivAt_pow N u).inv (pow_ne_zero _ hu.ne')).neg
    refine h1.congr_deriv ?_
    have e : u ^ N = u ^ (N - 1) * u := (pow_sub_one_mul hN.ne' u).symm
    have hu' := hu.ne'
    have hv : u ^ (N - 1) ≠ 0 := pow_ne_zero _ hu'
    rw [show u ^ (N + 1) = u ^ (N - 1) * u * u by rw [← e, pow_succ], e]
    generalize u ^ (N - 1) = v at hv
    field_simp
  · exact (analyticAt_const.meromorphicAt).mul ((analyticAt_id.pow _).meromorphicAt.inv)
  · ext x
    constructor
    · rintro ⟨u, hu, rfl⟩
      have h1 : u ^ N < b ^ N := pow_lt_pow_left₀ hu.2 hu.1.le hN.ne'
      rw [hbN] at h1
      have h2 : -d < (u ^ N)⁻¹ := by
        rw [lt_inv_comm₀ (neg_pos.2 hd0) (pow_pos hu.1 N)]; exact h1
      show -(u ^ N)⁻¹ < d
      linarith
    · intro hx
      have hx' : x < d := hx
      have hxc : 0 < (-x)⁻¹ := inv_pos.2 (by linarith)
      refine ⟨((-x)⁻¹) ^ ((N : ℝ)⁻¹), ⟨Real.rpow_pos_of_pos hxc _,
        Real.rpow_lt_rpow hxc.le ?_ hNi⟩, ?_⟩
      · exact inv_strictAnti₀ (neg_pos.2 hd0) (by linarith)
      · dsimp only
        rw [rpow_inv_pow hxc.le hN, inv_inv, neg_neg]

/-! ### Reflection `x ↦ -x` -/

/-- `p(s, -w)`. -/
def negW (p : ℂ[X][X]) : ℂ[X][X] := p.comp (C (-1) * X)

theorem spec_negW (p : ℂ[X][X]) (z : ℂ) : spec (negW p) z = (spec p z).comp (C (-1) * X) := by
  simp [spec, negW, Polynomial.map_comp]

theorem spec_negW_eval (p : ℂ[X][X]) (z w : ℂ) :
    (spec (negW p) z).eval w = (spec p z).eval (-w) := by
  rw [spec_negW, eval_comp]; simp

theorem qpoly2_negW {p : ℂ[X][X]} (hq : QPoly2 p) : QPoly2 (negW p) := by
  intro i j
  rw [negW, comp_C_mul_X_coeff]
  have : ((-1 : ℂ[X]) ^ i) = C ((-1 : ℂ) ^ i) := by simp
  rw [this, coeff_mul_C]
  exact mul_mem (hq i j) (pow_mem (neg_mem (one_mem _)) i)

theorem separable_comp_neg {q : ℂ[X]} (h : q.Separable) : (q.comp (C (-1) * X)).Separable := by
  obtain ⟨a, b, hab⟩ := h
  refine ⟨a.comp (C (-1) * X), b.comp (C (-1) * X) * C (-1), ?_⟩
  have h1 := congrArg (fun r : ℂ[X] => r.comp (C (-1) * X)) hab
  simp only [add_comp, mul_comp, one_comp] at h1
  rw [derivative_comp]
  have h2 : derivative (C (-1 : ℂ) * X) = C (-1) := by simp
  rw [h2, ← h1]
  have h3 : (C (-1 : ℂ)) * C (-1) = 1 := by rw [← C_mul]; simp
  linear_combination (b.comp (C (-1) * X) * (derivative q).comp (C (-1) * X)) * h3

theorem regular_negW {p : ℂ[X][X]} (hreg : (Regular p)ᶜ.Finite) : (Regular (negW p))ᶜ.Finite := by
  refine hreg.subset (compl_subset_compl.2 fun z hz => ?_)
  have hnd : (negW p).natDegree = p.natDegree := by
    rw [negW, natDegree_comp]
    have : (C (-1 : ℂ[X]) * X).natDegree = 1 := by
      rw [natDegree_C_mul_X]; simp
    rw [this, mul_one]
  refine ⟨?_, ?_⟩
  · have hl : (negW p).leadingCoeff = p.leadingCoeff * (-1) ^ p.natDegree := by
      rw [leadingCoeff, hnd, negW, comp_C_mul_X_coeff]; rfl
    rw [hl, eval_mul, eval_pow]
    exact mul_ne_zero hz.1 (pow_ne_zero _ (by simp))
  · rw [spec_negW]; exact separable_comp_neg hz.2

theorem cxAn_neg (u : ℝ) : CxAn (fun y : ℝ => ((-y : ℝ) : ℂ)) u :=
  ⟨fun z => -z, analyticAt_id.neg, Eventually.of_forall fun y => by simp⟩

theorem Good.neg {f g : ℝ → ℂ} {p : ℂ[X][X]} {S : Set ℝ} (h : Good f g p S) :
    Good (fun x => f (-x)) (fun x => g (-x)) (negW p) (Neg.neg ⁻¹' S) where
  cf x hx := (h.cf (-x) hx).comp_real (ψ := fun y => -y) (cxAn_neg x)
  cg x hx := (h.cg (-x) hx).comp_real (ψ := fun y => -y) (cxAn_neg x)
  int m := ((Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
    (Homeomorph.neg ℝ).measurableEmbedding).2 (h.int m)
  rel x hx hdx := by
    rw [deriv_comp_neg] at hdx ⊢
    rw [spec_negW_eval, div_neg, neg_neg]
    exact h.rel (-x) hx (neg_ne_zero.1 hdx)

theorem integral_neg_preimage (F : ℝ → ℂ) (S : Set ℝ) :
    ∫ x in Neg.neg ⁻¹' S, F (-x) = ∫ x in S, F x :=
  (Measure.measurePreserving_neg (volume : Measure ℝ)).setIntegral_preimage_emb
    (Homeomorph.neg ℝ).measurableEmbedding F S

/-- The reflected statement: arc moments on `S` from arc moments of the reflected data. -/
theorem arcMoments_of_neg {f g : ℝ → ℂ} {S : Set ℝ}
    (h : ArcMoments (fun m => ∫ x in Neg.neg ⁻¹' S, f (-x) ^ m * g (-x))) :
    ArcMoments (fun m => ∫ x in S, f x ^ m * g x) :=
  h.congr fun m => (integral_neg_preimage (fun x => f x ^ m * g x) S).symm

/-- Right half with a finite right end: `x = c - u^N`. -/
theorem half_right_fin {c d : ℝ} (hdc : d < c) {f g : ℝ → ℂ} {p : ℂ[X][X]} (hq : QPoly2 p)
    (hreg : (Regular p)ᶜ.Finite) (hG : Good f g p (Ioo d c)) (hfd : CxAn f d) (hgd : CxAn g d)
    (hE : EndMero f g (fun N u => c - u ^ N))
    (hne : ∃ x ∈ Ioo d c, g x ≠ 0) (hd : ∃ x ∈ Ioo d c, deriv f x ≠ 0) :
    ArcMoments (fun m => ∫ x in Ioo d c, f x ^ m * g x) := by
  have hS : Neg.neg ⁻¹' Ioo d c = Ioo (-c) (-d) := by
    ext x; simp only [mem_preimage, mem_Ioo]; constructor <;> rintro ⟨h1, h2⟩ <;>
      constructor <;> linarith
  apply arcMoments_of_neg
  rw [hS]
  have hG' := hG.neg
  rw [hS] at hG'
  refine half_left_fin (neg_lt_neg hdc) (qpoly2_negW hq) (regular_negW hreg) hG'
    ((show CxAn f (- -d) by rwa [neg_neg]).comp_real (ψ := fun y => -y) (cxAn_neg _))
    ((show CxAn g (- -d) by rwa [neg_neg]).comp_real (ψ := fun y => -y) (cxAn_neg _)) ?_ ?_ ?_
  · obtain ⟨N, Ff, Fg, hN, hFf, hFg, he⟩ := hE
    refine ⟨N, Ff, Fg, hN, hFf, hFg, he.mono fun u hu => ?_⟩
    have e : -(-c + u ^ N) = c - u ^ N := by ring
    simpa only [e] using hu
  · obtain ⟨x, hx, hgx⟩ := hne
    exact ⟨-x, ⟨by linarith [hx.2], by linarith [hx.1]⟩, by simpa using hgx⟩
  · obtain ⟨x, hx, hfx⟩ := hd
    refine ⟨-x, ⟨by linarith [hx.2], by linarith [hx.1]⟩, ?_⟩
    rw [deriv_comp_neg, neg_neg]; exact neg_ne_zero.2 hfx

/-- Right half with right end `+∞`: `x = u^(-N)`. -/
theorem half_right_inf {d : ℝ} (hd0 : 0 < d) {f g : ℝ → ℂ} {p : ℂ[X][X]} (hq : QPoly2 p)
    (hreg : (Regular p)ᶜ.Finite) (hG : Good f g p (Ioi d)) (hfd : CxAn f d) (hgd : CxAn g d)
    (hE : EndMero f g (fun N u => (u ^ N)⁻¹))
    (hne : ∃ x ∈ Ioi d, g x ≠ 0) (hd : ∃ x ∈ Ioi d, deriv f x ≠ 0) :
    ArcMoments (fun m => ∫ x in Ioi d, f x ^ m * g x) := by
  have hS : Neg.neg ⁻¹' Ioi d = Iio (-d) := by
    ext x; simp only [mem_preimage, mem_Ioi, mem_Iio]; constructor <;> intro h <;> linarith
  apply arcMoments_of_neg
  rw [hS]
  have hG' := hG.neg
  rw [hS] at hG'
  refine half_left_inf (neg_lt_zero.2 hd0) (qpoly2_negW hq) (regular_negW hreg) hG'
    ((show CxAn f (- -d) by rwa [neg_neg]).comp_real (ψ := fun y => -y) (cxAn_neg _))
    ((show CxAn g (- -d) by rwa [neg_neg]).comp_real (ψ := fun y => -y) (cxAn_neg _)) ?_ ?_ ?_
  · obtain ⟨N, Ff, Fg, hN, hFf, hFg, he⟩ := hE
    refine ⟨N, Ff, Fg, hN, hFf, hFg, he.mono fun u hu => ?_⟩
    simpa only [neg_neg] using hu
  · obtain ⟨x, hx, hgx⟩ := hne
    have hx' : d < x := hx
    exact ⟨-x, show -x < -d by linarith, by simpa using hgx⟩
  · obtain ⟨x, hx, hfx⟩ := hd
    have hx' : d < x := hx
    refine ⟨-x, show -x < -d by linarith, ?_⟩
    rw [deriv_comp_neg, neg_neg]; exact neg_ne_zero.2 hfx

end SemialgMoments.OneVar
