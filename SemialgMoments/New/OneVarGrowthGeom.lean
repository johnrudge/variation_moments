module

public import SemialgMoments.New.OneVarRegRational

/-!
# Moderate growth of arc integrals, III: elementary plane geometry

The region seen from a point `z₁` along straight segments inside a punctured disc (resp. the
exterior of a disc) is covered by three half-discs (resp. half-planes), and the passage from one
to the next happens inside a convex set avoiding the singular set.

* `halfDisc s ε v = {t | ‖t - s‖ < ε ∧ 0 < Re ((t - s) * conj v)}`;
* `halfPlane R v = {t | R < Re (t * conj v)}`;
* `cover_fin`, `cover_inf`: the two covering statements.
-/

@[expose] public section
noncomputable section

open Set Metric unitInterval

namespace SemialgMoments.OneVar

/-- The open half-disc at `s` of radius `ε` in the direction `v`. -/
def halfDisc (s : ℂ) (ε : ℝ) (v : ℂ) : Set ℂ :=
  {t | ‖t - s‖ < ε ∧ 0 < ((t - s) * (starRingEnd ℂ) v).re}

/-- The open half-plane `{R < Re (t * conj v)}`. -/
def halfPlane (R : ℝ) (v : ℂ) : Set ℂ := {t | R < (t * (starRingEnd ℂ) v).re}

private theorem mem_halfDisc_iff {s : ℂ} {ε : ℝ} {u t : ℂ} :
    t ∈ halfDisc s ε u ↔
      ‖t - s‖ < ε ∧ 0 < (t.re - s.re) * u.re + (t.im - s.im) * u.im := by
  unfold halfDisc
  simp only [Set.mem_ofPred_eq, Complex.mul_re, Complex.conj_re, Complex.conj_im, mul_neg,
    sub_neg_eq_add, Complex.sub_re, Complex.sub_im]

private theorem mem_halfPlane_iff {R : ℝ} {u t : ℂ} :
    t ∈ halfPlane R u ↔ R < t.re * u.re + t.im * u.im := by
  unfold halfPlane
  simp only [Set.mem_ofPred_eq, Complex.mul_re, Complex.conj_re, Complex.conj_im, mul_neg,
    sub_neg_eq_add]

private theorem lt_of_eq_of_lt' {R x y : ℝ} (h : x = y) (hy : R < y) : R < x := h ▸ hy

private theorem comb_pos {a b p q : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hp : 0 < p) (hq : 0 < q) : 0 < a * p + b * q := by
  rcases ha.eq_or_lt with rfl | ha'
  · have : b = 1 := by linarith
    subst this; simpa using hq
  · have := mul_pos ha' hp
    have := mul_nonneg hb hq.le
    linarith

private theorem norm_lt_of_sq {z : ℂ} {ε : ℝ} (hε : 0 < ε) (h : z.re ^ 2 + z.im ^ 2 < ε ^ 2) :
    ‖z‖ < ε := by
  refine lt_of_pow_lt_pow_left₀ 2 hε.le ?_
  rw [Complex.sq_norm, Complex.normSq_apply]
  nlinarith

private theorem norm_sq_eq (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]; ring

private theorem norm_mk_eq_one {a b : ℝ} (hab : a ^ 2 + b ^ 2 = 1) : ‖(⟨a, b⟩ : ℂ)‖ = 1 := by
  have h : ‖(⟨a, b⟩ : ℂ)‖ ^ 2 = 1 ^ 2 := by rw [norm_sq_eq]; simpa using hab
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 h

/-- unit direction of a nonzero complex number, in coordinates -/
private theorem exists_dir {p : ℂ} (hp : p ≠ 0) :
    ∃ a b : ℝ, a ^ 2 + b ^ 2 = 1 ∧ p.re = ‖p‖ * a ∧ p.im = ‖p‖ * b := by
  have hr : 0 < ‖p‖ := norm_pos_iff.2 hp
  refine ⟨p.re / ‖p‖, p.im / ‖p‖, ?_, by field_simp, by field_simp⟩
  have := norm_sq_eq p
  field_simp
  linarith

theorem convex_halfDisc (s : ℂ) (ε : ℝ) (v : ℂ) : Convex ℝ (halfDisc s ε v) := by
  intro x hx y hy a b ha hb hab
  rw [mem_halfDisc_iff] at hx hy ⊢
  refine ⟨?_, ?_⟩
  · have := (convex_ball s ε) (mem_ball_iff_norm.2 hx.1) (mem_ball_iff_norm.2 hy.1) ha hb hab
    exact mem_ball_iff_norm.1 this
  · have := comb_pos ha hb hab hx.2 hy.2
    have hb' : b = 1 - a := by linarith
    subst hb'
    simp only [Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
    linarith

theorem isOpen_halfDisc (s : ℂ) (ε : ℝ) (v : ℂ) : IsOpen (halfDisc s ε v) := by
  have h : halfDisc s ε v
      = {t | ‖t - s‖ < ε} ∩ {t | 0 < ((t - s) * (starRingEnd ℂ) v).re} := by
    ext t; exact Iff.rfl
  rw [h]
  exact (isOpen_lt (by fun_prop) continuous_const).inter (isOpen_lt continuous_const (by fun_prop))

theorem convex_halfPlane (R : ℝ) (v : ℂ) : Convex ℝ (halfPlane R v) := by
  intro x hx y hy a b ha hb hab
  rw [mem_halfPlane_iff] at hx hy ⊢
  have := comb_pos ha hb hab (sub_pos.2 hx) (sub_pos.2 hy)
  have hb' : b = 1 - a := by linarith
  subst hb'
  simp only [Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
  linarith

theorem isOpen_halfPlane (R : ℝ) (v : ℂ) : IsOpen (halfPlane R v) := by
  unfold halfPlane
  exact isOpen_lt continuous_const (by fun_prop)

set_option linter.unusedVariables false in
/-- A point of a half-plane `{R < Re (t * conj v)}` with `‖v‖ ≤ 2` has norm `> R / 2`. -/
theorem norm_gt_of_mem_halfPlane {R : ℝ} {v t : ℂ} (hv : ‖v‖ ≤ 2) (hR : 0 ≤ R)
    (ht : t ∈ halfPlane R v) : R / 2 < ‖t‖ := by
  have h1 : R < (t * (starRingEnd ℂ) v).re := ht
  have h2 : (t * (starRingEnd ℂ) v).re ≤ ‖t‖ * ‖v‖ := by
    have := (le_abs_self _).trans (Complex.abs_re_le_norm (t * (starRingEnd ℂ) v))
    rwa [norm_mul, RCLike.norm_conj] at this
  have h3 : ‖t‖ * ‖v‖ ≤ ‖t‖ * 2 := mul_le_mul_of_nonneg_left hv (norm_nonneg _)
  linarith

/-- **Covering the slit disc.**  `S` meets the disc `ball s ε` only in `s`; `z₁` is a point of the
punctured disc. -/
theorem cover_fin {S : Set ℂ} {s z₁ : ℂ} {ε : ℝ} (hs : s ∈ S)
    (hz₁ : z₁ ∈ ball s ε) (hz₁s : z₁ ≠ s) :
    ∃ v wp wm : ℂ, ‖v‖ = 1 ∧ z₁ ∈ halfDisc s ε v ∧
      wp ∈ halfDisc s ε v ∧ wp ∈ halfDisc s ε (Complex.I * v) ∧
      wm ∈ halfDisc s ε v ∧ wm ∈ halfDisc s ε (-(Complex.I * v)) ∧
      ∀ z₂ : ℂ, (∀ t, segPath z₁ z₂ t ∈ ball s ε ∩ Sᶜ) →
        z₂ ∈ halfDisc s ε v ∨
        (z₂ ∈ halfDisc s ε (Complex.I * v) ∧
          ∃ u : ℂ, z₁ ∈ halfDisc s ε u ∧ wp ∈ halfDisc s ε u ∧ z₂ ∈ halfDisc s ε u) ∨
        (z₂ ∈ halfDisc s ε (-(Complex.I * v)) ∧
          ∃ u : ℂ, z₁ ∈ halfDisc s ε u ∧ wm ∈ halfDisc s ε u ∧ z₂ ∈ halfDisc s ε u) := by
  have hn1 : ‖z₁ - s‖ < ε := mem_ball_iff_norm.1 hz₁
  obtain ⟨a, b, hab, hre, him⟩ := exists_dir (sub_ne_zero.2 hz₁s)
  have hr : 0 < ‖z₁ - s‖ := norm_pos_iff.2 (sub_ne_zero.2 hz₁s)
  generalize ‖z₁ - s‖ = r at hn1 hre him hr
  have hε : 0 < ε := hr.trans hn1
  have hz1re : z₁.re = s.re + r * a := by simp only [Complex.sub_re] at hre; linarith
  have hz1im : z₁.im = s.im + r * b := by simp only [Complex.sub_im] at him; linarith
  have hn1' : ‖z₁ - s‖ < ε := by
    apply norm_lt_of_sq hε
    simp only [Complex.sub_re, Complex.sub_im, hz1re, hz1im]
    have : (s.re + r * a - s.re) ^ 2 + (s.im + r * b - s.im) ^ 2 = r ^ 2 := by
      linear_combination r ^ 2 * hab
    rw [this]; nlinarith
  have hnp : ‖(⟨s.re + r * (a - b) / 2, s.im + r * (a + b) / 2⟩ : ℂ) - s‖ < ε := by
    apply norm_lt_of_sq hε
    simp only [Complex.sub_re, Complex.sub_im]
    have : (s.re + r * (a - b) / 2 - s.re) ^ 2 + (s.im + r * (a + b) / 2 - s.im) ^ 2
        = r ^ 2 / 2 := by
      linear_combination (r ^ 2 / 2) * hab
    rw [this]; nlinarith
  have hnm : ‖(⟨s.re + r * (a + b) / 2, s.im + r * (b - a) / 2⟩ : ℂ) - s‖ < ε := by
    apply norm_lt_of_sq hε
    simp only [Complex.sub_re, Complex.sub_im]
    have : (s.re + r * (a + b) / 2 - s.re) ^ 2 + (s.im + r * (b - a) / 2 - s.im) ^ 2
        = r ^ 2 / 2 := by
      linear_combination (r ^ 2 / 2) * hab
    rw [this]; nlinarith
  refine ⟨⟨a, b⟩, ⟨s.re + r * (a - b) / 2, s.im + r * (a + b) / 2⟩,
    ⟨s.re + r * (a + b) / 2, s.im + r * (b - a) / 2⟩, norm_mk_eq_one hab, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine mem_halfDisc_iff.2 ⟨hn1', lt_of_eq_of_lt' (y := r) ?_ hr⟩
    simp only [hz1re, hz1im]
    linear_combination r * hab
  · refine mem_halfDisc_iff.2 ⟨hnp, lt_of_eq_of_lt' (y := r / 2) ?_ (by positivity)⟩
    linear_combination (r / 2) * hab
  · refine mem_halfDisc_iff.2 ⟨hnp, lt_of_eq_of_lt' (y := r / 2) ?_ (by positivity)⟩
    simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
    linear_combination (r / 2) * hab
  · refine mem_halfDisc_iff.2 ⟨hnm, lt_of_eq_of_lt' (y := r / 2) ?_ (by positivity)⟩
    linear_combination (r / 2) * hab
  · refine mem_halfDisc_iff.2 ⟨hnm, lt_of_eq_of_lt' (y := r / 2) ?_ (by positivity)⟩
    simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.neg_re,
      Complex.neg_im]
    linear_combination (r / 2) * hab
  intro z₂ hseg
  have hn2 : ‖z₂ - s‖ < ε := by
    have := (hseg 1).1
    rw [(segPath z₁ z₂).target] at this
    exact mem_ball_iff_norm.1 this
  obtain ⟨x₂, hx₂⟩ : ∃ x, x = (z₂.re - s.re) * a + (z₂.im - s.im) * b := ⟨_, rfl⟩
  obtain ⟨y₂, hy₂⟩ : ∃ y, y = (z₂.im - s.im) * a - (z₂.re - s.re) * b := ⟨_, rfl⟩
  by_cases hx : 0 < x₂
  · left
    exact mem_halfDisc_iff.2 ⟨hn2, by simpa [hx₂] using hx⟩
  have hx' : x₂ ≤ 0 := not_lt.1 hx
  rcases lt_trichotomy y₂ 0 with hy | hy | hy
  · right; right
    refine ⟨mem_halfDisc_iff.2 ⟨hn2, lt_of_eq_of_lt' (y := -y₂) ?_ (by linarith)⟩, ?_⟩
    · simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.neg_re,
        Complex.neg_im]
      rw [hy₂]; ring
    obtain ⟨lam, hlam⟩ : ∃ lam, lam = -y₂ / (2 * (1 - x₂)) := ⟨_, rfl⟩
    have hlam0 : 0 < lam := by rw [hlam]; apply div_pos <;> linarith
    have hlam' : lam * (2 * (1 - x₂)) = -y₂ := by
      rw [hlam]; have : 1 - x₂ ≠ 0 := by linarith
      field_simp
    refine ⟨⟨a * lam + b, b * lam - a⟩, ?_, ?_, ?_⟩
    · refine mem_halfDisc_iff.2 ⟨hn1', lt_of_eq_of_lt' (y := r * lam) ?_ (by positivity)⟩
      simp only [hz1re, hz1im]
      linear_combination (r * lam) * hab
    · refine mem_halfDisc_iff.2 ⟨hnm, lt_of_eq_of_lt' (y := r / 2 * (lam + 1)) ?_
        (by positivity)⟩
      linear_combination (r / 2 * (lam + 1)) * hab
    · refine mem_halfDisc_iff.2 ⟨hn2, lt_of_eq_of_lt' (y := lam * x₂ - y₂) ?_ ?_⟩
      · rw [hx₂, hy₂]; ring
      · have : lam * x₂ - y₂ = lam * (2 - x₂) := by linear_combination -hlam'
        rw [this]; exact mul_pos hlam0 (by linarith)
  · exfalso
    obtain ⟨τ, hτ⟩ : ∃ τ, τ = r / (r - x₂) := ⟨_, rfl⟩
    have hτ0 : 0 ≤ τ := by rw [hτ]; apply div_nonneg <;> linarith
    have hτ1 : τ ≤ 1 := by rw [hτ]; exact (div_le_one (by linarith)).2 (by linarith)
    have hτ' : τ * (r - x₂) = r := by
      rw [hτ]; have : r - x₂ ≠ 0 := by linarith
      field_simp
    have hc : z₂.re - s.re = x₂ * a := by
      rw [hx₂]; linear_combination (-(z₂.re - s.re)) * hab - b * hy + b * hy₂
    have hd : z₂.im - s.im = x₂ * b := by
      rw [hx₂]; linear_combination (-(z₂.im - s.im)) * hab + a * hy - a * hy₂
    have hpt : segPath z₁ z₂ ⟨τ, hτ0, hτ1⟩ = s := by
      rw [segPath_apply]
      apply Complex.ext
      · simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, Complex.sub_re, Complex.sub_im, zero_mul, sub_zero]
        linear_combination (1 - τ) * hz1re + τ * hc - a * hτ'
      · simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, Complex.sub_re, Complex.sub_im, zero_mul, add_zero]
        linear_combination (1 - τ) * hz1im + τ * hd - b * hτ'
    have := (hseg ⟨τ, hτ0, hτ1⟩).2
    rw [hpt] at this
    exact this hs
  · right; left
    refine ⟨mem_halfDisc_iff.2 ⟨hn2, lt_of_eq_of_lt' (y := y₂) ?_ hy⟩, ?_⟩
    · simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
      rw [hy₂]; ring
    obtain ⟨lam, hlam⟩ : ∃ lam, lam = y₂ / (2 * (1 - x₂)) := ⟨_, rfl⟩
    have hlam0 : 0 < lam := by rw [hlam]; apply div_pos <;> linarith
    have hlam' : lam * (2 * (1 - x₂)) = y₂ := by
      rw [hlam]; have : 1 - x₂ ≠ 0 := by linarith
      field_simp
    refine ⟨⟨a * lam - b, a + b * lam⟩, ?_, ?_, ?_⟩
    · refine mem_halfDisc_iff.2 ⟨hn1', lt_of_eq_of_lt' (y := r * lam) ?_ (by positivity)⟩
      simp only [hz1re, hz1im]
      linear_combination (r * lam) * hab
    · refine mem_halfDisc_iff.2 ⟨hnp, lt_of_eq_of_lt' (y := r / 2 * (lam + 1)) ?_
        (by positivity)⟩
      linear_combination (r / 2 * (lam + 1)) * hab
    · refine mem_halfDisc_iff.2 ⟨hn2, lt_of_eq_of_lt' (y := lam * x₂ + y₂) ?_ ?_⟩
      · rw [hx₂, hy₂]; ring
      · have : lam * x₂ + y₂ = lam * (2 - x₂) := by linear_combination -hlam'
        rw [this]; exact mul_pos hlam0 (by linarith)

private theorem inf_claim {R₀ r₁ x₂ y₂ kap : ℝ} (hR₀ : 0 < R₀) (hr : 4 * R₀ < r₁)
    (hk : kap * r₁ = 4 * R₀)
    (hseg : ∀ τ : ℝ, 0 ≤ τ → τ ≤ 1 →
      16 * R₀ ^ 2 < (r₁ + τ * (x₂ - r₁)) ^ 2 + (τ * y₂) ^ 2)
    (hx : x₂ ≤ R₀) (hy : 0 ≤ y₂) : R₀ < y₂ ∧ 2 * R₀ < kap * x₂ + y₂ := by
  have hr0 : 0 < r₁ := by linarith
  have hk0 : 0 < kap := by
    by_contra h
    have := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 h) hr0.le
    linarith
  rcases le_or_gt 0 x₂ with hx0 | hx0
  · have h1 := hseg 1 zero_le_one le_rfl
    have hy2 : 2 * R₀ < y₂ := by
      by_contra h
      have h' := not_lt.1 h
      nlinarith
    have := mul_nonneg hk0.le hx0
    constructor <;> linarith
  · obtain ⟨τ, hτ⟩ : ∃ τ, τ = r₁ / (r₁ - x₂) := ⟨_, rfl⟩
    have hτ0 : 0 < τ := by rw [hτ]; apply div_pos <;> linarith
    have hτ1 : τ ≤ 1 := by rw [hτ]; exact (div_le_one (by linarith)).2 (by linarith)
    have hτ' : τ * (r₁ - x₂) = r₁ := by
      rw [hτ]; have : r₁ - x₂ ≠ 0 := by linarith
      field_simp
    have h1 := hseg τ hτ0.le hτ1
    have h0 : r₁ + τ * (x₂ - r₁) = 0 := by linear_combination -hτ'
    rw [h0] at h1
    have h2 : 4 * R₀ < τ * y₂ := by
      by_contra h
      have h' := not_lt.1 h
      have := mul_nonneg hτ0.le hy
      nlinarith
    -- y₂ r₁ > 4R₀ (r₁ - x₂) = kap r₁ (r₁ - x₂)
    have h3 : kap * r₁ * (r₁ - x₂) < y₂ * r₁ := by
      have := mul_lt_mul_of_pos_right h2 (show 0 < r₁ - x₂ by linarith)
      rw [hk]
      calc 4 * R₀ * (r₁ - x₂) < τ * y₂ * (r₁ - x₂) := this
        _ = y₂ * r₁ := by linear_combination y₂ * hτ'
    have h4 : kap * (r₁ - x₂) < y₂ := by
      by_contra h
      have h' := not_lt.1 h
      have := mul_le_mul_of_nonneg_right h' hr0.le
      nlinarith
    have h5 : kap * x₂ < 0 := mul_neg_of_pos_of_neg hk0 hx0
    constructor <;> nlinarith

/-- **Covering the exterior of a disc.** -/
theorem cover_inf {R₀ : ℝ} (hR₀ : 0 < R₀) {z₁ : ℂ} (hz₁ : 4 * R₀ < ‖z₁‖) :
    ∃ v wp wm : ℂ, ‖v‖ = 1 ∧ z₁ ∈ halfPlane R₀ v ∧
      wp ∈ halfPlane R₀ v ∧ wp ∈ halfPlane R₀ (Complex.I * v) ∧
      wm ∈ halfPlane R₀ v ∧ wm ∈ halfPlane R₀ (-(Complex.I * v)) ∧
      ∀ z₂ : ℂ, (∀ t, 4 * R₀ < ‖segPath z₁ z₂ t‖) →
        z₂ ∈ halfPlane R₀ v ∨
        (z₂ ∈ halfPlane R₀ (Complex.I * v) ∧
          ∃ u : ℂ, ‖u‖ ≤ 2 ∧ z₁ ∈ halfPlane (2 * R₀) u ∧ wp ∈ halfPlane (2 * R₀) u ∧
            z₂ ∈ halfPlane (2 * R₀) u) ∨
        (z₂ ∈ halfPlane R₀ (-(Complex.I * v)) ∧
          ∃ u : ℂ, ‖u‖ ≤ 2 ∧ z₁ ∈ halfPlane (2 * R₀) u ∧ wm ∈ halfPlane (2 * R₀) u ∧
            z₂ ∈ halfPlane (2 * R₀) u) := by
  have hz0 : z₁ ≠ 0 := by
    rintro rfl
    rw [norm_zero] at hz₁; linarith
  obtain ⟨a, b, hab, hz1re, hz1im⟩ := exists_dir hz0
  generalize ‖z₁‖ = r₁ at hz₁ hz1re hz1im
  have hr0 : 0 < r₁ := by linarith
  obtain ⟨kap, hkap⟩ : ∃ k, k = 4 * R₀ / r₁ := ⟨_, rfl⟩
  have hk : kap * r₁ = 4 * R₀ := by rw [hkap]; field_simp
  have hk0 : 0 < kap := by rw [hkap]; positivity
  have hk1 : kap < 1 := by rw [hkap]; exact (div_lt_one hr0).2 hz₁
  have hnu : ∀ u : ℂ, u.re ^ 2 + u.im ^ 2 = kap ^ 2 + 1 → ‖u‖ ≤ 2 := by
    intro u hu
    refine le_of_pow_le_pow_left₀ (n := 2) (by norm_num) (by norm_num) ?_
    rw [norm_sq_eq, hu]; nlinarith
  refine ⟨⟨a, b⟩, ⟨r₁ * (a - b), r₁ * (a + b)⟩, ⟨r₁ * (a + b), r₁ * (b - a)⟩,
    norm_mk_eq_one hab, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine mem_halfPlane_iff.2 (lt_of_eq_of_lt' (y := r₁) ?_ (by linarith))
    simp only [hz1re, hz1im]
    linear_combination r₁ * hab
  · refine mem_halfPlane_iff.2 (lt_of_eq_of_lt' (y := r₁) ?_ (by linarith))
    linear_combination r₁ * hab
  · refine mem_halfPlane_iff.2 (lt_of_eq_of_lt' (y := r₁) ?_ (by linarith))
    simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
    linear_combination r₁ * hab
  · refine mem_halfPlane_iff.2 (lt_of_eq_of_lt' (y := r₁) ?_ (by linarith))
    linear_combination r₁ * hab
  · refine mem_halfPlane_iff.2 (lt_of_eq_of_lt' (y := r₁) ?_ (by linarith))
    simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.neg_re,
      Complex.neg_im]
    linear_combination r₁ * hab
  intro z₂ hseg
  obtain ⟨x₂, hx₂⟩ : ∃ x, x = z₂.re * a + z₂.im * b := ⟨_, rfl⟩
  obtain ⟨y₂, hy₂⟩ : ∃ y, y = z₂.im * a - z₂.re * b := ⟨_, rfl⟩
  have hseg' : ∀ τ : ℝ, 0 ≤ τ → τ ≤ 1 →
      16 * R₀ ^ 2 < (r₁ + τ * (x₂ - r₁)) ^ 2 + (τ * y₂) ^ 2 := by
    intro τ h0 h1
    have h := hseg ⟨τ, h0, h1⟩
    have h2 : (4 * R₀) ^ 2 < ‖segPath z₁ z₂ ⟨τ, h0, h1⟩‖ ^ 2 :=
      pow_lt_pow_left₀ h (by positivity) (by norm_num)
    rw [norm_sq_eq, segPath_apply] at h2
    simp only [Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re, Complex.sub_im, zero_mul, sub_zero,
      add_zero, hz1re, hz1im] at h2
    have e : (r₁ + τ * (x₂ - r₁)) ^ 2 + (τ * y₂) ^ 2
        = (r₁ * a + τ * (z₂.re - r₁ * a)) ^ 2 + (r₁ * b + τ * (z₂.im - r₁ * b)) ^ 2 := by
      rw [hx₂, hy₂]
      linear_combination
        (-(r₁ * (1 - τ)) * ((r₁ + τ * (z₂.re * a + z₂.im * b - r₁))
            + (r₁ * a + τ * (z₂.re - r₁ * a)) * a + (r₁ * b + τ * (z₂.im - r₁ * b)) * b)
          + ((r₁ * a + τ * (z₂.re - r₁ * a)) ^ 2 + (r₁ * b + τ * (z₂.im - r₁ * b)) ^ 2)) * hab
    rw [e]; linarith
  by_cases hx : R₀ < x₂
  · left
    exact mem_halfPlane_iff.2 (by simpa [hx₂] using hx)
  have hx' : x₂ ≤ R₀ := not_lt.1 hx
  rcases le_total 0 y₂ with hy | hy
  · right; left
    obtain ⟨c1, c2⟩ := inf_claim hR₀ hz₁ hk hseg' hx' hy
    refine ⟨mem_halfPlane_iff.2 (lt_of_eq_of_lt' (y := y₂) ?_ c1), ?_⟩
    · simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
      rw [hy₂]; ring
    refine ⟨⟨a * kap - b, a + b * kap⟩, hnu _ ?_, ?_, ?_, ?_⟩
    · linear_combination (kap ^ 2 + 1) * hab
    · refine mem_halfPlane_iff.2 (lt_of_eq_of_lt' (y := r₁ * kap) ?_ (by linarith))
      simp only [hz1re, hz1im]
      linear_combination (r₁ * kap) * hab
    · refine mem_halfPlane_iff.2 (lt_of_eq_of_lt' (y := r₁ * (kap + 1)) ?_ (by nlinarith))
      linear_combination (r₁ * (kap + 1)) * hab
    · refine mem_halfPlane_iff.2 (lt_of_eq_of_lt' (y := kap * x₂ + y₂) ?_ c2)
      rw [hx₂, hy₂]; ring
  · right; right
    obtain ⟨c1, c2⟩ := inf_claim (y₂ := -y₂) hR₀ hz₁ hk
      (fun τ h0 h1 => by have := hseg' τ h0 h1; rwa [show (τ * -y₂) ^ 2 = (τ * y₂) ^ 2 by ring])
      hx' (by linarith)
    refine ⟨mem_halfPlane_iff.2 (lt_of_eq_of_lt' (y := -y₂) ?_ c1), ?_⟩
    · simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.neg_re,
        Complex.neg_im]
      rw [hy₂]; ring
    refine ⟨⟨a * kap + b, b * kap - a⟩, hnu _ ?_, ?_, ?_, ?_⟩
    · linear_combination (kap ^ 2 + 1) * hab
    · refine mem_halfPlane_iff.2 (lt_of_eq_of_lt' (y := r₁ * kap) ?_ (by linarith))
      simp only [hz1re, hz1im]
      linear_combination (r₁ * kap) * hab
    · refine mem_halfPlane_iff.2 (lt_of_eq_of_lt' (y := r₁ * (kap + 1)) ?_ (by nlinarith))
      linear_combination (r₁ * (kap + 1)) * hab
    · refine mem_halfPlane_iff.2 (lt_of_eq_of_lt' (y := kap * x₂ + -y₂) ?_ c2)
      rw [hx₂, hy₂]; ring

end SemialgMoments.OneVar

end
end

#print axioms SemialgMoments.OneVar.cover_fin
#print axioms SemialgMoments.OneVar.cover_inf
