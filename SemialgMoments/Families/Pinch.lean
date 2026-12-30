module

public import SemialgMoments.Families.Smooth2

/-!
# The pinch: making boundaries face-adapted

For `0 < δ ≤ 1/8` the smooth map `fz δ : ℂ → ℂ` is `0` on the disc `|z| ≤ δ`, `1` on the disc
`|z - 1| ≤ δ`, and moves points by at most `2δ`. Applied to each étale coordinate `z_j` it gives
the smooth homotopy `pinchV δ t` of `ℂ^N`, linear in `t`, which preserves every face
`{z_j = 0}`, `{z_j = 1}`.

`PRetr 𝔇 S V`: a smooth map retracting an open `V` onto `S`, the identity on `S ∩ V`, preserving
each face.

**`inFace_pinch`**: a cube in `D` of diameter `≤ δ` is carried by `π ∘ pinchV δ 1` into one face.
This is the device which replaces the local cones of Appendix A.1 of the manuscript.
-/

@[expose] public section
noncomputable section

open Set Filter Topology Metric
open scoped ContDiff

namespace SemialgMoments.ArithVar.VarN.RayTop.Sing

open CubeDatum TrivChains

/-! ## The scalar pinch -/

/-- `0` for `r ≤ δ²`, `1` for `r ≥ 4δ²`. -/
def bet (δ r : ℝ) : ℝ := Real.smoothTransition ((r - δ ^ 2) / (3 * δ ^ 2))

theorem bet_eq_zero {δ r : ℝ} (hδ : 0 < δ) (hr : r ≤ δ ^ 2) : bet δ r = 0 :=
  Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))

theorem bet_eq_one {δ r : ℝ} (hδ : 0 < δ) (hr : 4 * δ ^ 2 ≤ r) : bet δ r = 1 := by
  refine Real.smoothTransition.one_of_one_le ?_
  rw [le_div_iff₀ (by positivity)]; linarith

theorem bet_nonneg (δ r : ℝ) : 0 ≤ bet δ r := Real.smoothTransition.nonneg _
theorem bet_le_one (δ r : ℝ) : bet δ r ≤ 1 := Real.smoothTransition.le_one _

theorem contDiff_bet (δ : ℝ) : ContDiff ℝ ∞ (bet δ) :=
  Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)

/-- `0` near `0`, the identity away from `0`. -/
def gz (δ : ℝ) (z : ℂ) : ℂ := (bet δ (‖z‖ ^ 2) : ℂ) * z

/-- **The scalar pinch.** -/
def fz (δ : ℝ) (z : ℂ) : ℂ := 1 + (bet δ (‖z - 1‖ ^ 2) : ℂ) * (gz δ z - 1)

theorem contDiff_ofReal_comp {f : ℂ → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ fun z => (f z : ℂ) :=
  Complex.ofRealCLM.contDiff.comp hf

theorem contDiff_gz (δ : ℝ) : ContDiff ℝ ∞ (gz δ) :=
  (contDiff_ofReal_comp ((contDiff_bet δ).comp (contDiff_norm_sq ℝ))).mul contDiff_id

theorem contDiff_fz (δ : ℝ) : ContDiff ℝ ∞ (fz δ) :=
  contDiff_const.add ((contDiff_ofReal_comp ((contDiff_bet δ).comp
    ((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)))).mul
    ((contDiff_gz δ).sub contDiff_const))

variable {δ : ℝ}

theorem gz_eq_zero (hδ : 0 < δ) {z : ℂ} (hz : ‖z‖ ≤ δ) : gz δ z = 0 := by
  rw [gz, bet_eq_zero hδ (pow_le_pow_left₀ (norm_nonneg _) hz 2)]; simp

theorem gz_eq_self (hδ : 0 < δ) {z : ℂ} (hz : 2 * δ ≤ ‖z‖) : gz δ z = z := by
  rw [gz, bet_eq_one hδ (by nlinarith)]; simp

theorem fz_eq_zero (hδ : 0 < δ) (hδ' : δ ≤ 1 / 8) {z : ℂ} (hz : ‖z‖ ≤ δ) : fz δ z = 0 := by
  have h1 : 2 * δ ≤ ‖z - 1‖ := by
    have := norm_sub_norm_le (1 : ℂ) z
    rw [norm_one, norm_sub_rev] at this
    linarith
  rw [fz, bet_eq_one hδ (by nlinarith), gz_eq_zero hδ hz]; simp

theorem fz_eq_one (hδ : 0 < δ) {z : ℂ} (hz : ‖z - 1‖ ≤ δ) : fz δ z = 1 := by
  rw [fz, bet_eq_zero hδ (pow_le_pow_left₀ (norm_nonneg _) hz 2)]; simp

theorem fz_zero (hδ : 0 < δ) (hδ' : δ ≤ 1 / 8) : fz δ 0 = 0 := fz_eq_zero hδ hδ' (by simp; linarith)

theorem fz_one (hδ : 0 < δ) : fz δ 1 = 1 := fz_eq_one hδ (by simp; linarith)

theorem norm_fz_sub_le (hδ : 0 < δ) (hδ' : δ ≤ 1 / 8) (z : ℂ) : ‖fz δ z - z‖ ≤ 2 * δ := by
  have hb0 := bet_nonneg δ (‖z - 1‖ ^ 2)
  have hb1 := bet_le_one δ (‖z - 1‖ ^ 2)
  have hc0 := bet_nonneg δ (‖z‖ ^ 2)
  have hc1 := bet_le_one δ (‖z‖ ^ 2)
  by_cases h1 : 2 * δ ≤ ‖z - 1‖
  · -- away from `1`
    rw [fz, bet_eq_one hδ (by nlinarith)]
    simp only [Complex.ofReal_one, one_mul, add_sub_cancel]
    by_cases h0 : 2 * δ ≤ ‖z‖
    · rw [gz_eq_self hδ h0, sub_self, norm_zero]; positivity
    · push Not at h0
      rw [gz, show (bet δ (‖z‖ ^ 2) : ℂ) * z - z = ((bet δ (‖z‖ ^ 2) - 1 : ℝ) : ℂ) * z by
        push_cast; ring, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonpos (by linarith)]
      nlinarith [norm_nonneg z]
  · -- near `1`
    push Not at h1
    have h0 : 2 * δ ≤ ‖z‖ := by
      have := norm_sub_norm_le (1 : ℂ) (1 - z)
      rw [norm_one, sub_sub_cancel, ← norm_neg, neg_sub] at this
      linarith
    rw [fz, gz_eq_self hδ h0, show (1 : ℂ) + (bet δ (‖z - 1‖ ^ 2) : ℂ) * (z - 1) - z =
      ((1 - bet δ (‖z - 1‖ ^ 2) : ℝ) : ℂ) * (1 - z) by push_cast; ring, norm_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith), norm_sub_rev (1 : ℂ) z]
    nlinarith [norm_nonneg (z - 1)]

/-! ## The pinch homotopy on `ℂ^N` -/

variable (𝔇 : CubeDatum)

/-- **The pinch homotopy**: each étale coordinate `z_j` is moved to `z_j + t (fz z_j - z_j)`. -/
def pinchV (δ t : ℝ) (y : Fin 𝔇.N → ℂ) : Fin 𝔇.N → ℂ :=
  fun m => if (m : ℕ) < 𝔇.q + 1 then y m + (t : ℂ) * (fz δ (y m) - y m) else y m

variable {𝔇}

theorem z_pinchV (δ t : ℝ) (y : Fin 𝔇.N → ℂ) (j : Fin (𝔇.q + 1)) :
    𝔇.z (pinchV 𝔇 δ t y) j = 𝔇.z y j + (t : ℂ) * (fz δ (𝔇.z y j) - 𝔇.z y j) := by
  simp only [CubeDatum.z, pinchV, Fin.val_castAdd, j.2, ite_true]

theorem pinchV_zero (δ : ℝ) (y : Fin 𝔇.N → ℂ) : pinchV 𝔇 δ 0 y = y := by
  funext m; simp [pinchV]

/-- `pinchV` is affine in `t`. -/
theorem pinchV_eq_segment (δ t : ℝ) (y : Fin 𝔇.N → ℂ) :
    pinchV 𝔇 δ t y = (1 - t) • y + t • pinchV 𝔇 δ 1 y := by
  funext m
  simp only [pinchV, Pi.add_apply, Pi.smul_apply, Complex.real_smul]
  split_ifs <;> push_cast <;> ring

theorem contDiff_pinchV (δ : ℝ) : ContDiff ℝ ∞ fun p : ℝ × (Fin 𝔇.N → ℂ) => pinchV 𝔇 δ p.1 p.2 := by
  refine contDiff_pi.2 fun m => ?_
  simp only [pinchV]
  split_ifs
  · have hy : ContDiff ℝ ∞ fun p : ℝ × (Fin 𝔇.N → ℂ) => p.2 m :=
      (contDiff_apply ℝ ℂ m).comp contDiff_snd
    have h1 : ContDiff ℝ ∞ fun p : ℝ × (Fin 𝔇.N → ℂ) => ((p.1 : ℝ) : ℂ) :=
      Complex.ofRealCLM.contDiff.comp contDiff_fst
    have h2 : ContDiff ℝ ∞ fun p : ℝ × (Fin 𝔇.N → ℂ) => fz δ (p.2 m) - p.2 m :=
      ((contDiff_fz δ).comp hy).sub hy
    exact hy.add (h1.mul h2)
  · exact (contDiff_apply ℝ ℂ m).comp contDiff_snd

theorem contDiff_pinchV_one (δ : ℝ) : ContDiff ℝ ∞ (pinchV 𝔇 δ 1) :=
  (contDiff_pinchV δ).comp (contDiff_const.prodMk contDiff_id)

theorem norm_pinchV_sub_le (hδ : 0 < δ) (hδ' : δ ≤ 1 / 8) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (y : Fin 𝔇.N → ℂ) : ‖pinchV 𝔇 δ t y - y‖ ≤ 2 * δ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun m => ?_
  simp only [pinchV, Pi.sub_apply]
  split_ifs
  · rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
    nlinarith [norm_fz_sub_le hδ hδ' (y m), norm_nonneg (fz δ (y m) - y m), ht.2]
  · simp; positivity

theorem dist_pinchV_le (hδ : 0 < δ) (hδ' : δ ≤ 1 / 8) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (y : Fin 𝔇.N → ℂ) : dist (pinchV 𝔇 δ t y) y ≤ 2 * δ := by
  rw [dist_eq_norm]; exact norm_pinchV_sub_le hδ hδ' ht y

/-- The pinch preserves every face. -/
theorem z_pinchV_of_face (hδ : 0 < δ) (hδ' : δ ≤ 1 / 8) (t : ℝ) {y : Fin 𝔇.N → ℂ}
    {j : Fin (𝔇.q + 1)} {ε : ℂ} (hε : ε = 0 ∨ ε = 1) (hy : 𝔇.z y j = ε) :
    𝔇.z (pinchV 𝔇 δ t y) j = ε := by
  rw [z_pinchV, hy]
  rcases hε with rfl | rfl
  · rw [fz_zero hδ hδ']; ring
  · rw [fz_one hδ]; ring

/-- At time one the pinch collapses the `δ`-discs around `0` and `1`. -/
theorem z_pinchV_one_of_near (hδ : 0 < δ) (hδ' : δ ≤ 1 / 8) {y : Fin 𝔇.N → ℂ}
    {j : Fin (𝔇.q + 1)} {ε : ℂ} (hε : ε = 0 ∨ ε = 1) (hy : ‖𝔇.z y j - ε‖ ≤ δ) :
    𝔇.z (pinchV 𝔇 δ 1 y) j = ε := by
  rw [z_pinchV]
  rcases hε with rfl | rfl
  · rw [sub_zero] at hy; rw [fz_eq_zero hδ hδ' hy]; push_cast; ring
  · rw [fz_eq_one hδ hy]; push_cast; ring

/-! ## Retractions onto a set -/

variable (𝔇) in
/-- A smooth map retracting an open `V` onto `S`, the identity on `S ∩ V`, preserving each face. -/
structure PRetr (S V : Set (Fin 𝔇.N → ℂ)) where
  π : (Fin 𝔇.N → ℂ) → (Fin 𝔇.N → ℂ)
  smooth : ContDiff ℝ (⊤ : ℕ∞) π
  isOpen : IsOpen V
  mem : ∀ y ∈ V, π y ∈ S
  id : ∀ y ∈ V, y ∈ S → π y = y
  face : ∀ y ∈ V, ∀ j (ε : ℂ), (ε = 0 ∨ ε = 1) → 𝔇.z y j = ε → 𝔇.z (π y) j = ε

/-- A face-preserving retraction onto `F_s` is one. -/
def FaceRetr.toPRetr {s : ℂ} {V : Set (Fin 𝔇.N → ℂ)} (R : FaceRetr 𝔇 s V) : PRetr 𝔇 (𝔇.F s) V :=
  ⟨R.π, R.smooth, R.isOpen, R.mem, R.id, R.face⟩

/-- A point of `Y` in some face is in `D`. -/
theorem mem_D_of_face {y : Fin 𝔇.N → ℂ} (hy : y ∈ 𝔇.Y) {j : Fin (𝔇.q + 1)} {ε : ℂ}
    (hε : ε = 0 ∨ ε = 1) (hz : 𝔇.z y j = ε) : y ∈ 𝔇.D :=
  ⟨hy, j, by rcases hε with rfl | rfl <;> simp [hz]⟩

/-- **The pinch makes small cubes of `D` face-adapted.** -/
theorem inFace_pinch {S V : Set (Fin 𝔇.N → ℂ)} (R : PRetr 𝔇 S V) (hδ : 0 < δ) (hδ' : δ ≤ 1 / 8)
    {q : ℕ} {c : Cub q 𝔇.N} (hcD : ∀ x ∈ cube q, c x ∈ 𝔇.D)
    (hdiam : ∀ x ∈ cube q, ∀ x' ∈ cube q, dist (c x) (c x') ≤ δ)
    (hV : ∀ x ∈ cube q, pinchV 𝔇 δ 1 (c x) ∈ V) :
    InFace 𝔇 (R.π ∘ (pinchV 𝔇 δ 1 ∘ c)) := by
  have h0 : (0 : Fin q → ℝ) ∈ cube q := ⟨le_rfl, fun _ => zero_le_one⟩
  obtain ⟨-, j, hj⟩ := hcD 0 h0
  set ε : ℂ := 𝔇.z (c 0) j with hεdef
  have hε : ε = 0 ∨ ε = 1 := hj
  refine ⟨j, ε, hε, fun x hx => ?_⟩
  have hnear : ‖𝔇.z (c x) j - ε‖ ≤ δ := by
    calc ‖𝔇.z (c x) j - ε‖ = ‖(c x - c 0) (Fin.castAdd 𝔇.k j)‖ := rfl
      _ ≤ ‖c x - c 0‖ := norm_le_pi_norm _ _
      _ = dist (c x) (c 0) := (dist_eq_norm _ _).symm
      _ ≤ δ := hdiam x hx 0 h0
  exact R.face _ (hV x hx) j ε hε (z_pinchV_one_of_near hδ hδ' hε hnear)

end SemialgMoments.ArithVar.VarN.RayTop.Sing
