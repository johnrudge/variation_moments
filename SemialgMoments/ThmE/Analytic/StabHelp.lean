module

public import SemialgMoments.ThmE.Analytic.ODECont
public import SemialgMoments.ThmE.Analytic.CertGen

/-!
# Helpers for the stability step of Lemma special

Polynomials with varying coefficients converge uniformly on discs; quotients with denominators
bounded below converge; determinants of germs are germs of determinants; a nonzero germ of a
function holomorphic on a disc is nonzero somewhere on the disc.
-/

@[expose] public section
noncomputable section

open Filter Topology Set Metric Complex
open scoped Classical PowerSeries

namespace SemialgMoments.ThmE.Analytic

open SemialgMoments.Monodromy SemialgMoments.PSEval

/-! ### Polynomials with given coefficients -/

/-- The polynomial with coefficient vector `a`. -/
def polyOf {d : ℕ} (a : Fin (d + 1) → ℂ) : Polynomial ℂ :=
  ∑ j, Polynomial.C (a j) * Polynomial.X ^ (j : ℕ)

theorem polyOf_eval {d : ℕ} (a : Fin (d + 1) → ℂ) (w : ℂ) :
    (polyOf a).eval w = ∑ j, a j * w ^ (j : ℕ) := by
  simp [polyOf, Polynomial.eval_finsetSum]

theorem polyOf_coeff {d : ℕ} (a : Fin (d + 1) → ℂ) (j : Fin (d + 1)) :
    (polyOf a).coeff j = a j := by
  simp only [polyOf, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single j]
  · simp
  · intro b _ hb; rw [ite_eq_right (fun h => hb (Fin.ext h.symm))]
  · simp

theorem polyOf_ne_zero {d : ℕ} {a : Fin (d + 1) → ℂ} (ha : a ≠ 0) : polyOf a ≠ 0 := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 ha
  intro h; apply hj; rw [← polyOf_coeff a j, h]; simp

theorem norm_polyOf_sub_le {d : ℕ} (a b : Fin (d + 1) → ℂ) {B : ℝ} (hB : 0 ≤ B) {w : ℂ}
    (hw : ‖w‖ ≤ B) : ‖(polyOf a).eval w - (polyOf b).eval w‖ ≤ ∑ j, ‖a j - b j‖ * B ^ (j : ℕ) := by
  rw [polyOf_eval, polyOf_eval, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [← sub_mul, norm_mul, norm_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hw _) (norm_nonneg _)

theorem tendsto_unif_polyOf {d : ℕ} {V : Type*} {l : Filter V} {a : V → Fin (d + 1) → ℂ}
    {a₀ : Fin (d + 1) → ℂ} (ha : Tendsto a l (𝓝 a₀)) {B : ℝ} (hB : 0 ≤ B) :
    ∀ ε > 0, ∀ᶠ z in l, ∀ w : ℂ, ‖w‖ ≤ B → ‖(polyOf (a z)).eval w - (polyOf a₀).eval w‖ ≤ ε := by
  intro ε hε
  have h : Tendsto (fun z => ∑ j, ‖a z j - a₀ j‖ * B ^ (j : ℕ)) l (𝓝 0) := by
    have := tendsto_finsetSum (s := Finset.univ) fun j (_ : j ∈ Finset.univ) =>
      (((continuous_apply j).tendsto a₀).comp ha |>.sub_const (a₀ j) |>.norm.mul_const
        (B ^ (j : ℕ)))
    simpa using this
  filter_upwards [h.eventually (ge_mem_nhds hε)] with z hz w hw
  exact (norm_polyOf_sub_le _ _ hB hw).trans hz

theorem norm_div_sub_div_le {a b a₀ b₀ : ℂ} (hb : b ≠ 0) (hb₀ : b₀ ≠ 0) :
    ‖a / b - a₀ / b₀‖ ≤ (‖a - a₀‖ * ‖b₀‖ + ‖a₀‖ * ‖b₀ - b‖) / (‖b‖ * ‖b₀‖) := by
  rw [div_sub_div _ _ hb hb₀, norm_div, norm_mul]
  gcongr
  calc ‖a * b₀ - b * a₀‖ = ‖(a - a₀) * b₀ + a₀ * (b₀ - b)‖ := by ring_nf
    _ ≤ ‖a - a₀‖ * ‖b₀‖ + ‖a₀‖ * ‖b₀ - b‖ := by
        refine (norm_add_le _ _).trans ?_; rw [norm_mul, norm_mul]

/-- A positive lower bound for finitely many positive numbers. -/
theorem exists_pos_le {α : Type*} [Fintype α] (r : α → ℝ) (hr : ∀ a, 0 < r a) :
    ∃ r₀ > 0, ∀ a, r₀ ≤ r a := by
  have hs : 0 ≤ ∑ a, (r a)⁻¹ := Finset.sum_nonneg fun a _ => (inv_pos.2 (hr a)).le
  refine ⟨(1 + ∑ a, (r a)⁻¹)⁻¹, by positivity, fun a => ?_⟩
  have h1 : (r a)⁻¹ ≤ 1 + ∑ b, (r b)⁻¹ := by
    have := Finset.single_le_sum (f := fun b => (r b)⁻¹) (fun b _ => (inv_pos.2 (hr b)).le)
      (Finset.mem_univ a)
    linarith
  calc (1 + ∑ b, (r b)⁻¹)⁻¹ ≤ ((r a)⁻¹)⁻¹ := inv_anti₀ (inv_pos.2 (hr a)) h1
    _ = r a := inv_inv _

/-! ### Germs -/

variable {S : Set ℂ} {t₀ : ℂ}

theorem rep_det {κ : Type} [Fintype κ] (M : Matrix κ κ (O S t₀)) (G : κ → κ → ℂ → ℂ)
    (hG : ∀ i j, rep (M i j) =ᶠ[𝓝 t₀] G i j) :
    rep M.det =ᶠ[𝓝 t₀] fun w => (Matrix.of fun i j => G i j w).det := by
  apply Germ.coe_eq.1
  rw [rep_coe]
  have h1 : ((M.det : O S t₀) : Germ (𝓝 t₀) ℂ) = ((O S t₀).subtype.mapMatrix M).det :=
    RingHom.map_det (O S t₀).subtype M
  have h2 : (O S t₀).subtype.mapMatrix M = (Germ.coeRingHom (𝓝 t₀)).mapMatrix
      (Matrix.of fun i j => G i j) := by
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Subring.coe_subtype, Matrix.of_apply]
    rw [← rep_coe (M i j)]
    exact Germ.coe_eq.2 (hG i j)
  rw [h1, h2, ← RingHom.map_det]
  show ((Matrix.of fun i j => G i j).det : Germ (𝓝 t₀) ℂ) = _
  congr 1
  funext w
  have := RingHom.map_det (Pi.evalRingHom (fun _ : ℂ => ℂ) w) (Matrix.of fun i j => G i j)
  exact this.trans (congrArg Matrix.det (by ext i j; rfl))

/-- A nonzero germ of a function holomorphic on a disc is nonzero somewhere on the disc. -/
theorem exists_ne_zero_of_germ {φ : O S t₀} (hφ : φ ≠ 0) {W : ℂ → ℂ} {r : ℝ}
    (hW : AnalyticOnNhd ℂ W (ball t₀ r)) (hr : 0 < r) (h : rep φ =ᶠ[𝓝 t₀] W) :
    ∃ t₂ ∈ ball t₀ r, W t₂ ≠ 0 := by
  by_contra hcon
  push Not at hcon
  apply hφ
  have : rep φ =ᶠ[𝓝 t₀] 0 := by
    filter_upwards [h, ball_mem_nhds t₀ hr] with w hw hwb
    rw [hw, hcon w hwb]; rfl
  apply Subtype.ext
  rw [← rep_coe φ]
  exact Germ.coe_eq.2 this

/-- Conversely a germ which is nonzero at some point of the disc is nonzero. -/
theorem ne_zero_of_germ {φ : O S t₀} {W : ℂ → ℂ} {r : ℝ}
    (hW : AnalyticOnNhd ℂ W (ball t₀ r)) (h : rep φ =ᶠ[𝓝 t₀] W) {t₂ : ℂ} (ht₂ : t₂ ∈ ball t₀ r)
    (hW₂ : W t₂ ≠ 0) : φ ≠ 0 := by
  intro h0
  have hr : 0 < r := lt_of_le_of_lt dist_nonneg ht₂
  have hz : W =ᶠ[𝓝 t₀] 0 := by
    have : rep φ =ᶠ[𝓝 t₀] 0 := by
      rw [h0]; exact Germ.coe_eq.1 (rep_coe 0)
    exact h.symm.trans this
  exact hW₂ (hW.eqOn_zero_of_preconnected_of_eventuallyEq_zero (convex_ball t₀ r).isPreconnected
    (mem_ball_self hr) hz ht₂)

end SemialgMoments.ThmE.Analytic
