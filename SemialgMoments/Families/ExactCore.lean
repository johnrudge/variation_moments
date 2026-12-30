module

public import SemialgMoments.Families.GoodW
public import SemialgMoments.Families.MonoEM

/-!
# The exact case of the monomial core

If `u = t^δ V(X)` after splitting the coordinates into `X` (where `d = 0`) and `t` (where
`d > 0`), with `V` depending only on `X`, and the weight is an absolutely convergent monomial
series of radius `R > 1`, then `(u, w)` is good (`goodW_exact`), by the exact-monomial core
`em_core`.
-/

@[expose] public section
noncomputable section

open Complex Filter Topology Set MeasureTheory
open OAI.NumberTheory.Transcendence Geo Rect Problem26

namespace SemialgMoments.ArithVar

open MonoDens

variable {N m k : ℕ}

/-- Joining the two groups of coordinates. -/
def join (e : Fin N ≃ Fin m ⊕ Fin (k + 1)) :
    (Fin m → ℝ) × (Fin (k + 1) → ℝ) ≃ᵐ (Fin N → ℝ) :=
  (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin m ⊕ Fin (k + 1) => ℝ)).symm.trans
    (MeasurableEquiv.piCongrLeft (fun _ => ℝ) e.symm)

theorem join_apply (e : Fin N ≃ Fin m ⊕ Fin (k + 1)) (p : (Fin m → ℝ) × (Fin (k + 1) → ℝ))
    (i : Fin N) : join e p i = Sum.elim p.1 p.2 (e i) := by
  simp only [join, MeasurableEquiv.trans_apply]
  rw [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_eq_cast]
  rcases h : e i with a | b <;> simp [h, MeasurableEquiv.coe_sumPiEquivProdPi_symm]

theorem join_mp (e : Fin N ≃ Fin m ⊕ Fin (k + 1)) :
    MeasurePreserving (join e) (volume.prod volume) volume :=
  (volume_measurePreserving_piCongrLeft (fun _ => ℝ) e.symm).comp
    (volume_measurePreserving_sumPiEquivProdPi_symm (fun _ : Fin m ⊕ Fin (k + 1) => ℝ))

theorem join_preimage_box (e : Fin N ≃ Fin m ⊕ Fin (k + 1)) :
    join e ⁻¹' box = cube m ×ˢ cube (k + 1) := by
  ext p
  simp only [mem_preimage, mem_box, join_apply, mem_prod, cube, mem_univ_pi]
  constructor
  · intro h
    exact ⟨fun a => by simpa using h (e.symm (.inl a)), fun b => by simpa using h (e.symm (.inr b))⟩
  · rintro ⟨h1, h2⟩ i
    rcases e i with a | b
    · exact h1 a
    · exact h2 b

/-- Fubini over the two groups of coordinates. -/
theorem box_fubini (e : Fin N ≃ Fin m ⊕ Fin (k + 1)) {f : BoxSpace N → ℂ}
    (hf : IntegrableOn f box) :
    ∫ x in box, f x = ∫ X in cube m, ∫ t in cube (k + 1), f (join e (X, t)) := by
  have h1 := (join_mp e).setIntegral_preimage_emb (join e).measurableEmbedding f box
  rw [← h1, join_preimage_box]
  have hi : IntegrableOn (f ∘ join e) (cube m ×ˢ cube (k + 1)) (volume.prod volume) := by
    rw [← join_preimage_box]
    exact ((join_mp e).integrableOn_comp_preimage (join e).measurableEmbedding).2 hf
  exact setIntegral_prod (fun p => f (join e p)) hi

theorem prod_join (e : Fin N ≃ Fin m ⊕ Fin (k + 1)) {M : Type*} [CommMonoid M]
    (g : Fin N → ℝ → M) (p : (Fin m → ℝ) × (Fin (k + 1) → ℝ)) :
    ∏ i, g i (join e p i) =
      (∏ a, g (e.symm (.inl a)) (p.1 a)) * ∏ b, g (e.symm (.inr b)) (p.2 b) := by
  rw [← e.symm.prod_comp, Fintype.prod_sum_type]
  simp [join_apply]

theorem sum_join (e : Fin N ≃ Fin m ⊕ Fin (k + 1)) (g : Fin N → ℕ) :
    ∑ i, g i = (∑ a, g (e.symm (.inl a))) + ∑ b, g (e.symm (.inr b)) := by
  rw [← e.symm.sum_comp, Fintype.sum_sum_type]

/-- Clamping into `[0, 1]`. -/
def clamp (x : ℝ) : ℝ := max 0 (min 1 x)

theorem clamp_of_mem {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) : clamp x = x := by
  rw [clamp, min_eq_right hx.2.le, max_eq_right hx.1.le]

theorem abs_clamp_le (x : ℝ) : |clamp x| ≤ 1 := by
  rw [clamp, abs_of_nonneg (le_max_left _ _)]
  exact max_le zero_le_one (min_le_left _ _)

/-- The multi-index assembled from the two groups. -/
def gam (e : Fin N ≃ Fin m ⊕ Fin (k + 1)) (β : Fin m → ℕ) (α : Fin (k + 1) → ℕ) : Fin N → ℕ :=
  fun i => Sum.elim β α (e i)

/-- Splitting multi-indices. -/
def gamEquiv (e : Fin N ≃ Fin m ⊕ Fin (k + 1)) :
    (Fin N → ℕ) ≃ (Fin (k + 1) → ℕ) × (Fin m → ℕ) where
  toFun γ := (fun b => γ (e.symm (.inr b)), fun a => γ (e.symm (.inl a)))
  invFun p := gam e p.2 p.1
  left_inv γ := by
    funext i; simp only [gam]
    rcases h : e i with a | b <;> simp only [Sum.elim_inl, Sum.elim_inr] <;>
      rw [← h, Equiv.symm_apply_apply]
  right_inv p := by ext <;> simp [gam]

theorem gam_sum (e : Fin N ≃ Fin m ⊕ Fin (k + 1)) (β : Fin m → ℕ) (α : Fin (k + 1) → ℕ) :
    ∑ i, gam e β α i = ∑ b, α b + ∑ a, β a := by
  rw [sum_join e, add_comm]; simp [gam]

/-- The coefficient functions of the weight in the `t`-variables. -/
def cX (e : Fin N ≃ Fin m ⊕ Fin (k + 1)) (a : (Fin N → ℕ) → ℂ) (α : Fin (k + 1) → ℕ)
    (X : Fin m → ℝ) : ℂ :=
  ∑' β, a (gam e β α) * ∏ j, ((clamp (X j) : ℝ) : ℂ) ^ β j

section coeff

variable (e : Fin N ≃ Fin m ⊕ Fin (k + 1)) {a : (Fin N → ℕ) → ℂ} {R : ℝ} (hR : 1 < R)
  (ha : Summable fun γ => ‖a γ‖ * R ^ (∑ i, γ i))

include ha in
theorem summable_pairs :
    Summable fun p : (Fin (k + 1) → ℕ) × (Fin m → ℕ) =>
      ‖a (gam e p.2 p.1)‖ * R ^ (∑ b, p.1 b + ∑ j, p.2 j) := by
  rw [← (gamEquiv e).summable_iff]
  refine ha.congr fun γ => ?_
  simp only [Function.comp_apply]
  have h := (gamEquiv e).left_inv γ
  simp only [gamEquiv, Equiv.coe_fn_symm_mk, Equiv.coe_fn_mk] at h ⊢
  rw [h, sum_join e γ, add_comm]

include hR ha in
theorem summable_inner (α : Fin (k + 1) → ℕ) :
    Summable fun β : Fin m → ℕ => ‖a (gam e β α)‖ :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun β => le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ hR.le))
    ((summable_pairs e ha).prod_factor α)

include hR ha in
theorem inner_le (α : Fin (k + 1) → ℕ) :
    ∑' β : Fin m → ℕ, ‖a (gam e β α)‖ ≤
      (∑' γ, ‖a γ‖ * R ^ (∑ i, γ i)) * R⁻¹ ^ (∑ b, α b) := by
  have hR0 : 0 < R := zero_lt_one.trans hR
  have hP := summable_pairs e ha
  have h1 : ∑' β : Fin m → ℕ, ‖a (gam e β α)‖ * R ^ (∑ b, α b + ∑ j, β j) ≤
      ∑' γ, ‖a γ‖ * R ^ (∑ i, γ i) := by
    have hle := Summable.tsum_le_tsum_of_inj
      (f := fun β : Fin m → ℕ => ‖a (gam e β α)‖ * R ^ (∑ b, α b + ∑ j, β j))
      (g := fun p : (Fin (k + 1) → ℕ) × (Fin m → ℕ) =>
        ‖a (gam e p.2 p.1)‖ * R ^ (∑ b, p.1 b + ∑ j, p.2 j))
      (fun β : Fin m → ℕ => (α, β))
      (fun _ _ h => (Prod.ext_iff.1 h).2)
      (fun p _ => mul_nonneg (norm_nonneg _) (pow_nonneg hR0.le _)) (fun β => le_rfl)
      (hP.prod_factor α) hP
    refine hle.trans (le_of_eq ?_)
    rw [← (gamEquiv e).symm.tsum_eq]
    refine tsum_congr fun p => ?_
    have h := (gamEquiv e).right_inv p
    simp only [gamEquiv, Equiv.coe_fn_symm_mk, Equiv.coe_fn_mk] at h ⊢
    rw [gam_sum]
  have h2 : ∑' β : Fin m → ℕ, ‖a (gam e β α)‖ ≤
      (∑' β : Fin m → ℕ, ‖a (gam e β α)‖ * R ^ (∑ b, α b + ∑ j, β j)) * R⁻¹ ^ (∑ b, α b) := by
    rw [← tsum_mul_right]
    refine Summable.tsum_le_tsum (fun β => ?_) (summable_inner e hR ha α)
      ((hP.prod_factor α).mul_right _)
    rw [pow_add, inv_pow]
    have : 1 ≤ R ^ (∑ j, β j) := one_le_pow₀ hR.le
    have hpos : 0 < R ^ (∑ b, α b) := by positivity
    calc ‖a (gam e β α)‖ ≤ ‖a (gam e β α)‖ * R ^ (∑ j, β j) :=
          le_mul_of_one_le_right (norm_nonneg _) this
      _ = ‖a (gam e β α)‖ * (R ^ (∑ b, α b) * R ^ (∑ j, β j)) * (R ^ (∑ b, α b))⁻¹ := by
          field_simp
  exact h2.trans (mul_le_mul_of_nonneg_right h1 (by positivity))

include hR ha in
theorem cX_le (α : Fin (k + 1) → ℕ) (X : Fin m → ℝ) :
    ‖cX e a α X‖ ≤ (∑' γ, ‖a γ‖ * R ^ (∑ i, γ i)) * R⁻¹ ^ (∑ b, α b) := by
  refine le_trans ?_ (inner_le e hR ha α)
  refine (norm_tsum_le_tsum_norm ?_).trans (Summable.tsum_le_tsum (fun β => ?_) ?_
    (summable_inner e hR ha α))
  · refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun β => ?_) (summable_inner e hR ha α)
    rw [norm_mul]
    refine mul_le_of_le_one_right (norm_nonneg _) ?_
    rw [norm_prod]
    exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun j _ => by
      rw [norm_pow, Complex.norm_real, Real.norm_eq_abs]
      exact pow_le_one₀ (abs_nonneg _) (abs_clamp_le _)
  · rw [norm_mul]
    refine mul_le_of_le_one_right (norm_nonneg _) ?_
    rw [norm_prod]
    exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun j _ => by
      rw [norm_pow, Complex.norm_real, Real.norm_eq_abs]
      exact pow_le_one₀ (abs_nonneg _) (abs_clamp_le _)
  · refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun β => ?_) (summable_inner e hR ha α)
    rw [norm_mul]
    refine mul_le_of_le_one_right (norm_nonneg _) ?_
    rw [norm_prod]
    exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun j _ => by
      rw [norm_pow, Complex.norm_real, Real.norm_eq_abs]
      exact pow_le_one₀ (abs_nonneg _) (abs_clamp_le _)

end coeff

theorem norm_clampMono_le (β : Fin m → ℕ) (X : Fin m → ℝ) :
    ‖∏ j, ((clamp (X j) : ℝ) : ℂ) ^ β j‖ ≤ 1 := by
  rw [norm_prod]
  exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun j _ => by
    rw [norm_pow, Complex.norm_real, Real.norm_eq_abs]
    exact pow_le_one₀ (abs_nonneg _) (abs_clamp_le _)

theorem measurable_clamp : Measurable clamp :=
  (continuous_const.max (continuous_const.min continuous_id)).measurable

section coeff2

variable (e : Fin N ≃ Fin m ⊕ Fin (k + 1)) {a : (Fin N → ℕ) → ℂ} {R : ℝ} (hR : 1 < R)
  (ha : Summable fun γ => ‖a γ‖ * R ^ (∑ i, γ i))

include hR ha in
theorem measurable_cX (α : Fin (k + 1) → ℕ) : Measurable (cX e a α) := by
  refine measurable_of_tendsto_metrizable' atTop
    (f := fun (s : Finset (Fin m → ℕ)) (X : Fin m → ℝ) =>
      ∑ β ∈ s, a (gam e β α) * ∏ j, ((clamp (X j) : ℝ) : ℂ) ^ β j)
    (fun s => Finset.measurable_sum _ fun β _ => measurable_const.mul
      (Finset.measurable_prod _ fun j _ =>
        (Complex.measurable_ofReal.comp (measurable_clamp.comp (measurable_pi_apply j))).pow_const _))
    (tendsto_pi_nhds.2 fun X => ?_)
  refine (Summable.of_norm_bounded (summable_inner e hR ha α) fun β => ?_).hasSum
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (norm_clampMono_le β X)

include hR ha in
/-- Regrouping the weight series by the `t`-exponents. -/
theorem regroup {X : Fin m → ℝ} (hX : X ∈ cube m) (t : Fin (k + 1) → ℝ) {w₀ : ℂ}
    (hw : HasSum (fun γ => a γ * ∏ i, ((join e (X, t) i : ℝ) : ℂ) ^ γ i) w₀) :
    w₀ = ∑' α, cX e a α X * ∏ b, ((t b : ℝ) : ℂ) ^ α b := by
  have h1 : HasSum (fun p : (Fin (k + 1) → ℕ) × (Fin m → ℕ) => a (gam e p.2 p.1) *
      ((∏ j, ((X j : ℝ) : ℂ) ^ p.2 j) * ∏ b, ((t b : ℝ) : ℂ) ^ p.1 b)) w₀ := by
    have := ((gamEquiv e).symm.hasSum_iff).2 hw
    refine this.congr_fun fun p => ?_
    simp only [Function.comp_apply, gamEquiv, Equiv.coe_fn_symm_mk]
    rw [prod_join e (fun i (x : ℝ) => ((x : ℝ) : ℂ) ^ gam e p.2 p.1 i)]
    simp [gam]
  have hXc : ∀ j, clamp (X j) = X j := fun j => clamp_of_mem ((mem_univ_pi.1 hX) j)
  have h2 : ∀ α : Fin (k + 1) → ℕ, HasSum (fun β => a (gam e β α) *
      ((∏ j, ((X j : ℝ) : ℂ) ^ β j) * ∏ b, ((t b : ℝ) : ℂ) ^ α b))
      (cX e a α X * ∏ b, ((t b : ℝ) : ℂ) ^ α b) := by
    intro α
    have hs : Summable fun β => a (gam e β α) * ∏ j, ((X j : ℝ) : ℂ) ^ β j := by
      refine Summable.of_norm_bounded (summable_inner e hR ha α) fun β => ?_
      rw [norm_mul]
      refine mul_le_of_le_one_right (norm_nonneg _) ?_
      have := norm_clampMono_le β X
      simp only [hXc] at this
      exact this
    have hc : cX e a α X = ∑' β, a (gam e β α) * ∏ j, ((X j : ℝ) : ℂ) ^ β j := by
      simp only [cX, hXc]
    rw [hc]
    refine (hs.hasSum.mul_right (∏ b, ((t b : ℝ) : ℂ) ^ α b)).congr_fun fun β => ?_
    ring
  exact (h1.prod_fiberwise h2).tsum_eq.symm

end coeff2

/-- **The exact case.** -/
theorem goodW_exact (e : Fin N ≃ Fin m ⊕ Fin (k + 1)) (d : Fin N → ℕ)
    (hd0 : ∀ a, d (e.symm (.inl a)) = 0) (hdpos : ∀ b, 0 < d (e.symm (.inr b)))
    {V : BoxSpace N → ℝ} (hVm : Measurable V)
    (hVdep : ∀ x y : BoxSpace N, (∀ a, x (e.symm (.inl a)) = y (e.symm (.inl a))) → V x = V y)
    {c0 C0 : ℝ} (hc0 : 0 < c0) (hV : ∀ x ∈ box, c0 ≤ V x ∧ V x ≤ C0)
    {a : (Fin N → ℕ) → ℂ} {R : ℝ} (hR : 1 < R) (ha : Summable fun γ => ‖a γ‖ * R ^ (∑ i, γ i))
    {w : BoxSpace N → ℂ} (hwm : AEStronglyMeasurable w (volume.restrict box))
    (hw : ∀ x ∈ box, HasSum (fun γ => a γ * ∏ i, ((x i : ℝ) : ℂ) ^ γ i) (w x)) :
    GoodW (fun x => (∏ i, x i ^ d i) * V x) w := by
  set M := ∑' γ, ‖a γ‖ * R ^ (∑ i, γ i)
  set δ : Fin (k + 1) → ℕ := fun b => d (e.symm (.inr b))
  set V' : (Fin m → ℝ) → ℝ := fun X => V (join e (X, fun _ => 1 / 2))
  have hhalf : (fun _ : Fin (k + 1) => (1 / 2 : ℝ)) ∈ cube (k + 1) :=
    mem_univ_pi.2 fun _ => ⟨by norm_num, by norm_num⟩
  have hJ : ∀ X ∈ cube m, ∀ t ∈ cube (k + 1), join e (X, t) ∈ box := fun X hX t ht => by
    have : (X, t) ∈ join e ⁻¹' box := by rw [join_preimage_box]; exact ⟨hX, ht⟩
    exact this
  have hV'eq : ∀ X t, V (join e (X, t)) = V' X := fun X t =>
    hVdep _ _ fun a => by simp [join_apply]
  have hV'b : ∀ X ∈ cube m, c0 ≤ V' X ∧ V' X ≤ C0 := fun X hX => hV _ (hJ X hX _ hhalf)
  have hV'm : Measurable V' :=
    hVm.comp ((join e).measurable.comp (measurable_id.prodMk measurable_const))
  obtain ⟨hG, hcont, hint, hid⟩ := em_core (δ := δ) (fun b => hdpos b) (V := V') (c := cX e a)
    hc0 (fun X hX => (hV'b X hX).1) (fun X hX => (hV'b X hX).2) hV'm
    (fun α => measurable_cX e hR ha α) (inv_nonneg.2 (zero_lt_one.trans hR).le)
    (inv_lt_one_of_one_lt₀ hR) (fun α X _ => cX_le e hR ha α X)
  refine ⟨c0, hc0, Fs δ V' (cX e a), hG, hcont, hint.integrableOn, fun φ hφ => ?_⟩
  obtain ⟨B, hB⟩ := hφ.2.1
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have hwb : ∀ x ∈ box, ‖w x‖ ≤ M := fun x hx =>
    (hw x hx).norm_le_of_bounded ha.hasSum fun γ => by
      have hp : ‖∏ i, ((x i : ℝ) : ℂ) ^ γ i‖ ≤ 1 := by
        rw [norm_prod]
        exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ => by
          rw [norm_pow, Complex.norm_real, Real.norm_eq_abs]
          exact pow_le_one₀ (abs_nonneg _) (by
            rw [abs_of_pos ((mem_box.1 hx) i).1]; exact ((mem_box.1 hx) i).2.le)
      rw [norm_mul]
      calc ‖a γ‖ * ‖∏ i, ((x i : ℝ) : ℂ) ^ γ i‖ ≤ ‖a γ‖ * 1 :=
            mul_le_mul_of_nonneg_left hp (norm_nonneg _)
        _ ≤ ‖a γ‖ * R ^ (∑ i, γ i) :=
            mul_le_mul_of_nonneg_left (one_le_pow₀ hR.le) (norm_nonneg _)
  have hu : Measurable fun x : BoxSpace N => (∏ i, x i ^ d i) * V x :=
    (Finset.measurable_prod _ fun i _ => (measurable_pi_apply i).pow_const _).mul hVm
  have : IsFiniteMeasure (volume.restrict (box : Set (BoxSpace N))) :=
    inferInstanceAs (IsFiniteMeasure (volume.restrict (cube N)))
  have hint2 : IntegrableOn (fun x => ((φ ((∏ i, x i ^ d i) * V x) : ℝ) : ℂ) * w x) box :=
    Integrable.of_bound ((Complex.measurable_ofReal.comp (hφ.1.comp hu)).aestronglyMeasurable.mul
      hwm) (B * M) ((ae_restrict_iff' Ana.measurableSet_box).2 (Eventually.of_forall
        fun x hx => by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          exact mul_le_mul (hB _) (hwb x hx) (norm_nonneg _) hB0))
  beta_reduce
  rw [box_fubini e hint2, int_supp hφ.2.2 _ subset_rfl, ← hid φ hφ.1 B hB]
  refine setIntegral_congr_fun (measurableSet_cube m) fun X hX =>
    setIntegral_congr_fun (measurableSet_cube (k + 1)) fun t ht => ?_
  rw [regroup e hR ha hX t (hw _ (hJ X hX t ht)), hV'eq, prod_join e (fun i (x : ℝ) => x ^ d i)]
  simp only [hd0, pow_zero, Finset.prod_const_one, one_mul, δ]

end SemialgMoments.ArithVar
