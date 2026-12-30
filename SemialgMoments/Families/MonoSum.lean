module

public import SemialgMoments.Families.MonoExp

/-!
# The single contributions `Fa α` as Nilsson polynomials
-/

@[expose] public section
noncomputable section

open Real Set MeasureTheory Finset Filter Topology

namespace SemialgMoments.MonoDens

open LogMono SemialgMoments.ArithVar

variable {k m : ℕ}

/-- The ramification `E = ∏ δ_i`. -/
def En (δ : Fin (k + 1) → ℕ) : ℕ := ∏ i, δ i

theorem En_cast (δ : Fin (k + 1) → ℕ) : ((En δ : ℕ) : ℝ) = ∏ i, (δ i : ℝ) := by
  simp [En]

theorem En_pos {δ : Fin (k + 1) → ℕ} (hδ : ∀ i, 0 < δ i) : (0 : ℝ) < En δ :=
  lt_of_lt_of_le one_pos (by rw [En_cast]; exact one_le_prod δ hδ)

open Classical in
/-- Chosen log-monomial coefficients of `Hn`. -/
def aC (δ α : Fin (k + 1) → ℕ) : ℝ → ℕ → ℝ :=
  if h : LMRep (Finset.univ.image (lam δ α)) (k + 1) (BB k (∏ i, (δ i : ℝ))) (Hn k (lam δ α)) then
    h.choose else 0

theorem aC_spec {δ : Fin (k + 1) → ℕ} (hδ : ∀ i, 0 < δ i) (α : Fin (k + 1) → ℕ) :
    (∑ μ ∈ Finset.univ.image (lam δ α), ∑ j ∈ range (k + 1), |aC δ α μ j|) ≤ BB k (∏ i, (δ i : ℝ)) ∧
    ∀ ρ ∈ Ioc (0 : ℝ) 1, Hn k (lam δ α) ρ =
      ∑ μ ∈ Finset.univ.image (lam δ α), ∑ j ∈ range (k + 1), aC δ α μ j * lmono μ j ρ := by
  have h := Hn_lm (one_le_prod δ hδ) k (lam δ α) (lam_lattice δ α hδ)
  rw [aC, dite_eq_left h]
  exact h.choose_spec

theorem lam_nonneg (δ α : Fin (k + 1) → ℕ) (i : Fin (k + 1)) : 0 ≤ lam δ α i := by
  unfold lam; positivity

theorem mem_lam_nonneg {δ α : Fin (k + 1) → ℕ} {μ : ℝ} (hμ : μ ∈ Finset.univ.image (lam δ α)) :
    0 ≤ μ := by
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hμ
  exact lam_nonneg δ α i

/-- The node index of an exponent. -/
def Nd (δ : Fin (k + 1) → ℕ) (μ : ℝ) : ℕ := ⌈μ * (En δ : ℝ)⌉₊

theorem Nd_lam {δ : Fin (k + 1) → ℕ} (hδ : ∀ i, 0 < δ i) (α : Fin (k + 1) → ℕ) (i : Fin (k + 1)) :
    ((Nd δ (lam δ α i) : ℕ) : ℝ) = lam δ α i * En δ := by
  obtain ⟨z, hz⟩ := lam_lattice δ α hδ i
  rw [← En_cast] at hz
  have hz0 : (0 : ℝ) ≤ z := hz ▸ mul_nonneg (lam_nonneg δ α i) (Nat.cast_nonneg _)
  have h0 : 0 ≤ z := by exact_mod_cast hz0
  have : (z : ℝ) = ((z.toNat : ℕ) : ℝ) := by rw [← Int.cast_natCast, Int.toNat_of_nonneg h0]
  rw [Nd, hz, this, Nat.ceil_natCast]

theorem rpow_Nd {δ : Fin (k + 1) → ℕ} (hδ : ∀ i, 0 < δ i) {α : Fin (k + 1) → ℕ} {μ : ℝ}
    (hμ : μ ∈ Finset.univ.image (lam δ α)) {r : ℝ} (hr : 0 ≤ r) :
    (r ^ ((1 : ℝ) / (En δ : ℝ))) ^ (Nd δ μ) = r ^ μ := by
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hμ
  rw [← Real.rpow_natCast, ← Real.rpow_mul hr, Nd_lam hδ]
  congr 1
  field_simp [(En_pos hδ).ne']

variable (δ : Fin (k + 1) → ℕ) (V : (Fin m → ℝ) → ℝ)
  (c : (Fin (k + 1) → ℕ) → (Fin m → ℝ) → ℂ)

/-- The coefficient of `(log r)^i r^{μ-1}` in `Fa α`. -/
def coef (α : Fin (k + 1) → ℕ) (μ : ℝ) (i : ℕ) : ℂ :=
  ∫ X in cube m, c α X *
    ((∑ j ∈ range (k + 1), tR (∏ i, (δ i : ℝ))⁻¹ (aC δ α) μ j i (V X) : ℝ) : ℂ)

/-- The support of the polynomial attached to `α`. -/
def Sb (α : Fin (k + 1) → ℕ) : Finset ℕ := (Finset.univ.image (lam δ α)).image (Nd δ)

/-- The polynomial coefficients attached to `α`. -/
def bb (α : Fin (k + 1) → ℕ) (i n : ℕ) : ℂ :=
  ∑ μ ∈ (Finset.univ.image (lam δ α)).filter (fun μ => Nd δ μ = n), coef δ V c α μ i

theorem npoly_eq (α : Fin (k + 1) → ℕ) (i : ℕ) (ζ : ℂ) :
    npoly (Sb δ) (bb δ V c) α i ζ =
      ∑ μ ∈ Finset.univ.image (lam δ α), coef δ V c α μ i * ζ ^ (Nd δ μ) := by
  unfold npoly bb Sb
  rw [← Finset.sum_fiberwise_of_maps_to (fun x hx => Finset.mem_image_of_mem (Nd δ) hx)
    (fun μ => coef δ V c α μ i * ζ ^ Nd δ μ)]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun μ hμ => ?_
  rw [(Finset.mem_filter.1 hμ).2]

variable {δ V c}

theorem measurable_tR (Cδ : ℝ) (a : ℝ → ℕ → ℝ) (μ : ℝ) (j i : ℕ) :
    Measurable (tR Cδ a μ j i) := by
  unfold tR
  split_ifs
  · exact (((measurable_const.mul (Real.measurable_log.pow_const _))).mul
      (measurable_id.pow_const _))
  · exact measurable_const

theorem tR_sum_le {Cδ : ℝ} (hC : 0 ≤ Cδ) (a : ℝ → ℕ → ℝ) {μ : ℝ} (hμ : 0 ≤ μ) (i : ℕ)
    {c₀ C₀ v : ℝ} (hc₀ : 0 < c₀) (hv : c₀ ≤ v) (hvC : v ≤ C₀) :
    |∑ j ∈ range (k + 1), tR Cδ a μ j i v| ≤ ∑ j ∈ range (k + 1), Cδ * |a μ j| * 2 ^ k *
      (1 + |Real.log c₀| + |Real.log C₀|) ^ k * c₀ ^ (-μ) :=
  (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj =>
    tR_le Cδ hC a hμ (Finset.mem_range.1 hj) hc₀ hv hvC)

variable {c0 C0 : ℝ} (hc0 : 0 < c0) (hV : ∀ X ∈ cube m, c0 ≤ V X) (hVC : ∀ X ∈ cube m, V X ≤ C0)
  (hVm : Measurable V) (hcm : ∀ α, Measurable (c α))

include hc0 hV hVC hVm hcm in
theorem coef_integrable {α : Fin (k + 1) → ℕ} {K : ℝ} (hK : ∀ X ∈ cube m, ‖c α X‖ ≤ K)
    {μ : ℝ} (hμ : 0 ≤ μ) (i : ℕ) :
    IntegrableOn (fun X => c α X *
      ((∑ j ∈ range (k + 1), tR (∏ i, (δ i : ℝ))⁻¹ (aC δ α) μ j i (V X) : ℝ) : ℂ)) (cube m) := by
  have hC : 0 ≤ (∏ i, (δ i : ℝ))⁻¹ := inv_nonneg.2 (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _)
  refine Integrable.of_bound (C := K * ∑ j ∈ range (k + 1), (∏ i, (δ i : ℝ))⁻¹ * |aC δ α μ j| *
      2 ^ k * (1 + |Real.log c0| + |Real.log C0|) ^ k * c0 ^ (-μ))
    (((hcm α).mul (Complex.measurable_ofReal.comp ((Finset.measurable_sum _ fun j _ =>
      measurable_tR _ _ _ _ _).comp hVm))).aestronglyMeasurable) ?_
  refine (ae_restrict_iff' (measurableSet_cube m)).2 (Filter.Eventually.of_forall fun X hX => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul (hK X hX) (tR_sum_le hC _ hμ i hc0 (hV X hX) (hVC X hX)) (abs_nonneg _)
    ((norm_nonneg _).trans (hK X hX))

include hc0 hV hVC hVm hcm in
/-- **`Fa α` is a Nilsson polynomial on `(0, c₀)`.** -/
theorem Fa_expansion (hδ : ∀ i, 0 < δ i) {α : Fin (k + 1) → ℕ} {K : ℝ}
    (hK : ∀ X ∈ cube m, ‖c α X‖ ≤ K) {r : ℝ} (hr : 0 < r) (hrc : r < c0) :
    Fa δ V c α r = ∑ i ∈ range (k + 1), ((Real.log r : ℝ) : ℂ) ^ i *
      ((r ^ ((((-(En δ : ℤ)) : ℤ) : ℝ) / (En δ : ℝ)) : ℝ) : ℂ) *
        npoly (Sb δ) (bb δ V c) α i ((r ^ ((1 : ℝ) / (En δ : ℝ)) : ℝ) : ℂ) := by
  set Λ := Finset.univ.image (lam δ α)
  set Cδ : ℝ := (∏ i, (δ i : ℝ))⁻¹
  have hk : r ^ ((((-(En δ : ℤ)) : ℤ) : ℝ) / (En δ : ℝ)) = r⁻¹ := by
    rw [show ((((-(En δ : ℤ)) : ℤ) : ℝ) / (En δ : ℝ)) = -1 by
      push_cast; field_simp [(En_pos hδ).ne']]
    exact Real.rpow_neg_one r
  have hpt : ∀ X ∈ cube m, c α X * (((V X)⁻¹ * dens k δ α (r / V X) : ℝ) : ℂ) =
      ∑ i ∈ range (k + 1), ∑ μ ∈ Λ, ((Real.log r ^ i * r⁻¹ * r ^ μ : ℝ) : ℂ) *
        (c α X * ((∑ j ∈ range (k + 1), tR Cδ (aC δ α) μ j i (V X) : ℝ) : ℂ)) := by
    intro X hX
    rw [scaled_expansion δ α (aC δ α) (aC_spec hδ α).2 hr (hrc.trans_le (hV X hX))]
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun μ _ => ?_
    ring
  have hint : ∀ i, ∀ μ ∈ Λ, Integrable (fun X => ((Real.log r ^ i * r⁻¹ * r ^ μ : ℝ) : ℂ) *
      (c α X * ((∑ j ∈ range (k + 1), tR Cδ (aC δ α) μ j i (V X) : ℝ) : ℂ)))
      (volume.restrict (cube m)) := fun i μ hμ =>
    (coef_integrable hc0 hV hVC hVm hcm hK (mem_lam_nonneg hμ) i).const_mul _
  unfold Fa
  rw [setIntegral_congr_fun (measurableSet_cube m) hpt,
    integral_finsetSum _ fun i _ => integrable_finsetSum _ fun μ hμ => hint i μ hμ, hk]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun μ hμ => hint i μ hμ, npoly_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun μ hμ => ?_
  rw [integral_const_mul, ← Complex.ofReal_pow (r ^ ((1 : ℝ) / (En δ : ℝ))) (Nd δ μ),
    rpow_Nd hδ hμ hr.le]
  simp only [coef, Cδ]
  push_cast
  ring

include hc0 hV hVC hVm hcm in
/-- **The coefficient bound**, uniform in `α` up to `M q^{|α|}`. -/
theorem bb_le (hδ : ∀ i, 0 < δ i) {M q : ℝ}
    (hc : ∀ α, ∀ X ∈ cube m, ‖c α X‖ ≤ (M * q ^ (∑ i, α i))) (hM : 0 ≤ M) (hq : 0 ≤ q)
    (α : Fin (k + 1) → ℕ) (i : ℕ) :
    ∑ n ∈ Sb δ α, ‖bb δ V c α i n‖ * (c0 ^ ((1 : ℝ) / (En δ : ℝ))) ^ n ≤
      (M * q ^ (∑ i, α i)) * ((∏ i, (δ i : ℝ))⁻¹ * 2 ^ k *
        (1 + |Real.log c0| + |Real.log C0|) ^ k * BB k (∏ i, (δ i : ℝ))) := by
  set Λ := Finset.univ.image (lam δ α)
  set Cδ : ℝ := (∏ i, (δ i : ℝ))⁻¹
  set L := 1 + |Real.log c0| + |Real.log C0|
  set ρ := c0 ^ ((1 : ℝ) / (En δ : ℝ))
  have hC : 0 ≤ Cδ := inv_nonneg.2 (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _)
  have hρ : 0 ≤ ρ := Real.rpow_nonneg hc0.le _
  have hMq : 0 ≤ (M * q ^ (∑ i, α i)) := mul_nonneg hM (pow_nonneg hq _)
  have hL : 0 ≤ L := by simp only [L]; positivity
  -- step 1: collapse the fibres
  have h1 : ∑ n ∈ Sb δ α, ‖bb δ V c α i n‖ * ρ ^ n ≤ ∑ μ ∈ Λ, ‖coef δ V c α μ i‖ * ρ ^ Nd δ μ := by
    unfold Sb bb
    rw [← Finset.sum_fiberwise_of_maps_to (fun x hx => Finset.mem_image_of_mem (Nd δ) hx)
      (fun μ => ‖coef δ V c α μ i‖ * ρ ^ Nd δ μ)]
    refine Finset.sum_le_sum fun n _ => ?_
    calc ‖∑ μ ∈ Λ.filter (fun μ => Nd δ μ = n), coef δ V c α μ i‖ * ρ ^ n
        ≤ (∑ μ ∈ Λ.filter (fun μ => Nd δ μ = n), ‖coef δ V c α μ i‖) * ρ ^ n :=
          mul_le_mul_of_nonneg_right (norm_sum_le _ _) (pow_nonneg hρ _)
      _ = _ := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun μ hμ => ?_
          rw [(Finset.mem_filter.1 hμ).2]
  -- step 2: each coefficient
  have h2 : ∀ μ ∈ Λ, ‖coef δ V c α μ i‖ * ρ ^ Nd δ μ ≤
      (M * q ^ (∑ i, α i)) * (Cδ * 2 ^ k * L ^ k * ∑ j ∈ range (k + 1), |aC δ α μ j|) := by
    intro μ hμ
    have hμ0 := mem_lam_nonneg hμ
    have hρμ : ρ ^ Nd δ μ = c0 ^ μ := rpow_Nd hδ hμ hc0.le
    have hc : ‖coef δ V c α μ i‖ ≤ (M * q ^ (∑ i, α i)) *
        ∑ j ∈ range (k + 1), Cδ * |aC δ α μ j| * 2 ^ k * L ^ k * c0 ^ (-μ) := by
      unfold coef
      have := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := cube m)
        (C := (M * q ^ (∑ i, α i)) * ∑ j ∈ range (k + 1), Cδ * |aC δ α μ j| * 2 ^ k * L ^ k *
          c0 ^ (-μ))
        (f := fun X => c α X * ((∑ j ∈ range (k + 1), tR Cδ (aC δ α) μ j i (V X) : ℝ) : ℂ))
        (by rw [volume_cube]; exact ENNReal.one_lt_top) (fun X hX => by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          exact mul_le_mul (hc α X hX) (tR_sum_le hC _ hμ0 i hc0 (hV X hX) (hVC X hX))
            (abs_nonneg _) hMq)
      rwa [measureReal_def, volume_cube, ENNReal.toReal_one, mul_one] at this
    rw [hρμ]
    calc ‖coef δ V c α μ i‖ * c0 ^ μ
        ≤ ((M * q ^ (∑ i, α i)) * ∑ j ∈ range (k + 1), Cδ * |aC δ α μ j| * 2 ^ k * L ^ k *
            c0 ^ (-μ)) * c0 ^ μ := mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg hc0.le _)
      _ = _ := by
          rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          have : c0 ^ (-μ) * c0 ^ μ = 1 := by
            rw [← Real.rpow_add hc0]; simp
          linear_combination ((M * q ^ (∑ i, α i)) * (Cδ * |aC δ α μ j| * 2 ^ k * L ^ k)) * this
  calc _ ≤ _ := h1
    _ ≤ ∑ μ ∈ Λ, (M * q ^ (∑ i, α i)) * (Cδ * 2 ^ k * L ^ k * ∑ j ∈ range (k + 1), |aC δ α μ j|) :=
        Finset.sum_le_sum h2
    _ = (M * q ^ (∑ i, α i)) * (Cδ * 2 ^ k * L ^ k *
          ∑ μ ∈ Λ, ∑ j ∈ range (k + 1), |aC δ α μ j|) := by
        rw [← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ _ := by
        gcongr
        exact (aC_spec hδ α).1

end SemialgMoments.MonoDens
