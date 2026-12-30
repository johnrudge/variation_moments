module

public import SemialgMoments.Families.LogMono

/-!
# Densities of monomial maps

For `δ, α : Fin (k+1) → ℕ` (`δ > 0`), the push-forward of `t^α dt` on `(0,1)^{k+1}` under
`t ↦ ∏ t_i^{δ_i}` has the density `dens δ α r = (∏ δ_i)⁻¹ r⁻¹ Hn k λ r` on `(0,1)`, where
`λ_i = (α_i + 1)/δ_i` and `Hn` is the iterated multiplicative convolution. `Hn` is a log-monomial
sum with nodes `λ_i`, log degree `≤ k` and coefficient mass bounded independently of `α`.
-/

@[expose] public section
noncomputable section

open Real Set Finset MeasureTheory intervalIntegral ENNReal

namespace SemialgMoments.MonoDens

open LogMono

/-- The iterated multiplicative convolution. -/
def Hn : (k : ℕ) → (Fin (k + 1) → ℝ) → ℝ → ℝ
  | 0, l, r => r ^ l 0
  | k + 1, l, r => r ^ l 0 * ∫ s in r..1, Hn k (Fin.tail l) s * s ^ (-l 0 - 1)

/-- The bound on the coefficient mass. -/
def BB : ℕ → ℝ → ℝ
  | 0, _ => 1
  | k + 1, E => Bt (k + 1) E * BB k E

theorem BB_nonneg {E : ℝ} (hE : 1 ≤ E) : ∀ k, 0 ≤ BB k E
  | 0 => zero_le_one
  | k + 1 => mul_nonneg (by unfold Bt; have : (0 : ℝ) ≤ E := by linarith
                            positivity) (BB_nonneg hE k)

theorem image_cons {k : ℕ} (l : Fin (k + 2) → ℝ) :
    insert (l 0) (Finset.univ.image (Fin.tail l)) = Finset.univ.image l := by
  ext x
  simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro (rfl | ⟨i, rfl⟩)
    · exact ⟨0, rfl⟩
    · exact ⟨i.succ, rfl⟩
  · rintro ⟨i, rfl⟩
    refine Fin.cases (Or.inl rfl) (fun j => Or.inr ⟨j, rfl⟩) i

/-- **`Hn` is a log-monomial sum.** -/
theorem Hn_lm {E : ℝ} (hE : 1 ≤ E) : ∀ (k : ℕ) (l : Fin (k + 1) → ℝ),
    (∀ i, ∃ z : ℤ, l i * E = z) → LMRep (Finset.univ.image l) (k + 1) (BB k E) (Hn k l)
  | 0, l, _ => by
    have : Finset.univ.image l = {l 0} := by
      ext x; simp [Fin.forall_fin_one, eq_comm, Fin.exists_fin_one]
    rw [this]
    exact (LMRep.single (l 0) 0).congr fun r _ => by simp [lmono, Hn]
  | k + 1, l, hl => by
    have ih := Hn_lm hE k (Fin.tail l) fun i => hl i.succ
    have hst := ih.step (l := l 0) hE fun μ hμ => by
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hμ
      obtain ⟨a, ha⟩ := hl i.succ
      obtain ⟨b, hb⟩ := hl 0
      by_cases h : Fin.tail l i = l 0
      · exact Or.inl h
      · right
        have hE0 : (0 : ℝ) < E := by linarith
        have hz : (Fin.tail l i - l 0) * E = ((a - b : ℤ) : ℝ) := by
          simp only [Fin.tail]; push_cast; rw [← ha, ← hb]; ring
        have hab : a - b ≠ 0 := by
          intro h0
          rw [h0, Int.cast_zero, mul_eq_zero] at hz
          exact h (sub_eq_zero.1 (hz.resolve_right hE0.ne'))
        have h1 : (1 : ℝ) ≤ |((a - b : ℤ) : ℝ)| := by
          rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hab
        rw [← hz, abs_mul, abs_of_pos hE0] at h1
        rw [div_le_iff₀ hE0]; exact h1
    rw [image_cons] at hst
    exact hst.congr fun r _ => rfl

theorem Hn_nonneg : ∀ (k : ℕ) (l : Fin (k + 1) → ℝ) {r : ℝ}, 0 < r → r ≤ 1 → 0 ≤ Hn k l r
  | 0, l, r, hr, _ => by simp only [Hn]; positivity
  | k + 1, l, r, hr, hr1 => by
    simp only [Hn]
    refine mul_nonneg (by positivity) (intervalIntegral.integral_nonneg hr1 fun s hs => ?_)
    exact mul_nonneg (Hn_nonneg k _ (hr.trans_le hs.1) hs.2) (by
      have : 0 < s := hr.trans_le hs.1
      positivity)

/-! ## Change of variables -/

/-- The open unit cube. -/
def cube (n : ℕ) : Set (Fin n → ℝ) := Set.univ.pi fun _ => Ioo (0 : ℝ) 1

theorem measurableSet_cube (n : ℕ) : MeasurableSet (cube n) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Ioo

theorem cons_mem_cube {n : ℕ} (x : ℝ) (t : Fin n → ℝ) :
    (Fin.cons x t : Fin (n + 1) → ℝ) ∈ cube (n + 1) ↔ x ∈ Ioo (0 : ℝ) 1 ∧ t ∈ cube n := by
  simp only [cube, Set.mem_univ_pi, Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ]

/-- Splitting off the first coordinate. -/
theorem lint_cube_cons {n : ℕ} (G : (Fin (n + 1) → ℝ) → ℝ≥0∞) (hG : Measurable G) :
    ∫⁻ t in cube (n + 1), G t = ∫⁻ t' in cube n, ∫⁻ x in Ioo 0 1, G (Fin.cons x t') := by
  set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0 with he
  have hmp : MeasurePreserving e volume ((volume : Measure ℝ).prod (volume : Measure (Fin n → ℝ))) :=
    volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
  have hs : ∀ p : ℝ × (Fin n → ℝ), e.symm p = Fin.cons p.1 p.2 := fun p => by
    rw [he, MeasurableEquiv.piFinSuccAbove_symm_apply]
    exact Fin.insertNth_zero' _ _
  rw [← lintegral_indicator (measurableSet_cube _),
    ← (hmp.symm e).lintegral_comp_emb e.symm.measurableEmbedding,
    lintegral_prod_symm (fun z => (cube (n + 1)).indicator G (e.symm z))
      ((hG.indicator (measurableSet_cube _)).comp e.symm.measurable).aemeasurable,
    ← lintegral_indicator (measurableSet_cube _)]
  refine lintegral_congr fun t' => ?_
  by_cases ht : t' ∈ cube n
  · rw [indicator_of_mem ht, ← lintegral_indicator measurableSet_Ioo]
    refine lintegral_congr fun x => ?_
    rw [hs]
    by_cases hx : x ∈ Ioo (0 : ℝ) 1
    · rw [indicator_of_mem ((cons_mem_cube x t').2 ⟨hx, ht⟩), indicator_of_mem hx]
    · rw [indicator_of_notMem (fun h => hx ((cons_mem_cube x t').1 h).1),
        indicator_of_notMem hx]
  · rw [indicator_of_notMem ht]
    refine lintegral_eq_zero_of_ae_eq_zero ?_ |>.trans rfl
    exact Filter.Eventually.of_forall fun x => by
      show (cube (n + 1)).indicator G (e.symm (x, t')) = 0
      rw [hs]
      exact indicator_of_notMem (fun h => ht ((cons_mem_cube x t').1 h).2) _

/-- The substitution `r = m x^δ`. -/
theorem lint_pow_sub {m : ℝ} (hm : 0 < m) {δ : ℕ} (hδ : 0 < δ) (α : ℕ) (φ : ℝ → ℝ≥0∞) :
    ∫⁻ x in Ioo 0 1, φ (x ^ δ * m) * ENNReal.ofReal (x ^ α) =
      ∫⁻ r in Ioo 0 m, φ r * ENNReal.ofReal (r ^ ((α + 1) / δ - 1 : ℝ) *
        m ^ (-((α + 1) / δ : ℝ)) / δ) := by
  set l : ℝ := (α + 1) / δ with hl
  have hδ' : (0 : ℝ) < δ := by exact_mod_cast hδ
  have himg : (fun x : ℝ => m * x ^ δ) '' Ioo 0 1 = Ioo 0 m := by
    ext r
    simp only [Set.mem_image, Set.mem_Ioo]
    constructor
    · rintro ⟨x, ⟨hx0, hx1⟩, rfl⟩
      exact ⟨by positivity, by
        have : x ^ δ < 1 := pow_lt_one₀ hx0.le hx1 hδ.ne'
        nlinarith⟩
    · rintro ⟨hr0, hr1⟩
      refine ⟨(r / m) ^ (1 / (δ : ℝ)), ⟨by positivity, ?_⟩, ?_⟩
      · exact Real.rpow_lt_one (by positivity) ((div_lt_one hm).2 hr1) (by positivity)
      · rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), one_div_mul_cancel hδ'.ne', Real.rpow_one]
        field_simp
  have hd : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivWithinAt (fun x : ℝ => m * x ^ δ)
      (m * (δ * x ^ (δ - 1))) (Ioo 0 1) x := fun x _ =>
    ((hasDerivAt_pow δ x).const_mul m).hasDerivWithinAt
  have hinj : InjOn (fun x : ℝ => m * x ^ δ) (Ioo 0 1) := by
    intro x hx y hy hxy
    have := mul_left_cancel₀ hm.ne' hxy
    exact (pow_left_inj₀ hx.1.le hy.1.le hδ.ne').1 this
  rw [← himg, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo hd hinj]
  refine setLIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
  have hx0 := hx.1
  have key : m * (δ * x ^ (δ - 1)) * ((m * x ^ δ) ^ (l - 1) * m ^ (-l) / δ) = x ^ α := by
    have hm1 : m * m ^ (l - 1) * m ^ (-l) = 1 := by
      rw [mul_comm m, ← Real.rpow_add_one hm.ne', ← Real.rpow_add hm]; simp
    have hx1 : x ^ (δ - 1) * (x ^ δ) ^ (l - 1) = x ^ α := by
      rw [← Real.rpow_natCast x (δ - 1), ← Real.rpow_natCast x δ, ← Real.rpow_mul hx0.le, ← Real.rpow_add hx0,
        ← Real.rpow_natCast x α]
      congr 1
      rw [Nat.cast_sub hδ, hl]
      field_simp
      ring
    rw [Real.mul_rpow hm.le (by positivity)]
    calc m * (δ * x ^ (δ - 1)) * (m ^ (l - 1) * (x ^ δ) ^ (l - 1) * m ^ (-l) / δ)
        = (m * m ^ (l - 1) * m ^ (-l)) * (x ^ (δ - 1) * (x ^ δ) ^ (l - 1)) * (δ / δ) := by ring
      _ = x ^ α := by rw [hm1, hx1, div_self hδ'.ne']; ring
  rw [mul_comm (x ^ δ) m, ← mul_assoc, mul_comm (ENNReal.ofReal |_|) (φ _), mul_assoc,
    ← ENNReal.ofReal_mul (abs_nonneg _),
    abs_of_pos (by positivity : 0 < m * (δ * x ^ (δ - 1))), key, mul_comm]

/-! ## The density -/

/-- The nodes `λ_i = (α_i + 1)/δ_i`. -/
def lam {n : ℕ} (δ α : Fin n → ℕ) : Fin n → ℝ := fun i => ((α i : ℝ) + 1) / δ i

/-- The density of `(∏ t_i^{δ_i})_* (t^α dt)` on `(0,1)`. -/
def dens (k : ℕ) (δ α : Fin (k + 1) → ℕ) : ℝ → ℝ :=
  (Set.Ioo (0 : ℝ) 1).indicator fun r => (∏ i, (δ i : ℝ))⁻¹ * r⁻¹ * Hn k (lam δ α) r

theorem lam_lattice {n : ℕ} (δ α : Fin n → ℕ) (hδ : ∀ i, 0 < δ i) (i : Fin n) :
    ∃ z : ℤ, lam δ α i * (∏ j, (δ j : ℝ)) = z := by
  refine ⟨((α i : ℤ) + 1) * ∏ j ∈ Finset.univ.erase i, (δ j : ℤ), ?_⟩
  have hi : (δ i : ℝ) ≠ 0 := by exact_mod_cast (hδ i).ne'
  rw [lam, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  push_cast
  field_simp

theorem one_le_prod {n : ℕ} (δ : Fin n → ℕ) (hδ : ∀ i, 0 < δ i) : (1 : ℝ) ≤ ∏ j, (δ j : ℝ) := by
  have : 1 ≤ ∏ j, δ j := Finset.one_le_prod fun i _ => hδ i
  exact_mod_cast this

theorem Hn_contOn {k : ℕ} (δ α : Fin (k + 1) → ℕ) (hδ : ∀ i, 0 < δ i) :
    ContinuousOn (Hn k (lam δ α)) (Ioc 0 1) :=
  (Hn_lm (one_le_prod δ hδ) k _ (lam_lattice δ α hδ)).continuousOn

theorem dens_formula {k : ℕ} (δ α : Fin (k + 1) → ℕ) {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    dens k δ α r = (∏ i, (δ i : ℝ))⁻¹ * r⁻¹ * Hn k (lam δ α) r := by
  rw [dens, indicator_of_mem hr]

theorem dens_nonneg {k : ℕ} (δ α : Fin (k + 1) → ℕ) (r : ℝ) : 0 ≤ dens k δ α r := by
  unfold dens
  by_cases hr : r ∈ Set.Ioo (0 : ℝ) 1
  · rw [indicator_of_mem hr]
    have h1 : (0 : ℝ) ≤ (∏ i, (δ i : ℝ))⁻¹ := by positivity
    exact mul_nonneg (mul_nonneg h1 (inv_nonneg.2 hr.1.le)) (Hn_nonneg k _ hr.1 hr.2.le)
  · rw [indicator_of_notMem hr]

theorem measurable_dens {k : ℕ} (δ α : Fin (k + 1) → ℕ) (hδ : ∀ i, 0 < δ i) :
    Measurable (dens k δ α) := by
  classical
  have hc : ContinuousOn (fun r => (∏ i, (δ i : ℝ))⁻¹ * r⁻¹ * Hn k (lam δ α) r)
      (Set.Ioo 0 1) :=
    (continuousOn_const.mul (continuousOn_inv₀.mono fun r hr => hr.1.ne')).mul
      ((Hn_contOn δ α hδ).mono Ioo_subset_Ioc_self)
  have := hc.measurable_piecewise (continuousOn_const (c := (0 : ℝ))) measurableSet_Ioo
  convert this using 1
  funext r
  simp only [dens, Set.indicator, Set.piecewise]

/-- **The push-forward identity** for monomial maps and monomial weights. -/
theorem push : ∀ (k : ℕ) (δ α : Fin (k + 1) → ℕ), (∀ i, 0 < δ i) →
    ∀ φ : ℝ → ℝ≥0∞, Measurable φ →
      ∫⁻ t in cube (k + 1), φ (∏ i, t i ^ δ i) * ENNReal.ofReal (∏ i, t i ^ α i) =
        ∫⁻ r in Set.Ioo 0 1, φ r * ENNReal.ofReal (dens k δ α r)
  | 0, δ, α, hδ, φ, hφ => by
    have hG : Measurable fun t : Fin 1 → ℝ => φ (∏ i, t i ^ δ i) *
        ENNReal.ofReal (∏ i, t i ^ α i) :=
      (hφ.comp (by fun_prop)).mul (ENNReal.measurable_ofReal.comp (by fun_prop))
    rw [lint_cube_cons _ hG]
    simp only [Fin.prod_univ_one, Fin.cons_zero]
    have h1 := lint_pow_sub one_pos (hδ 0) (α 0) φ
    simp only [mul_one] at h1
    have hc0 : volume (cube 0) = 1 := by rw [cube, volume_pi_pi]; simp
    rw [h1, setLIntegral_const, hc0, mul_one]
    refine setLIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
    rw [dens_formula δ α hr]
    simp only [Fin.prod_univ_one, Hn, lam, Real.one_rpow, mul_one]
    congr 2
    rw [rpow_sub_one hr.1.ne']
    field_simp
    simp [Fin.prod_univ_succ, mul_comm]
  | k + 1, δ, α, hδ, φ, hφ => by
    have hδ' : ∀ i, 0 < Fin.tail δ i := fun i => hδ i.succ
    have hδ0 : (0 : ℝ) < δ 0 := by exact_mod_cast hδ 0
    have hl0p : 0 < lam δ α 0 := by rw [lam]; positivity
    -- the inner function
    let w : ℝ → ℝ → ℝ := fun s r => r ^ (lam δ α 0 - 1) * s ^ (-lam δ α 0) / δ 0
    have hw : ∀ s r, 0 < s → 0 < r → 0 ≤ w s r := fun s r hs hr => by
      simp only [w]; positivity
    let F : ℝ × ℝ → ℝ≥0∞ := fun p =>
      {p : ℝ × ℝ | 0 < p.2 ∧ p.2 < p.1}.indicator (fun p => φ p.2 * ENNReal.ofReal (w p.1 p.2)) p
    have hFm : Measurable F := by
      refine Measurable.indicator ((hφ.comp measurable_snd).mul (ENNReal.measurable_ofReal.comp
        ?_)) ?_
      · simp only [w]; fun_prop
      · exact (measurableSet_lt measurable_const measurable_snd).inter
          (measurableSet_lt measurable_snd measurable_fst)
    let ψ : ℝ → ℝ≥0∞ := fun s => ∫⁻ r, F (s, r)
    have hψm : Measurable ψ := hFm.lintegral_prod_right'
    have hψ : ∀ s, ψ s = ∫⁻ r in Set.Ioo 0 s, φ r * ENNReal.ofReal (w s r) := fun s => by
      rw [← lintegral_indicator measurableSet_Ioo]
      exact lintegral_congr fun r => by
        simp only [F, Set.indicator, Set.mem_ofPred_eq, Set.mem_Ioo]
    have hG : Measurable fun t : Fin (k + 2) → ℝ => φ (∏ i, t i ^ δ i) *
        ENNReal.ofReal (∏ i, t i ^ α i) :=
      (hφ.comp (by fun_prop)).mul (ENNReal.measurable_ofReal.comp (by fun_prop))
    rw [lint_cube_cons _ hG]
    have hstep : ∀ t' ∈ cube (k + 1), ∫⁻ x in Set.Ioo 0 1,
        φ (∏ i, (Fin.cons x t' : Fin (k + 2) → ℝ) i ^ δ i) *
          ENNReal.ofReal (∏ i, (Fin.cons x t' : Fin (k + 2) → ℝ) i ^ α i) =
        ψ (∏ i, t' i ^ Fin.tail δ i) * ENNReal.ofReal (∏ i, t' i ^ Fin.tail α i) := by
      intro t' ht'
      have hm : 0 < ∏ i, t' i ^ Fin.tail δ i :=
        Finset.prod_pos fun i _ => pow_pos ((Set.mem_univ_pi.1 ht') i).1 _
      have ha : 0 ≤ ∏ i, t' i ^ Fin.tail α i :=
        Finset.prod_nonneg fun i _ => pow_nonneg ((Set.mem_univ_pi.1 ht') i).1.le _
      have hsplit : ∀ x, 0 < x → φ (∏ i, (Fin.cons x t' : Fin (k + 2) → ℝ) i ^ δ i) *
          ENNReal.ofReal (∏ i, (Fin.cons x t' : Fin (k + 2) → ℝ) i ^ α i) =
          φ (x ^ δ 0 * ∏ i, t' i ^ Fin.tail δ i) * ENNReal.ofReal (x ^ α 0) *
            ENNReal.ofReal (∏ i, t' i ^ Fin.tail α i) := by
        intro x hx
        rw [Fin.prod_univ_succ (n := k + 1), Fin.prod_univ_succ (n := k + 1), mul_assoc,
          ← ENNReal.ofReal_mul (pow_nonneg hx.le _)]
        simp only [Fin.cons_zero, Fin.cons_succ, Fin.tail]
      rw [setLIntegral_congr_fun measurableSet_Ioo fun x hx => hsplit x hx.1,
        lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, lint_pow_sub hm (hδ 0) (α 0) φ, hψ]
      rfl
    rw [setLIntegral_congr_fun (measurableSet_cube _) hstep,
      push k (Fin.tail δ) (Fin.tail α) hδ' ψ hψm]
    -- swap the order of integration
    let T : ℝ → ℝ → ℝ≥0∞ := fun s r =>
      (Set.Ioo (0 : ℝ) 1).indicator
        (fun s => F (s, r) * ENNReal.ofReal (dens k (Fin.tail δ) (Fin.tail α) s)) s
    have hTm : Measurable (Function.uncurry T) := by
      have : Function.uncurry T = (Prod.fst ⁻¹' Set.Ioo (0 : ℝ) 1).indicator
          (fun p => F p * ENNReal.ofReal (dens k (Fin.tail δ) (Fin.tail α) p.1)) := by
        funext p; simp only [Function.uncurry, T, Set.indicator, Set.mem_preimage]
      rw [this]
      exact Measurable.indicator (hFm.mul (ENNReal.measurable_ofReal.comp
        ((measurable_dens _ _ hδ').comp measurable_fst))) (measurableSet_Ioo.preimage
        measurable_fst)
    have h1 : ∫⁻ s in Set.Ioo 0 1, ψ s * ENNReal.ofReal (dens k (Fin.tail δ) (Fin.tail α) s) =
        ∫⁻ s, ∫⁻ r, T s r := by
      rw [← lintegral_indicator measurableSet_Ioo]
      refine lintegral_congr fun s => ?_
      by_cases hs : s ∈ Set.Ioo (0 : ℝ) 1
      · simp only [T, indicator_of_mem hs]
        rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
      · have : ∀ r, T s r = 0 := fun r => indicator_of_notMem hs _
        simp [this, indicator_of_notMem hs]
    rw [h1, lintegral_lintegral_swap hTm.aemeasurable, ← lintegral_indicator measurableSet_Ioo]
    refine lintegral_congr fun r => ?_
    by_cases hr : r ∈ Set.Ioo (0 : ℝ) 1
    · rw [indicator_of_mem hr]
      have hT : ∀ s, T s r = (Set.Ioo r 1).indicator (fun s => φ r * (ENNReal.ofReal (w s r) *
          ENNReal.ofReal (dens k (Fin.tail δ) (Fin.tail α) s))) s := by
        intro s
        simp only [T, F]
        by_cases h1 : s ∈ Set.Ioo r 1
        · rw [indicator_of_mem h1, indicator_of_mem (show s ∈ Set.Ioo (0 : ℝ) 1 from
            ⟨hr.1.trans h1.1, h1.2⟩), indicator_of_mem (show (s, r) ∈
            {p : ℝ × ℝ | 0 < p.2 ∧ p.2 < p.1} from ⟨hr.1, h1.1⟩), mul_assoc]
        · rw [indicator_of_notMem h1]
          by_cases h2 : s ∈ Set.Ioo (0 : ℝ) 1
          · rw [indicator_of_mem h2, indicator_of_notMem (show (s, r) ∉
              {p : ℝ × ℝ | 0 < p.2 ∧ p.2 < p.1} from fun h => h1 ⟨h.2, h2.2⟩), zero_mul]
          · exact indicator_of_notMem h2 _
      simp only [hT]
      have hmeas : Measurable fun s => ENNReal.ofReal (w s r) *
          ENNReal.ofReal (dens k (Fin.tail δ) (Fin.tail α) s) :=
        (ENNReal.measurable_ofReal.comp (by simp only [w]; fun_prop)).mul
          (ENNReal.measurable_ofReal.comp (measurable_dens _ _ hδ'))
      rw [lintegral_indicator measurableSet_Ioo, lintegral_const_mul _ hmeas]
      congr 1
      -- the inner integral
      set c' : ℝ := (∏ i, (Fin.tail δ i : ℝ))⁻¹
      let g : ℝ → ℝ := fun s => w s r * (c' * s⁻¹ * Hn k (lam (Fin.tail δ) (Fin.tail α)) s)
      have hcg : ContinuousOn g (Set.Icc r 1) := by
        have hH := (Hn_contOn (Fin.tail δ) (Fin.tail α) hδ').mono
          (fun s (hs : s ∈ Set.Icc r 1) => (⟨hr.1.trans_le hs.1, hs.2⟩ : s ∈ Set.Ioc (0 : ℝ) 1))
        refine (ContinuousOn.mul ?_ ((continuousOn_const.mul ?_).mul hH))
        · intro s hs
          have hs0 : 0 < s := hr.1.trans_le hs.1
          exact ((continuousAt_const.mul (continuousAt_id.rpow_const (Or.inl hs0.ne'))).div_const
            _).continuousWithinAt
        · exact continuousOn_inv₀.mono fun s hs => (hr.1.trans_le hs.1).ne'
      have hgi : IntegrableOn g (Set.Ioo r 1) :=
        (hcg.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
      have hg0 : ∀ s ∈ Set.Ioo r 1, 0 ≤ g s := fun s hs => by
        have hs0 : 0 < s := hr.1.trans hs.1
        refine mul_nonneg (hw s r hs0 hr.1) (mul_nonneg (mul_nonneg (by positivity)
          (inv_nonneg.2 hs0.le)) (Hn_nonneg k _ hs0 hs.2.le))
      rw [setLIntegral_congr_fun measurableSet_Ioo (g := fun s => ENNReal.ofReal (g s))
        fun s hs => by
          rw [← ENNReal.ofReal_mul (hw s r (hr.1.trans hs.1) hr.1),
            dens_formula _ _ ⟨hr.1.trans hs.1, hs.2⟩],
        ← ofReal_integral_eq_lintegral_ofReal hgi
          ((ae_restrict_iff' measurableSet_Ioo).2 (Filter.Eventually.of_forall hg0))]
      congr 1
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hr.2.le,
        dens_formula δ α hr]
      simp only [Hn, g, w]
      rw [show (∫ s in r..1, r ^ (lam δ α 0 - 1) * s ^ (-lam δ α 0) / (δ 0 : ℝ) *
          (c' * s⁻¹ * Hn k (lam (Fin.tail δ) (Fin.tail α)) s)) =
          (r ^ (lam δ α 0 - 1) / δ 0 * c') *
            ∫ s in r..1, Hn k (Fin.tail (lam δ α)) s * s ^ (-lam δ α 0 - 1) by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun s hs => ?_
        have hs0 := LogMono.uIcc_pos hr.1 hr.2.le hs
        show _ = _ * (Hn k (Fin.tail (lam δ α)) s * s ^ (-lam δ α 0 - 1))
        rw [show -lam δ α 0 - 1 = -lam δ α 0 + (-1) by ring, Real.rpow_add hs0, Real.rpow_neg_one]
        rw [show Fin.tail (lam δ α) = lam (Fin.tail δ) (Fin.tail α) from rfl]
        ring
        ]
      rw [Fin.prod_univ_succ, Real.rpow_sub_one hr.1.ne']
      simp only [c', Fin.tail]
      field_simp
    · rw [indicator_of_notMem hr]
      have : ∀ s, T s r = 0 := by
        intro s
        simp only [T, F]
        by_cases hs : s ∈ Set.Ioo (0 : ℝ) 1
        · rw [indicator_of_mem hs, indicator_of_notMem (show (s, r) ∉
            {p : ℝ × ℝ | 0 < p.2 ∧ p.2 < p.1} from fun h => hr ⟨h.1, h.2.trans hs.2⟩), zero_mul]
        · exact indicator_of_notMem hs _
      simp [this]

end SemialgMoments.MonoDens
