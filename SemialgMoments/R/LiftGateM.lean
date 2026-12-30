module

public import SemialgMoments.Families.LiftGateM
public import SemialgMoments.R.LiftGate

/-!
# The decomposition of a semialgebraic pair over `ℝ` into gate pieces (monomial form)

Real-parameter version (`SA univ`, real gates `R.Rect.Gate`) of `Families/LiftGateM.lean`.

`gateDecomp`: like `pieceDecomp`, but each piece is given by four OAI gates
(`Re u, Im u, Re b, Im b`) on the closed cube `[0,1]^N`, of the same dimension `N`.
-/

open MeasureTheory Filter Topology Set
open OAI.NumberTheory.Transcendence Geo
open_orig OAI.NumberTheory.Transcendence.Rect Problem26 Problem26.ThmZ

@[expose] public section
noncomputable section

namespace SemialgMoments.R.LiftGateM

open SemialgMoments

variable {N : ℕ}

/-- `u` vanishes on the box, or is a monomial with nonnegative exponents times a unit gate. -/
def MonoGate (u : BoxSpace N → ℝ) : Prop := (∀ x ∈ box, u x = 0) ∨ ∃ d, 0 ≤ d ∧ Order d u

/-- `gate_of_moments`, remembering the monomial form. -/
lemma gate_of_momentsM {f b : BoxSpace N → ℝ} (hf : Ready f) (hb : Ready b)
    (hbn : ¬ ∀ x ∈ box, b x = 0) (hi : ∀ m : ℕ, IntegrableOn (fun y => f y ^ m * b y) box) :
    ∃ g, Gate g ∧ MonoGate g ∧ EqOn f g box := by
  rcases hf with h0 | ⟨d, hd⟩
  · exact ⟨_, Gate.zero, .inl fun _ _ => rfl, h0⟩
  obtain ⟨g, hg, he⟩ := gate_of_moments (.inr ⟨d, hd⟩) hb hbn hi
  have hd0 : 0 ≤ d := by
    obtain ⟨e, he'⟩ := hb.resolve_left hbn
    intro i
    by_contra hneg
    simp only [Pi.zero_apply, not_le] at hneg
    have h1 := Order.nonneg_of_integrable ((order_pow hd ((e i).natAbs + 1)).mul he')
      (hi ((e i).natAbs + 1)) i
    rw [Pi.add_apply, Pi.smul_apply, nsmul_eq_mul, Pi.zero_apply] at h1
    push_cast at h1
    have h2 : ((e i).natAbs : ℤ) = |e i| := Int.natCast_natAbs _
    nlinarith [le_abs_self (e i), abs_nonneg (e i)]
  exact ⟨g, hg, .inr ⟨d, hd0, hd.congr he⟩, he⟩

/-- **One chart.** -/
lemma chart_gatesM {f b : BoxSpace N → ℂ} (hf : Ready fun y => (f y).re)
    (hf' : Ready fun y => (f y).im) (hb : Ready fun y => (b y).re) (hb' : Ready fun y => (b y).im)
    (hfm : Measurable f) (hbm : AEStronglyMeasurable b (volume.restrict box))
    (hi : ∀ m : ℕ, IntegrableOn (fun y => f y ^ m * b y) box) :
    ∃ G : Fin 4 → BoxSpace N → ℝ, (∀ i, Gate (G i)) ∧ MonoGate (G 0) ∧ ∀ X : ℂ → ℂ, Measurable X →
      (∀ R : ℝ, ∃ C : ℝ, ∀ s, ‖s‖ ≤ R → ‖X s‖ ≤ C) →
      IntegrableOn (fun y => X (f y) * b y) box ∧ ∫ y in box, X (f y) * b y =
        ∫ x in Thimble.cube N, X ((G 0 x : ℂ) + Complex.I * G 1 x) *
          ((G 2 x : ℂ) + Complex.I * G 3 x) := by
  have hi0 : IntegrableOn b box := by simpa using hi 0
  obtain ⟨b₁, gb₁, eb₁⟩ := Ready.gate_of_integrable hb hi0.re
  obtain ⟨b₂, gb₂, eb₂⟩ := Ready.gate_of_integrable hb' hi0.im
  -- the two parts of `f`, unless `b = 0`
  have hdom : ∀ (u v : ℂ → ℝ), (∀ z, |u z| ≤ ‖z‖) → (∀ z, |v z| ≤ ‖z‖) → Continuous u →
      Continuous v → ∀ m : ℕ, IntegrableOn (fun y => u (f y) ^ m * v (b y)) box := by
    intro u v hu hv cu cv m
    refine Integrable.mono (hi m) ?_ (Eventually.of_forall fun y => ?_)
    · exact (((cu.measurable.comp hfm).pow_const m).aestronglyMeasurable).mul
        (cv.comp_aestronglyMeasurable hbm)
    · rw [norm_mul, norm_mul, norm_pow, norm_pow, Real.norm_eq_abs, Real.norm_eq_abs]
      exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (hu _) _) (hv _) (abs_nonneg _)
        (by positivity)
  have hfg : (∀ y ∈ box, b y = 0) ∨ ∃ u₁ u₂, Gate u₁ ∧ MonoGate u₁ ∧ Gate u₂ ∧
      EqOn (fun y => (f y).re) u₁ box ∧ EqOn (fun y => (f y).im) u₂ box := by
    by_cases h1 : ∀ y ∈ box, (b y).re = 0
    · by_cases h2 : ∀ y ∈ box, (b y).im = 0
      · exact .inl fun y hy => Complex.ext (h1 y hy) (h2 y hy)
      · right
        obtain ⟨u₁, g₁, m₁, e₁⟩ := gate_of_momentsM hf hb' h2 (hdom _ _ Complex.abs_re_le_norm
          Complex.abs_im_le_norm Complex.continuous_re Complex.continuous_im)
        obtain ⟨u₂, g₂, e₂⟩ := gate_of_moments hf' hb' h2 (hdom _ _ Complex.abs_im_le_norm
          Complex.abs_im_le_norm Complex.continuous_im Complex.continuous_im)
        exact ⟨u₁, u₂, g₁, m₁, g₂, e₁, e₂⟩
    · right
      obtain ⟨u₁, g₁, m₁, e₁⟩ := gate_of_momentsM hf hb h1 (hdom _ _ Complex.abs_re_le_norm
        Complex.abs_re_le_norm Complex.continuous_re Complex.continuous_re)
      obtain ⟨u₂, g₂, e₂⟩ := gate_of_moments hf' hb h1 (hdom _ _ Complex.abs_im_le_norm
        Complex.abs_re_le_norm Complex.continuous_im Complex.continuous_re)
      exact ⟨u₁, u₂, g₁, m₁, g₂, e₁, e₂⟩
  obtain ⟨u₁, u₂, gu₁, mu₁, gu₂, hu⟩ : ∃ u₁ u₂, Gate u₁ ∧ MonoGate u₁ ∧ Gate u₂ ∧
      ∀ y ∈ box, b y = 0 ∨ f y = (u₁ y : ℂ) + Complex.I * u₂ y := by
    rcases hfg with h | ⟨u₁, u₂, g₁, m₁, g₂, e₁, e₂⟩
    · exact ⟨_, _, Gate.zero, .inl fun _ _ => rfl, Gate.zero, fun y hy => .inl (h y hy)⟩
    · refine ⟨u₁, u₂, g₁, m₁, g₂, fun y hy => .inr ?_⟩
      rw [← e₁ hy, ← e₂ hy]
      apply Complex.ext <;> simp
  refine ⟨![u₁, u₂, b₁, b₂], by intro i; fin_cases i <;> assumption, mu₁, fun X hX hXb => ?_⟩
  have he : EqOn (fun y => X (f y) * b y)
      (fun y => X ((u₁ y : ℂ) + Complex.I * u₂ y) * ((b₁ y : ℂ) + Complex.I * b₂ y)) box := by
    intro y hy
    have h1 : b y = (b₁ y : ℂ) + Complex.I * b₂ y := by
      rw [← eb₁ hy, ← eb₂ hy]
      apply Complex.ext <;> simp
    rcases hu y hy with h | h
    · simp only [h, ← h1, mul_zero]
    · simp only [h, ← h1]
  constructor
  · have hc : ContinuousOn (fun y => (u₁ y : ℂ) + Complex.I * u₂ y) tile :=
      (Complex.continuous_ofReal.comp_continuousOn gu₁.cont).add
        (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn gu₂.cont))
    obtain ⟨R, hR⟩ := compact_tile.exists_bound_of_continuousOn hc
    obtain ⟨C, hC⟩ := hXb R
    refine Integrable.mono' (hi0.norm.const_mul C)
      ((hX.comp hfm).aestronglyMeasurable.mul hbm) ?_
    filter_upwards [ae_restrict_mem open_box.measurableSet] with y hy
    rw [norm_mul]
    rcases hu y hy with h | h
    · simp [h]
    · exact mul_le_mul_of_nonneg_right
        (hC _ (by rw [h]; exact hR y (box_tile hy))) (norm_nonneg _)
  · rw [setIntegral_congr_fun open_box.measurableSet he,
      setIntegral_congr_set box_ae_eq_cube]
    rfl

/-! ## Assembly -/

/-- **The decomposition into gate pieces.** -/
theorem gateDecompM (N : ℕ) (f g : (Fin N → ℝ) → ℂ) (hf : SA Set.univ f) (hg : SA Set.univ g)
    (hint : ∀ m : ℕ, Integrable (fun x => f x ^ m * g x)) :
    ∃ (r : ℕ) (G : Fin r → Fin 4 → BoxSpace N → ℝ), (∀ k i, Gate (G k i)) ∧ (∀ k, MonoGate (G k 0)) ∧
      ∀ X : ℂ → ℂ, Measurable X → (∀ R : ℝ, ∃ C : ℝ, ∀ s, ‖s‖ ≤ R → ‖X s‖ ≤ C) →
        Integrable (fun x => X (f x) * g x) ∧ ∫ x, X (f x) * g x =
          ∑ k, ∫ x in Thimble.cube N, X ((G k 0 x : ℂ) + Complex.I * G k 1 x) *
            ((G k 2 x : ℂ) + Complex.I * G k 3 x) := by
  haveI : SA.QE := SA.QE.assembled
  obtain ⟨J, hJ, hJe⟩ := jac_sig_sa (N := N)
  have hs := sa_sig (N := N)
  let f' : BoxSpace N → ℂ := fun y => f (sig y)
  let g' : BoxSpace N → ℂ := fun y => ((|J y| : ℝ) : ℂ) * g (sig y)
  have hf' : SA Set.univ f' := hf.comp hs
  have hg' : SA Set.univ g' := by have := hg.comp hs; simp only [g']; sadef
  obtain ⟨ι, _, τ, hcov, hτ⟩ := SemialgMoments.R.Rect.complete N
    (fun i : Fin 4 => ![fun y => (f' y).re, fun y => (f' y).im, fun y => (g' y).re,
      fun y => (g' y).im] i) (by
        intro i; fin_cases i <;> simp <;> sadef)
  have := Fintype.ofFinite ι
  have hR : ∀ k, (Ready fun y => (f' (τ k y)).re) ∧ (Ready fun y => (f' (τ k y)).im) ∧
      (Ready fun y => (g' (τ k y)).re) ∧ (Ready fun y => (g' (τ k y)).im) := fun k =>
    ⟨(hτ k).2 0, (hτ k).2 1, (hτ k).2 2, (hτ k).2 3⟩
  have hfm := sa_measurable_complex hf'
  have hgm := sa_measurable_complex hg'
  -- transport to the box
  have hbox : ∀ X : ℂ → ℂ, EqOn (fun y => |jac sig y| • (X (f (sig y)) * g (sig y)))
      (fun y => X (f' y) * g' y) box := by
    intro X y hy
    simp only [f', g', hJe hy, Complex.real_smul]
    ring
  have hsa : ∀ k, Measurable (τ k) := fun k => sa_measurable_vec (hcov.chart k).sa
  have hch : ∀ (X : ℂ → ℂ) k, (fun y => |jac (τ k) y| • (X (f' (τ k y)) * g' (τ k y))) =
      fun y => X (f' (τ k y)) * (((|jac (τ k) y| : ℝ) : ℂ) * g' (τ k y)) := by
    intro X k; funext y; rw [Complex.real_smul]; ring
  have hm : ∀ m : ℕ, IntegrableOn (fun y => f' y ^ m * g' y) box := fun m =>
    ((integrable_sig_iff _).mp (hint m)).congr_fun (hbox (· ^ m)) open_box.measurableSet
  have key : ∀ k, ∃ G : Fin 4 → BoxSpace N → ℝ, (∀ i, Gate (G i)) ∧ MonoGate (G 0) ∧ ∀ X : ℂ → ℂ, Measurable X →
      (∀ R : ℝ, ∃ C : ℝ, ∀ s, ‖s‖ ≤ R → ‖X s‖ ≤ C) →
      IntegrableOn (fun y => X (f' (τ k y)) * (((|jac (τ k) y| : ℝ) : ℂ) * g' (τ k y))) box ∧
      ∫ y in box, X (f' (τ k y)) * (((|jac (τ k) y| : ℝ) : ℂ) * g' (τ k y)) =
        ∫ x in Thimble.cube N, X ((G 0 x : ℂ) + Complex.I * G 1 x) *
          ((G 2 x : ℂ) + Complex.I * G 3 x) := by
    intro k
    obtain ⟨h1, h2, h3, h4⟩ := hR k
    refine chart_gatesM h1 h2 ?_ ?_ (hfm.comp (hsa k)) ?_ fun m => ?_
    · exact ((hτ k).1.abs.mul h3).congr fun y _ => by simp
    · exact ((hτ k).1.abs.mul h4).congr fun y _ => by simp
    · obtain ⟨K, hK, hKe⟩ := jac_sa_on_box (hcov.chart k)
      have : Measurable fun y => ((|K y| : ℝ) : ℂ) * g' (τ k y) :=
        (Complex.measurable_ofReal.comp (continuous_abs.measurable.comp (sa_measurable hK))).mul (hgm.comp (hsa k))
      refine this.aestronglyMeasurable.congr ?_
      filter_upwards [ae_restrict_mem open_box.measurableSet] with y hy
      rw [hKe hy]
    · have := (cover_integrableOn_iff hcov _).mp (hm m) k
      rwa [hch (· ^ m) k] at this
  choose p hpg hpm hp using key
  let e := Fintype.equivFin ι
  refine ⟨Fintype.card ι, fun i => p (e.symm i), fun k i => hpg _ i, fun k => hpm _, fun X hX hXb => ?_⟩
  have hI : IntegrableOn (fun y => X (f' y) * g' y) box := by
    rw [cover_integrableOn_iff hcov]
    intro k
    rw [hch X k]
    exact (hp k X hX hXb).1
  constructor
  · rw [integrable_sig_iff]
    exact hI.congr_fun (hbox X).symm open_box.measurableSet
  · rw [integral_sig, setIntegral_congr_fun open_box.measurableSet (hbox X),
      cover_integral hcov hI, ← e.symm.sum_comp]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hch X]
    exact (hp _ X hX hXb).2

end SemialgMoments.R.LiftGateM

end
