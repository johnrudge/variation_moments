module

public import SemialgMoments.New.OneVarStructureParam

/-!
# Meromorphy at the ends, and the decomposition of the line

* `EndMero1`, `endMero1_*`: a real function with a polynomial relation, continuous off a finite
  set, is meromorphic in a Puiseux parameter at every finite end (from either side) and at `±∞`.
* `Raw f g F`: the hypotheses on a one-variable pair off the finite set `F`.
* `Raw.arcMoments`: the moments `∫ f^m g` over the line are arc moments.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology Metric Polynomial

namespace SemialgMoments.OneVar

open Monodromy

/-! ### Meromorphy in a Puiseux parameter -/

/-- One function, meromorphic in the parameter of the family `T`. -/
def EndMero1 (h : ℝ → ℂ) (T : ℕ → ℝ → ℝ) : Prop :=
  ∃ (N : ℕ) (F : ℂ → ℂ), 0 < N ∧ MeromorphicAt F 0 ∧ ∀ᶠ u : ℝ in 𝓝[>] 0, F (u : ℂ) = h (T N u)

theorem tendsto_pow_nhdsGT {k : ℕ} (hk : 0 < k) :
    Tendsto (fun u : ℝ => u ^ k) (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
  · have h : Tendsto (fun u : ℝ => u ^ k) (𝓝 0) (𝓝 (0 ^ k)) := (continuous_pow k).tendsto 0
    rw [zero_pow hk.ne'] at h
    exact h.mono_left nhdsWithin_le_nhds
  · exact eventually_nhdsWithin_of_forall fun u (hu : 0 < u) => pow_pos hu k

theorem EndMero1.raise {h : ℝ → ℂ} {T : ℕ → ℝ → ℝ} (hT : ∀ N k u, T (N * k) u = T N (u ^ k))
    {N : ℕ} {F : ℂ → ℂ} (hF : MeromorphicAt F 0)
    (he : ∀ᶠ u : ℝ in 𝓝[>] 0, F (u : ℂ) = h (T N u)) {k : ℕ} (hk : 0 < k) :
    MeromorphicAt (fun z => F (z ^ k)) 0 ∧
      ∀ᶠ u : ℝ in 𝓝[>] 0, F ((u : ℂ) ^ k) = h (T (N * k) u) := by
  refine ⟨meromorphicAt_comp_pow hF hk, ?_⟩
  filter_upwards [(tendsto_pow_nhdsGT hk).eventually he] with u hu
  rw [hT, ← hu]; push_cast; rfl

theorem EndMero1.common {h₁ h₂ : ℝ → ℂ} {T : ℕ → ℝ → ℝ}
    (hT : ∀ N k u, T (N * k) u = T N (u ^ k)) (H₁ : EndMero1 h₁ T) (H₂ : EndMero1 h₂ T) :
    ∃ (N : ℕ) (F₁ F₂ : ℂ → ℂ), 0 < N ∧ MeromorphicAt F₁ 0 ∧ MeromorphicAt F₂ 0 ∧
      ∀ᶠ u : ℝ in 𝓝[>] 0, F₁ (u : ℂ) = h₁ (T N u) ∧ F₂ (u : ℂ) = h₂ (T N u) := by
  obtain ⟨N₁, F₁, hN₁, hF₁, he₁⟩ := H₁
  obtain ⟨N₂, F₂, hN₂, hF₂, he₂⟩ := H₂
  obtain ⟨m₁, e₁⟩ := EndMero1.raise hT hF₁ he₁ hN₂
  obtain ⟨m₂, e₂⟩ := EndMero1.raise hT hF₂ he₂ hN₁
  refine ⟨N₁ * N₂, _, _, Nat.mul_pos hN₁ hN₂, m₁, m₂, ?_⟩
  rw [Nat.mul_comm N₂ N₁] at e₂
  filter_upwards [e₁, e₂] with u h1 h2 using ⟨h1, h2⟩

theorem EndMero1.add_mul_I {h₁ h₂ : ℝ → ℂ} {T : ℕ → ℝ → ℝ}
    (hT : ∀ N k u, T (N * k) u = T N (u ^ k)) (H₁ : EndMero1 h₁ T) (H₂ : EndMero1 h₂ T) :
    EndMero1 (fun x => h₁ x + h₂ x * Complex.I) T := by
  obtain ⟨N, F₁, F₂, hN, hF₁, hF₂, he⟩ := EndMero1.common hT H₁ H₂
  refine ⟨N, fun z => F₁ z + F₂ z * Complex.I, hN, hF₁.add (hF₂.mul (MeromorphicAt.const _ _)), ?_⟩
  filter_upwards [he] with u hu
  rw [hu.1, hu.2]

theorem endMero_of {f g : ℝ → ℂ} {T : ℕ → ℝ → ℝ}
    (hT : ∀ N k u, T (N * k) u = T N (u ^ k)) (H₁ : EndMero1 f T) (H₂ : EndMero1 g T) :
    EndMero f g T := by
  obtain ⟨N, F₁, F₂, hN, hF₁, hF₂, he⟩ := EndMero1.common hT H₁ H₂
  exact ⟨N, F₁, F₂, hN, hF₁, hF₂, he⟩

/-- `P(-x, y)`. -/
def negX (P : ℂ[X][X]) : ℂ[X][X] := P.map (compRingHom (C (-1) * X))

theorem spec_negX (P : ℂ[X][X]) (z : ℂ) : spec (negX P) z = spec P (-z) := by
  rw [spec, negX, Polynomial.map_map]
  congr 1
  ext <;> simp

theorem negX_ne_zero {P : ℂ[X][X]} (hP : P ≠ 0) : negX P ≠ 0 := by
  rw [negX]
  refine (Polynomial.map_ne_zero_iff ?_).2 hP
  intro a b hab
  have h2 : ∀ q : ℂ[X], (q.comp (C (-1) * X)).comp (C (-1) * X) = q := fun q => by
    rw [comp_assoc]
    have : (C (-1 : ℂ) * X).comp (C (-1) * X) = X := by
      simp only [mul_comp, C_comp, X_comp, ← mul_assoc, ← C_mul]; simp
    rw [this, comp_X]
  have := congrArg (fun q : ℂ[X] => q.comp (C (-1) * X)) hab
  simpa only [coe_compRingHom, h2] using this

theorem eventually_cofinite_neg {q : ℝ → Prop} (h : ∀ᶠ x in cofinite, q x) :
    ∀ᶠ x in cofinite, q (-x) :=
  (neg_injective.tendsto_cofinite).eventually h

/-- The four ends, for one function. -/
theorem endMero1_all {h : ℝ → ℂ} {P : ℂ[X][X]} (hP : P ≠ 0)
    (hroot : ∀ x : ℝ, (spec P (x : ℂ)).eval (h x) = 0)
    (hcont : ∀ᶠ x in cofinite, ContinuousAt h x) :
    (∀ c : ℝ, EndMero1 h (fun N u => c + u ^ N)) ∧ (∀ c : ℝ, EndMero1 h (fun N u => c - u ^ N)) ∧
      EndMero1 h (fun N u => (u ^ N)⁻¹) ∧ EndMero1 h (fun N u => -(u ^ N)⁻¹) := by
  have hGT : ∀ c : ℝ, 𝓝[>] c ≤ cofinite := fun c =>
    (nhdsWithin_mono c (show Ioi c ⊆ {c}ᶜ from fun u (hu : c < u) => hu.ne')).trans
      (nhdsNE_le_cofinite c)
  have hroot' : ∀ x : ℝ, (spec (negX P) (x : ℂ)).eval (h (-x)) = 0 := fun x => by
    rw [spec_negX]; simpa using hroot (-x)
  have hcont' : ∀ᶠ x in cofinite, ContinuousAt (fun y => h (-y)) x :=
    (eventually_cofinite_neg hcont).mono fun x hx =>
      ContinuousAt.comp (g := h) (f := fun y : ℝ => -y) hx continuous_neg.continuousAt
  refine ⟨fun c => ?_, fun c => ?_, ?_, ?_⟩
  · obtain ⟨N, F, hN, hF, he⟩ := puiseux_right (c := c) hP (Eventually.of_forall hroot)
      (hcont.filter_mono (hGT c))
    exact ⟨N, F, hN, hF, he⟩
  · obtain ⟨N, F, hN, hF, he⟩ := puiseux_right (c := -c) (negX_ne_zero hP)
      (Eventually.of_forall hroot') (hcont'.filter_mono (hGT (-c)))
    refine ⟨N, F, hN, hF, he.mono fun u hu => ?_⟩
    rw [hu]; congr 1; ring
  · obtain ⟨N, F, hN, hF, he⟩ := puiseux_top hP (Eventually.of_forall hroot)
      (hcont.filter_mono atTop_le_cofinite)
    exact ⟨N, F, hN, hF, he⟩
  · obtain ⟨N, F, hN, hF, he⟩ := puiseux_top (negX_ne_zero hP) (Eventually.of_forall hroot')
      (hcont'.filter_mono atTop_le_cofinite)
    exact ⟨N, F, hN, hF, he⟩

/-! ### The decomposition of the line -/

/-- The hypotheses on a one-variable pair `(f, g)` off the finite set `F`. -/
structure Raw (f g : ℝ → ℂ) (F : Set ℝ) : Prop where
  fin : F.Finite
  zero : (0 : ℝ) ∈ F
  cf : ∀ x ∉ F, CxAn f x
  cg : ∀ x ∉ F, CxAn g x
  cw : ∀ x ∉ F, CxAn (fun y => g y / deriv f y) x
  int : ∀ m : ℕ, Integrable (fun x => f x ^ m * g x)
  curve : ∀ x ∉ F, deriv f x ≠ 0 → ∃ p : ℂ[X][X], QPoly2 p ∧ (Regular p)ᶜ.Finite ∧
    ∀ᶠ y in 𝓝 x, (spec p (f y)).eval (g y / deriv f y) = 0
  e1 : ∀ c : ℝ, EndMero f g (fun N u => c + u ^ N)
  e2 : ∀ c : ℝ, EndMero f g (fun N u => c - u ^ N)
  e3 : EndMero f g (fun N u => (u ^ N)⁻¹)
  e4 : EndMero f g (fun N u => -(u ^ N)⁻¹)

/-- The open interval with optional ends. -/
def Jset (lo hi : Option ℝ) : Set ℝ := {x | (∀ c ∈ lo, c < x) ∧ (∀ c ∈ hi, x < c)}

theorem Jset_some_some (c d : ℝ) : Jset (some c) (some d) = Ioo c d := by ext; simp [Jset]
theorem Jset_none_some (d : ℝ) : Jset none (some d) = Iio d := by ext; simp [Jset]
theorem Jset_some_none (c : ℝ) : Jset (some c) none = Ioi c := by ext; simp [Jset]
theorem Jset_none_none : Jset none none = univ := by ext; simp [Jset]

theorem isOpen_Jset (lo hi : Option ℝ) : IsOpen (Jset lo hi) := by
  cases lo <;> cases hi
  · rw [Jset_none_none]; exact isOpen_univ
  · rw [Jset_none_some]; exact isOpen_Iio
  · rw [Jset_some_none]; exact isOpen_Ioi
  · rw [Jset_some_some]; exact isOpen_Ioo

theorem isPreconnected_Jset (lo hi : Option ℝ) : IsPreconnected (Jset lo hi) := by
  cases lo <;> cases hi
  · rw [Jset_none_none]; exact isPreconnected_univ
  · rw [Jset_none_some]; exact isPreconnected_Iio
  · rw [Jset_some_none]; exact isPreconnected_Ioi
  · rw [Jset_some_some]; exact isPreconnected_Ioo

theorem Jset_inter_Iio {lo hi : Option ℝ} {x : ℝ} (hx : x ∈ Jset lo hi) :
    Jset lo hi ∩ Iio x = Jset lo (some x) := by
  ext y
  simp only [Jset, mem_inter_iff, Set.mem_ofPred_eq, mem_Iio, Option.mem_def, Option.some.injEq,
    forall_eq']
  exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, fun c hc => h.2.trans (hx.2 c hc)⟩, h.2⟩⟩

theorem Jset_inter_Ioi {lo hi : Option ℝ} {x : ℝ} (hx : x ∈ Jset lo hi) :
    Jset lo hi ∩ Ioi x = Jset (some x) hi := by
  ext y
  simp only [Jset, mem_inter_iff, Set.mem_ofPred_eq, mem_Ioi, Option.mem_def, Option.some.injEq,
    forall_eq']
  exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨fun c hc => (hx.1 c hc).trans h.1, h.2⟩, h.1⟩⟩

theorem integral_Jset_split {lo hi : Option ℝ} {x : ℝ} (hx : x ∈ Jset lo hi) {G : ℝ → ℂ}
    (hG : IntegrableOn G (Jset lo hi)) :
    ∫ y in Jset lo hi, G y = (∫ y in Jset lo (some x), G y) + ∫ y in Jset (some x) hi, G y := by
  rw [← integral_inter_add_sdiff (measurableSet_Iio (a := x)) hG, Jset_inter_Iio hx]
  congr 1
  apply setIntegral_congr_set
  rw [← Jset_inter_Ioi hx, Set.sdiff_eq, compl_Iio]
  exact Filter.EventuallyEqSet.inter (Filter.EventuallyEq.refl _ _) Ioi_ae_eq_Ici.symm

theorem exists_ne_sub {J L : Set ℝ} (hJ : IsPreconnected J) {h : ℝ → ℂ}
    (hh : ∀ y ∈ J, CxAn h y) (hx : ∃ x ∈ J, h x ≠ 0) (hLo : IsOpen L) (hLJ : L ⊆ J)
    (hLne : L.Nonempty) : ∃ x ∈ L, h x ≠ 0 := by
  by_contra hc
  push Not at hc
  obtain ⟨y, hy⟩ := hLne
  obtain ⟨x, hxJ, hx0⟩ := hx
  exact hx0 (cxAn_eq_zero hJ hh (hLJ hy)
    (by filter_upwards [hLo.mem_nhds hy] with z hz using hc z hz) x hxJ)

theorem cxAn_spec_eval {f w : ℝ → ℂ} {x : ℝ} (p : ℂ[X][X]) (hf : CxAn f x) (hw : CxAn w x) :
    CxAn (fun y => (spec p (f y)).eval (w y)) x := by
  obtain ⟨Hf, hHf, hfe⟩ := hf
  obtain ⟨Hw, hHw, hwe⟩ := hw
  refine ⟨fun z => (spec p (Hf z)).eval (Hw z), ?_, ?_⟩
  · exact AnalyticAt.comp (g := fun y : ℂ × ℂ => (spec p y.1).eval y.2)
      (f := fun z => (Hf z, Hw z)) (analyticAt_spec_eval _) (hHf.prod hHw)
  · filter_upwards [hfe, hwe] with y h1 h2
    rw [h1, h2]

theorem Jset_nonempty_left {lo hi : Option ℝ} {x : ℝ} (hx : x ∈ Jset lo hi) :
    (Jset lo (some x)).Nonempty := by
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 (isOpen_Jset lo hi) x hx
  refine ⟨x - ε / 2, ?_⟩
  rw [← Jset_inter_Iio hx]
  exact ⟨hb (by rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith),
    show x - ε / 2 < x by linarith⟩

theorem Jset_nonempty_right {lo hi : Option ℝ} {x : ℝ} (hx : x ∈ Jset lo hi) :
    (Jset (some x) hi).Nonempty := by
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 (isOpen_Jset lo hi) x hx
  refine ⟨x + ε / 2, ?_⟩
  rw [← Jset_inter_Ioi hx]
  exact ⟨hb (by rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith),
    show x < x + ε / 2 by linarith⟩

variable {f g : ℝ → ℂ} {F : Set ℝ}

/-- An interval free of exceptional points. -/
theorem Raw.base (R : Raw f g F) (lo hi : Option ℝ) (hJF : ∀ x ∈ Jset lo hi, x ∉ F) :
    ArcMoments (fun m => ∫ x in Jset lo hi, f x ^ m * g x) := by
  have hJo := isOpen_Jset lo hi
  have hJc := isPreconnected_Jset lo hi
  have hint : ∀ m : ℕ, IntegrableOn (fun x => f x ^ m * g x) (Jset lo hi) :=
    fun m => (R.int m).integrableOn
  by_cases hg0 : ∀ x ∈ Jset lo hi, g x = 0
  · exact ArcMoments.zero.congr fun m =>
      setIntegral_eq_zero_of_forall_eq_zero fun x hx => by rw [hg0 x hx, mul_zero]
  by_cases hf0 : ∀ x ∈ Jset lo hi, deriv f x = 0
  · rcases (Jset lo hi).eq_empty_or_nonempty with he | ⟨x0, hx0⟩
    · exact ArcMoments.zero.congr fun m => by rw [he]; simp
    · have hconst : ∀ x ∈ Jset lo hi, f x = f x0 := fun x hx =>
        hJo.is_const_of_deriv_eq_zero hJc
          (fun y hy => (R.cf y (hJF y hy)).analyticAt.differentiableAt.differentiableWithinAt)
          (fun y hy => hf0 y hy) hx hx0
      refine (ArcMoments.point (∫ x in Jset lo hi, g x) (f x0)).congr fun m => ?_
      rw [setIntegral_congr_fun hJo.measurableSet
        (fun x hx => by rw [hconst x hx] : ∀ x ∈ Jset lo hi, f x ^ m * g x = f x0 ^ m * g x),
        integral_const_mul, mul_comm]
  push Not at hg0 hf0
  obtain ⟨x1, hx1, hdx1⟩ := hf0
  obtain ⟨p, hq, hreg, hev⟩ := R.curve x1 (hJF x1 hx1) hdx1
  have hz : ∀ x ∈ Jset lo hi, (spec p (f x)).eval (g x / deriv f x) = 0 :=
    cxAn_eq_zero hJc (fun y hy => cxAn_spec_eval p (R.cf y (hJF y hy)) (R.cw y (hJF y hy)))
      hx1 hev
  have hGood : Good f g p (Jset lo hi) :=
    ⟨fun x hx => R.cf x (hJF x hx), fun x hx => R.cg x (hJF x hx), hint, fun x hx _ => hz x hx⟩
  have hsubL : Jset lo (some x1) ⊆ Jset lo hi := by
    rw [← Jset_inter_Iio hx1]; exact inter_subset_left
  have hsubR : Jset (some x1) hi ⊆ Jset lo hi := by
    rw [← Jset_inter_Ioi hx1]; exact inter_subset_left
  have hd' : ∃ x ∈ Jset lo hi, deriv f x ≠ 0 := ⟨x1, hx1, hdx1⟩
  have hcd : ∀ y ∈ Jset lo hi, CxAn (fun x => deriv f x) y := fun y hy => (hGood.cf y hy).deriv
  have hgL := exists_ne_sub hJc hGood.cg hg0 (isOpen_Jset lo (some x1)) hsubL
    (Jset_nonempty_left hx1)
  have hdL := exists_ne_sub hJc hcd hd' (isOpen_Jset lo (some x1)) hsubL
    (Jset_nonempty_left hx1)
  have hgR := exists_ne_sub hJc hGood.cg hg0 (isOpen_Jset (some x1) hi) hsubR
    (Jset_nonempty_right hx1)
  have hdR := exists_ne_sub hJc hcd hd' (isOpen_Jset (some x1) hi) hsubR
    (Jset_nonempty_right hx1)
  have hx1F := hJF x1 hx1
  have h0J : (0 : ℝ) ∉ Jset lo hi := fun h => hJF 0 h R.zero
  have hL : ArcMoments (fun m => ∫ x in Jset lo (some x1), f x ^ m * g x) := by
    have hGL := hGood.mono hsubL
    cases lo with
    | none =>
      rw [Jset_none_some] at hGL hgL hdL ⊢
      have hneg : x1 < 0 := by
        by_contra hge
        push Not at hge
        exact h0J ⟨by simp, fun c hc => hge.trans_lt (hx1.2 c hc)⟩
      exact half_left_inf hneg hq hreg hGL (R.cf x1 hx1F) (R.cg x1 hx1F) R.e4 hgL hdL
    | some c =>
      rw [Jset_some_some] at hGL hgL hdL ⊢
      exact half_left_fin (hx1.1 c rfl) hq hreg hGL (R.cf x1 hx1F) (R.cg x1 hx1F) (R.e1 c)
        hgL hdL
  have hR : ArcMoments (fun m => ∫ x in Jset (some x1) hi, f x ^ m * g x) := by
    have hGR := hGood.mono hsubR
    cases hi with
    | none =>
      rw [Jset_some_none] at hGR hgR hdR ⊢
      have hpos : 0 < x1 := by
        by_contra hle
        push Not at hle
        exact h0J ⟨fun c hc => (hx1.1 c hc).trans_le hle, by simp⟩
      exact half_right_inf hpos hq hreg hGR (R.cf x1 hx1F) (R.cg x1 hx1F) R.e3 hgR hdR
    | some c =>
      rw [Jset_some_some] at hGR hgR hdR ⊢
      exact half_right_fin (hx1.2 c rfl) hq hreg hGR (R.cf x1 hx1F) (R.cg x1 hx1F) (R.e2 c)
        hgR hdR
  exact (hL.add hR).congr fun m => integral_Jset_split hx1 (hint m)

/-- Every interval: induction on the number of exceptional points inside. -/
theorem Raw.arcMoments_Jset (R : Raw f g F) : ∀ (n : ℕ) (lo hi : Option ℝ),
    (F ∩ Jset lo hi).ncard = n → ArcMoments (fun m => ∫ x in Jset lo hi, f x ^ m * g x) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro lo hi hn
    by_cases hemp : ∀ x ∈ Jset lo hi, x ∉ F
    · exact R.base lo hi hemp
    push Not at hemp
    obtain ⟨c, hcJ, hcF⟩ := hemp
    have hfin : (F ∩ Jset lo hi).Finite := R.fin.subset inter_subset_left
    have hL : (F ∩ Jset lo (some c)).ncard < n := by
      rw [← hn]
      refine Set.ncard_lt_ncard ⟨fun x hx => ⟨hx.1, ?_⟩, fun hsub => ?_⟩ hfin
      · rw [← Jset_inter_Iio hcJ] at hx; exact hx.2.1
      · have := (hsub ⟨hcF, hcJ⟩).2
        rw [← Jset_inter_Iio hcJ] at this
        exact lt_irrefl c this.2
    have hR : (F ∩ Jset (some c) hi).ncard < n := by
      rw [← hn]
      refine Set.ncard_lt_ncard ⟨fun x hx => ⟨hx.1, ?_⟩, fun hsub => ?_⟩ hfin
      · rw [← Jset_inter_Ioi hcJ] at hx; exact hx.2.1
      · have := (hsub ⟨hcF, hcJ⟩).2
        rw [← Jset_inter_Ioi hcJ] at this
        exact lt_irrefl c this.2
    exact ((ih _ hL lo (some c) rfl).add (ih _ hR (some c) hi rfl)).congr fun m =>
      integral_Jset_split hcJ (R.int m).integrableOn

/-- **The moments of a one-variable pair are arc moments.** -/
theorem Raw.arcMoments (R : Raw f g F) : ArcMoments (fun m => ∫ x, f x ^ m * g x) := by
  have := R.arcMoments_Jset _ none none rfl
  rw [Jset_none_none] at this
  simpa using this

end SemialgMoments.OneVar
