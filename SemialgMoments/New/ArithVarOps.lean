module

public import SemialgMoments.New.ArithVarDefs

/-!
# Arithmetic variation: stability of the coefficient bound under `ℚ̄(t)[∂_t]`

The last step of Theorem B of `paper/arithmetic_variation.tex`: a convergent Puiseux–log expansion
whose coefficients of `(log t)^j` lie in an antitone family `W j` of `ℚ̄`-subspaces of `ℂ` keeps
this property under any differential operator with coefficients in `ℚ̄(t)`.
-/

@[expose] public section
noncomputable section

namespace SemialgMoments.ArithVar

open Complex Filter Topology Set Problem26

/-! ## Taylor coefficients at `0` -/

/-- The `m`-th Taylor coefficient of `f` at `0`. -/
def opsT (m : ℕ) (f : ℂ → ℂ) : ℂ := iteratedDeriv m f 0 / (m.factorial : ℂ)

theorem opsT_congr {f g : ℂ → ℂ} (h : f =ᶠ[𝓝 0] g) (m : ℕ) : opsT m f = opsT m g := by
  rw [opsT, opsT, h.iteratedDeriv_eq]

theorem opsT_add {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) (m : ℕ) :
    opsT m (fun z => f z + g z) = opsT m f + opsT m g := by
  have := iteratedDeriv_add (n := m) (x := (0 : ℂ)) (f := f) (g := g)
    hf.contDiffAt hg.contDiffAt
  rw [opsT, opsT, opsT, ← add_div, ← this]
  rfl

theorem opsT_mul {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) (m : ℕ) :
    opsT m (fun z => f z * g z) =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal m, opsT p.1 f * opsT p.2 g := by
  have := iteratedDeriv_mul (n := m) (x := (0 : ℂ)) (f := f) (g := g)
    hf.contDiffAt hg.contDiffAt
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have h2 : opsT m (fun z => f z * g z) = iteratedDeriv m (f * g) 0 / (m.factorial : ℂ) := rfl
  rw [h2, this, Finset.sum_div]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  have hc : ((m.choose i : ℕ) : ℂ) * (i.factorial : ℂ) * ((m - i).factorial : ℂ) =
      (m.factorial : ℂ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hi'
  have h1 : (i.factorial : ℂ) ≠ 0 := by exact_mod_cast i.factorial_ne_zero
  have h3 : ((m - i).factorial : ℂ) ≠ 0 := by exact_mod_cast (m - i).factorial_ne_zero
  have h4 : (m.factorial : ℂ) ≠ 0 := by exact_mod_cast m.factorial_ne_zero
  have h0 : ((m.choose i : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hi').ne'
  simp only [opsT]
  rw [← hc]
  field_simp

theorem opsT_deriv (f : ℂ → ℂ) (m : ℕ) :
    opsT m (deriv f) = ((m : ℂ) + 1) * opsT (m + 1) f := by
  have h4 : (m.factorial : ℂ) ≠ 0 := by exact_mod_cast m.factorial_ne_zero
  have h5 : ((m : ℂ) + 1) ≠ 0 := by exact_mod_cast m.succ_ne_zero
  rw [opsT, opsT, iteratedDeriv_succ', Nat.factorial_succ]
  push_cast
  field_simp

theorem opsT_of_hasSum {f : ℂ → ℂ} {b : ℕ → ℂ}
    (h : ∀ᶠ z in 𝓝 (0 : ℂ), HasSum (fun n => b n * z ^ n) (f z)) :
    AnalyticAt ℂ f 0 ∧ ∀ m, opsT m f = b m := by
  have hp : HasFPowerSeriesAt f (FormalMultilinearSeries.ofScalars ℂ b) 0 := by
    rw [hasFPowerSeriesAt_iff]
    filter_upwards [h] with z hz
    simpa [mul_comm] using hz
  refine ⟨hp.analyticAt, fun m => ?_⟩
  have h2 := hp.analyticAt.hasFPowerSeriesAt
  have h3 := congrArg (fun p => FormalMultilinearSeries.coeff p m) (h2.eq_formalMultilinearSeries hp)
  simpa [opsT] using h3

theorem opsT_hasSum {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) :
    ∀ᶠ z in 𝓝 (0 : ℂ), HasSum (fun n => opsT n f * z ^ n) (f z) := by
  have h2 := hasFPowerSeriesAt_iff.1 hf.hasFPowerSeriesAt
  filter_upwards [h2] with z hz
  simpa [mul_comm, opsT] using hz

/-! ## Germs with Taylor coefficients in a subspace -/

/-- `f` is analytic at `0` with all Taylor coefficients in `S`. -/
def OpsGood (S : Submodule KZ.Qbar ℂ) (f : ℂ → ℂ) : Prop :=
  AnalyticAt ℂ f 0 ∧ ∀ m, opsT m f ∈ S

/-- `ℚ̄` as a `ℚ̄`-subspace of `ℂ`. -/
def opsQ : Submodule KZ.Qbar ℂ := 1

theorem mem_opsQ {c : ℂ} : c ∈ opsQ ↔ c ∈ KZ.Qbar := by
  rw [opsQ, Submodule.mem_one]
  constructor
  · rintro ⟨y, rfl⟩
    exact y.2
  · intro h
    exact ⟨⟨c, h⟩, rfl⟩

theorem opsQ_mul_mem {S : Submodule KZ.Qbar ℂ} {c s : ℂ} (hc : c ∈ opsQ) (hs : s ∈ S) :
    c * s ∈ S :=
  S.smul_mem (⟨c, mem_opsQ.1 hc⟩ : KZ.Qbar) hs

theorem OpsGood.mono {S S' : Submodule KZ.Qbar ℂ} (h : S ≤ S') {f : ℂ → ℂ} (hf : OpsGood S f) :
    OpsGood S' f := ⟨hf.1, fun m => h (hf.2 m)⟩

theorem OpsGood.congr {S : Submodule KZ.Qbar ℂ} {f g : ℂ → ℂ} (hf : OpsGood S f)
    (h : g =ᶠ[𝓝 0] f) : OpsGood S g :=
  ⟨hf.1.congr h.symm, fun m => by rw [opsT_congr h]; exact hf.2 m⟩

theorem OpsGood.add {S : Submodule KZ.Qbar ℂ} {f g : ℂ → ℂ} (hf : OpsGood S f)
    (hg : OpsGood S g) : OpsGood S (fun z => f z + g z) :=
  ⟨hf.1.add hg.1, fun m => by rw [opsT_add hf.1 hg.1]; exact S.add_mem (hf.2 m) (hg.2 m)⟩

theorem opsGood_const {S : Submodule KZ.Qbar ℂ} {c : ℂ} (hc : c ∈ S) :
    OpsGood S (fun _ => c) := by
  refine ⟨analyticAt_const, fun m => ?_⟩
  rw [opsT, iteratedDeriv_const]
  split_ifs with h
  · subst h; simpa using hc
  · simp

theorem opsGood_zero (S : Submodule KZ.Qbar ℂ) : OpsGood S (fun _ => 0) :=
  opsGood_const S.zero_mem

theorem OpsGood.sum {S : Submodule KZ.Qbar ℂ} {ι : Type*} (s : Finset ι) (f : ι → ℂ → ℂ)
    (hf : ∀ i ∈ s, OpsGood S (f i)) : OpsGood S (fun z => ∑ i ∈ s, f i z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using opsGood_zero S
  | insert a s ha ih =>
    have h1 := (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))
    refine h1.congr (Eventually.of_forall fun z => ?_)
    simp [Finset.sum_insert ha]

theorem opsGood_id : OpsGood opsQ (fun z => z) := by
  refine ⟨analyticAt_id, fun m => ?_⟩
  rw [opsT, iteratedDeriv_fun_id_zero, mem_opsQ]
  split_ifs <;> simp

theorem OpsGood.mul {S : Submodule KZ.Qbar ℂ} {φ g : ℂ → ℂ} (hφ : OpsGood opsQ φ)
    (hg : OpsGood S g) : OpsGood S (fun z => φ z * g z) :=
  ⟨hφ.1.mul hg.1, fun m => by
    rw [opsT_mul hφ.1 hg.1]
    exact S.sum_mem fun p _ => opsQ_mul_mem (hφ.2 _) (hg.2 _)⟩

theorem opsGood_pow (p : ℕ) : OpsGood opsQ (fun z => z ^ p) := by
  induction p with
  | zero => simpa using opsGood_const (S := opsQ) (mem_opsQ.2 (one_mem _))
  | succ p ih =>
    refine (opsGood_id.mul ih).congr (Eventually.of_forall fun z => ?_)
    simp [pow_succ']

theorem OpsGood.deriv {S : Submodule KZ.Qbar ℂ} {g : ℂ → ℂ} (hg : OpsGood S g) :
    OpsGood S (deriv g) :=
  ⟨hg.1.deriv, fun m => by
    rw [opsT_deriv]
    have := S.nsmul_mem (hg.2 (m + 1)) (m + 1)
    rwa [nsmul_eq_mul, Nat.cast_add, Nat.cast_one] at this⟩

theorem OpsGood.comp_pow {S : Submodule KZ.Qbar ℂ} {g : ℂ → ℂ} (hg : OpsGood S g) {d : ℕ}
    (hd : 0 < d) : OpsGood S (fun z => g (z ^ d)) := by
  have hc : Tendsto (fun z : ℂ => z ^ d) (𝓝 0) (𝓝 0) := by
    have : ContinuousAt (fun z : ℂ => z ^ d) 0 := (continuous_pow d).continuousAt
    simpa [ContinuousAt, hd.ne'] using this
  have h1 := hc.eventually (opsT_hasSum hg.1)
  obtain ⟨han, hT⟩ := opsT_of_hasSum (f := fun z => g (z ^ d))
    (b := fun m => if d ∣ m then opsT (m / d) g else 0) (by
      filter_upwards [h1] with z hz
      have hinj : Function.Injective (fun n : ℕ => n * d) :=
        fun a b h => Nat.eq_of_mul_eq_mul_right hd h
      rw [← hinj.hasSum_iff]
      · convert hz using 2
        simp [Function.comp, hd.ne', pow_mul']
      · intro x hx
        have : ¬ d ∣ x := fun ⟨c, hc⟩ => hx ⟨c, by simp [hc, mul_comm]⟩
        simp [this])
  refine ⟨han, fun m => ?_⟩
  rw [hT]
  split_ifs
  · exact hg.2 _
  · exact S.zero_mem

theorem opsQ_ratCast (q : ℚ) : (q : ℂ) ∈ opsQ := mem_opsQ.2 (by simp)

theorem OpsGood.inv {φ : ℂ → ℂ} (hφ : OpsGood opsQ φ) (h0 : φ 0 ≠ 0) :
    OpsGood opsQ (fun z => (φ z)⁻¹) := by
  have han : AnalyticAt ℂ (fun z => (φ z)⁻¹) 0 := hφ.1.inv h0
  refine ⟨han, fun m => ?_⟩
  have hT0 : opsT 0 φ = φ 0 := by simp [opsT]
  have hprod : ∀ m, ∑ p ∈ Finset.HasAntidiagonal.antidiagonal m,
      opsT p.1 φ * opsT p.2 (fun z => (φ z)⁻¹) = if m = 0 then 1 else 0 := by
    intro m
    rw [← opsT_mul hφ.1 han]
    have : (fun z => φ z * (φ z)⁻¹) =ᶠ[𝓝 0] fun _ => (1 : ℂ) := by
      filter_upwards [hφ.1.continuousAt.eventually_ne h0] with z hz
      exact mul_inv_cancel₀ hz
    rw [opsT_congr this, opsT, iteratedDeriv_const]
    split_ifs with h
    · subst h; simp
    · simp
  have hQ0 : φ 0 ∈ KZ.Qbar := by rw [← hT0]; exact mem_opsQ.1 (hφ.2 0)
  rw [mem_opsQ]
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    cases m with
    | zero =>
      have h1 := hprod 0
      simp only [Finset.Nat.antidiagonal_zero, Finset.sum_singleton, ite_true, hT0] at h1
      have : opsT 0 (fun z => (φ z)⁻¹) = (φ 0)⁻¹ := eq_inv_of_mul_eq_one_right h1
      rw [this]
      exact inv_mem hQ0
    | succ n =>
      have h1 := hprod (n + 1)
      rw [Finset.Nat.sum_antidiagonal_succ] at h1
      simp only [hT0, Nat.succ_ne_zero, ite_false] at h1
      have : opsT (n + 1) (fun z => (φ z)⁻¹) = -(∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
          opsT (p.1 + 1) φ * opsT p.2 (fun z => (φ z)⁻¹)) * (φ 0)⁻¹ := by
        rw [eq_mul_inv_iff_mul_eq₀ h0]
        linear_combination h1
      rw [this]
      refine mul_mem (neg_mem (sum_mem fun p hp => mul_mem (mem_opsQ.1 (hφ.2 _)) (ih _ ?_)))
        (inv_mem hQ0)
      have h2 := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
      omega

theorem opsGood_poly (p : Polynomial ℂ) (hp : ∀ i, p.coeff i ∈ KZ.Qbar) :
    OpsGood opsQ (fun z => p.eval z) := by
  have h1 := OpsGood.sum (S := opsQ) (Finset.range (p.natDegree + 1))
    (fun i z => p.coeff i * z ^ i)
    (fun i _ => (opsGood_const (mem_opsQ.2 (hp i))).mul (opsGood_pow i))
  refine h1.congr (Eventually.of_forall fun z => ?_)
  simp [Polynomial.eval_eq_sum_range]

/-! ## The spaces `π 𝒮_{n-1-j}` -/

/-- `π 𝒮_{n-1-j}` as a `ℚ̄`-subspace of `ℂ` (zero for `j ≥ n`). -/
def piSub (n j : ℕ) : Submodule KZ.Qbar ℂ :=
  if j < n then (saSpan (n - 1 - j)).map (LinearMap.mulLeft KZ.Qbar (Real.pi : ℂ)) else ⊥

theorem mem_piSub_iff {n j : ℕ} {c : ℂ} : c ∈ piSub n j ↔ FiltVar.piSA n j c := by
  unfold piSub FiltVar.piSA
  split_ifs with h
  · rw [Submodule.mem_map]
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact Or.inr ⟨h, a, ha, rfl⟩
    · rintro (rfl | ⟨_, a, ha, rfl⟩)
      · exact ⟨0, Submodule.zero_mem _, by simp⟩
      · exact ⟨a, ha, rfl⟩
  · rw [Submodule.mem_bot]
    constructor
    · intro h0; exact Or.inl h0
    · rintro (h0 | ⟨h1, _⟩)
      · exact h0
      · exact absurd h1 h

theorem piSub_antitone (n j : ℕ) : piSub n (j + 1) ≤ piSub n j := by
  unfold piSub
  split_ifs with h1 h2 h2
  · exact Submodule.map_mono (saSpan_mono (by omega))
  · omega
  · exact bot_le
  · exact bot_le

/-! ## Expansions with coefficients in a filtration -/

/-- `Δ` has a convergent expansion (eqB) whose coefficients of `(log t)^j` lie in `W j`. -/
def CoeffIn (W : ℕ → Submodule Problem26.KZ.Qbar ℂ) (Δ : ℝ → ℂ) : Prop :=
  ∃ (e : ℕ) (k₀ : ℤ) (J : ℕ) (g : ℕ → ℂ → ℂ), ConvExp Δ e k₀ J g ∧
    ∀ (k : ℤ) (j : ℕ), j ≤ J → convCoeff g k₀ k j ∈ W j

variable {W : ℕ → Submodule Problem26.KZ.Qbar ℂ} {Δ Δ' Δ₁ Δ₂ : ℝ → ℂ}

/-- Expansion data with given denominator, lowest exponent and log degree. -/
def OpsData (W : ℕ → Submodule Problem26.KZ.Qbar ℂ) (Δ : ℝ → ℂ) (e : ℕ) (k₀ : ℤ) (J : ℕ) : Prop :=
  ∃ g : ℕ → ℂ → ℂ, ConvExp Δ e k₀ J g ∧ ∀ j, j ≤ J → OpsGood (W j) (g j)

theorem coeffIn_iff : CoeffIn W Δ ↔ ∃ (e : ℕ) (k₀ : ℤ) (J : ℕ), OpsData W Δ e k₀ J := by
  constructor
  · rintro ⟨e, k₀, J, g, hg, hc⟩
    refine ⟨e, k₀, J, g, hg, fun j hj => ⟨hg.an j, fun m => ?_⟩⟩
    have := hc (k₀ + m) j hj
    simpa [convCoeff, opsT] using this
  · rintro ⟨e, k₀, J, g, hg, hc⟩
    refine ⟨e, k₀, J, g, hg, fun k j hj => ?_⟩
    unfold convCoeff
    split_ifs
    · exact (hc j hj).2 _
    · exact Submodule.zero_mem _

theorem OpsData.coeffIn {e : ℕ} {k₀ : ℤ} {J : ℕ} (h : OpsData W Δ e k₀ J) : CoeffIn W Δ :=
  coeffIn_iff.2 ⟨e, k₀, J, h⟩

theorem CoeffIn.congr (h : CoeffIn W Δ) (he : ∀ᶠ r in 𝓝[>] (0 : ℝ), Δ' r = Δ r) :
    CoeffIn W Δ' := by
  obtain ⟨e, k₀, J, g, hg, hc⟩ := h
  refine ⟨e, k₀, J, g, ⟨hg.pos, hg.an, ?_⟩, hc⟩
  filter_upwards [he, hg.eq] with r h1 h2
  rw [h1, h2]

theorem coeffIn_zero (W : ℕ → Submodule Problem26.KZ.Qbar ℂ) : CoeffIn W (fun _ => 0) :=
  OpsData.coeffIn (e := 1) (k₀ := 0) (J := 0)
    ⟨fun _ _ => 0, ⟨one_pos, fun _ => analyticAt_const, by simp⟩, fun j _ => opsGood_zero _⟩

/-- Change of denominator, lowest exponent and log degree. -/
theorem OpsData.norm {e : ℕ} {k₀ : ℤ} {J : ℕ} (h : OpsData W Δ e k₀ J) {d : ℕ} (hd : 0 < d)
    {K : ℤ} (hK : K ≤ k₀ * d) {J' : ℕ} (hJ : J ≤ J') : OpsData W Δ (e * d) K J' := by
  obtain ⟨g, hg, hc⟩ := h
  have he := hg.pos
  obtain ⟨p, hp⟩ : ∃ p : ℕ, (p : ℤ) = k₀ * d - K := ⟨(k₀ * d - K).toNat, Int.toNat_of_nonneg (by omega)⟩
  refine ⟨fun j z => if j ≤ J then z ^ p * g j (z ^ d) else 0, ⟨Nat.mul_pos he hd, fun j => ?_, ?_⟩,
    fun j hj => ?_⟩
  · by_cases hj : j ≤ J
    · simp only [hj, ite_true]
      exact ((opsGood_pow p).mul ((hc j hj).comp_pow hd)).1
    · simp only [hj, ite_false]
      exact analyticAt_const
  · filter_upwards [hg.eq, self_mem_nhdsWithin] with r hr hr0
    have hr0 : 0 < r := hr0
    have heR : (e : ℝ) ≠ 0 := by exact_mod_cast he.ne'
    have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
    have hpR : (p : ℝ) = k₀ * d - K := by exact_mod_cast hp
    have hA : (r ^ ((1 : ℝ) / ((e * d : ℕ) : ℝ))) ^ d = r ^ ((1 : ℝ) / (e : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hr0.le]
      congr 1
      push_cast
      field_simp
    have hB : r ^ ((K : ℝ) / ((e * d : ℕ) : ℝ)) * (r ^ ((1 : ℝ) / ((e * d : ℕ) : ℝ))) ^ p =
        r ^ ((k₀ : ℝ) / (e : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hr0.le, ← Real.rpow_add hr0]
      congr 1
      rw [hpR]
      push_cast
      field_simp
      ring
    rw [hr]
    symm
    rw [← Finset.sum_subset (Finset.range_subset_range.2 (Nat.succ_le_succ hJ))]
    · refine Finset.sum_congr rfl fun j hj => ?_
      have hj' : j ≤ J := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
      simp only [hj', ite_true]
      rw [← hB, ← hA]
      push_cast
      ring
    · intro j _ hj
      have hj' : ¬ j ≤ J := fun h => hj (Finset.mem_range.2 (Nat.lt_succ_of_le h))
      simp [hj']
  · by_cases hj' : j ≤ J
    · simp only [hj', ite_true]
      exact (opsGood_pow p).mul ((hc j hj').comp_pow hd)
    · simp only [hj', ite_false]
      exact opsGood_zero _

theorem CoeffIn.add (h₁ : CoeffIn W Δ₁) (h₂ : CoeffIn W Δ₂) :
    CoeffIn W (fun t => Δ₁ t + Δ₂ t) := by
  obtain ⟨e₁, k₁, J₁, d₁⟩ := coeffIn_iff.1 h₁
  obtain ⟨e₂, k₂, J₂, d₂⟩ := coeffIn_iff.1 h₂
  have he₁ : 0 < e₁ := by obtain ⟨g, hg, -⟩ := d₁; exact hg.pos
  have he₂ : 0 < e₂ := by obtain ⟨g, hg, -⟩ := d₂; exact hg.pos
  obtain ⟨g₁, hg₁, hc₁⟩ := d₁.norm he₂ (K := min (k₁ * e₂) (k₂ * e₁)) (min_le_left _ _)
    (le_max_left J₁ J₂)
  have d₂' := d₂.norm he₁ (K := min (k₁ * e₂) (k₂ * e₁)) (min_le_right _ _) (le_max_right J₁ J₂)
  rw [Nat.mul_comm e₂ e₁] at d₂'
  obtain ⟨g₂, hg₂, hc₂⟩ := d₂'
  refine OpsData.coeffIn (e := e₁ * e₂) (k₀ := min (k₁ * e₂) (k₂ * e₁)) (J := max J₁ J₂)
    ⟨fun j z => g₁ j z + g₂ j z, ⟨hg₁.pos, fun j => (hg₁.an j).add (hg₂.an j), ?_⟩,
    fun j hj => (hc₁ j hj).add (hc₂ j hj)⟩
  filter_upwards [hg₁.eq, hg₂.eq] with r hr₁ hr₂
  rw [hr₁, hr₂, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem CoeffIn.sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ) (hf : ∀ i ∈ s, CoeffIn W (f i)) :
    CoeffIn W (fun t => ∑ i ∈ s, f i t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using coeffIn_zero W
  | insert a s ha ih =>
    have h1 := (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))
    refine h1.congr (Eventually.of_forall fun z => ?_)
    simp [Finset.sum_insert ha]

theorem CoeffIn.mul_zpow (h : CoeffIn W Δ) (m : ℤ) :
    CoeffIn W (fun t => ((t ^ m : ℝ) : ℂ) * Δ t) := by
  obtain ⟨e, k₀, J, g, hg, hc⟩ := coeffIn_iff.1 h
  refine OpsData.coeffIn (e := e) (k₀ := k₀ + e * m) (J := J) ⟨g, ⟨hg.pos, hg.an, ?_⟩, hc⟩
  filter_upwards [hg.eq, self_mem_nhdsWithin] with r hr hr0
  have hr0 : 0 < r := hr0
  have heR : (e : ℝ) ≠ 0 := by exact_mod_cast hg.pos.ne'
  have hA : r ^ (((k₀ + e * m : ℤ) : ℝ) / (e : ℝ)) = r ^ m * r ^ ((k₀ : ℝ) / (e : ℝ)) := by
    rw [← Real.rpow_intCast, ← Real.rpow_add hr0]
    congr 1
    push_cast
    field_simp
    ring
  rw [hr, hA, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  push_cast
  ring

/-- Multiplication by a germ `φ(t)`, `φ` analytic at `0` with Taylor coefficients in `ℚ̄`. -/
theorem CoeffIn.mul_good (h : CoeffIn W Δ) {φ : ℂ → ℂ} (hφ : OpsGood opsQ φ) :
    CoeffIn W (fun t => φ (t : ℂ) * Δ t) := by
  obtain ⟨e, k₀, J, g, hg, hc⟩ := coeffIn_iff.1 h
  have hφe := hφ.comp_pow hg.pos
  refine OpsData.coeffIn (e := e) (k₀ := k₀) (J := J) ⟨fun j z => φ (z ^ e) * g j z,
    ⟨hg.pos, fun j => hφe.1.mul (hg.an j), ?_⟩, fun j hj => hφe.mul (hc j hj)⟩
  filter_upwards [hg.eq, self_mem_nhdsWithin] with r hr hr0
  have hr0 : 0 < r := hr0
  have heR : (e : ℝ) ≠ 0 := by exact_mod_cast hg.pos.ne'
  have hA : (r ^ ((1 : ℝ) / (e : ℝ))) ^ e = r := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hr0.le, one_div, inv_mul_cancel₀ heR, Real.rpow_one]
  have hA' : (((r ^ ((1 : ℝ) / (e : ℝ)) : ℝ) : ℂ)) ^ e = (r : ℂ) := by
    rw [← Complex.ofReal_pow, hA]
  rw [hr, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [hA']
  ring

theorem CoeffIn.mul_analytic (h : CoeffIn W Δ) {φ : ℂ → ℂ} (hφ : AnalyticAt ℂ φ 0)
    (hφc : ∀ m : ℕ, iteratedDeriv m φ 0 / (m.factorial : ℂ) ∈ Problem26.KZ.Qbar) :
    CoeffIn W (fun t => φ (t : ℂ) * Δ t) :=
  h.mul_good ⟨hφ, fun m => mem_opsQ.2 (hφc m)⟩

theorem CoeffIn.mul_ratfunc (h : CoeffIn W Δ) (p q : Polynomial ℂ)
    (hp : ∀ i, p.coeff i ∈ Problem26.KZ.Qbar) (hq : ∀ i, q.coeff i ∈ Problem26.KZ.Qbar)
    (hq0 : q ≠ 0) :
    CoeffIn W (fun t => p.eval (t : ℂ) / q.eval (t : ℂ) * Δ t) := by
  obtain ⟨q₁, hq₁, hnd⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd q hq0 0
  set v := q.rootMultiplicity 0
  simp only [Polynomial.C_0, sub_zero] at hq₁ hnd
  have h0 : q₁.eval 0 ≠ 0 := by
    intro h0
    apply hnd
    have := (Polynomial.dvd_iff_isRoot (p := q₁) (a := 0)).2 h0
    simpa using this
  have hq₁c : ∀ i, q₁.coeff i ∈ KZ.Qbar := fun i => by
    have := hq (i + v)
    rwa [hq₁, Polynomial.coeff_X_pow_mul] at this
  have hφ : OpsGood opsQ (fun z => p.eval z * (q₁.eval z)⁻¹) :=
    (opsGood_poly p hp).mul ((opsGood_poly q₁ hq₁c).inv h0)
  refine ((h.mul_good hφ).mul_zpow (-(v : ℤ))).congr ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht : 0 < t := ht
  have hqt : q.eval (t : ℂ) = (t : ℂ) ^ v * q₁.eval (t : ℂ) := by
    conv_lhs => rw [hq₁]
    simp
  rw [hqt, zpow_neg, zpow_natCast]
  push_cast
  rw [div_eq_mul_inv, mul_inv]
  ring

theorem ops_alg (L A A1 Z Ri Da Db a b gz g'z : ℂ) (j : ℕ) (f1 : Ri * A = A1)
    (f2 : Da = a * A1) (f3 : A * Db = b * A1 * Z) :
    (↑j * L ^ (j - 1) * Ri * A + L ^ j * Da) * gz + L ^ j * A * (Db * g'z) =
      ↑j * L ^ (j - 1) * A1 * gz + L ^ j * A1 * (a * gz + b * (Z * g'z)) := by
  subst f2
  linear_combination (↑j * L ^ (j - 1) * gz) * f1 + (L ^ j * g'z) * f3

theorem CoeffIn.deriv (hW : ∀ j, W (j + 1) ≤ W j) (h : CoeffIn W Δ) : CoeffIn W (deriv Δ) := by
  obtain ⟨e, k₀, J, g, hg, hc⟩ := coeffIn_iff.1 h
  have he := hg.pos
  have heR : (e : ℝ) ≠ 0 := by exact_mod_cast he.ne'
  have heR' : (0 : ℝ) < e := by exact_mod_cast he
  obtain ⟨a, ha⟩ : ∃ a : ℂ, a = (((k₀ : ℝ) / (e : ℝ) : ℝ) : ℂ) := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : ℂ, b = (((1 : ℝ) / (e : ℝ) : ℝ) : ℂ) := ⟨_, rfl⟩
  have haQ : a ∈ opsQ := by
    have := opsQ_ratCast ((k₀ : ℚ) / e)
    rw [ha]; push_cast at this ⊢; exact this
  have hbQ : b ∈ opsQ := by
    have := opsQ_ratCast ((1 : ℚ) / e)
    rw [hb]; push_cast at this ⊢; exact this
  refine OpsData.coeffIn (e := e) (k₀ := k₀ - e) (J := J)
    ⟨fun j z => a * g j z + b * (z * _root_.deriv (g j) z) +
      if j < J then ((j : ℂ) + 1) * g (j + 1) z else 0, ⟨he, fun j => ?_, ?_⟩, fun j hj => ?_⟩
  · refine ((analyticAt_const.mul (hg.an j)).add
      (analyticAt_const.mul (analyticAt_id.mul (hg.an j).deriv))).add ?_
    by_cases hj' : j < J
    · simp only [hj', ite_true]
      exact analyticAt_const.mul (hg.an (j + 1))
    · simp only [hj', ite_false]
      exact analyticAt_const
  · have htend : Tendsto (fun r : ℝ => ((r ^ ((1 : ℝ) / (e : ℝ)) : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 0) := by
      have h1 : ContinuousAt (fun r : ℝ => ((r ^ ((1 : ℝ) / (e : ℝ)) : ℝ) : ℂ)) 0 :=
        (Complex.continuous_ofReal.comp
          (Real.continuous_rpow_const (by positivity))).continuousAt
      have h2 : ((((0 : ℝ) ^ ((1 : ℝ) / (e : ℝ)) : ℝ)) : ℂ) = 0 := by
        rw [Real.zero_rpow (by positivity)]; simp
      have h3 : Tendsto (fun r : ℝ => ((r ^ ((1 : ℝ) / (e : ℝ)) : ℝ) : ℂ)) (𝓝 0) (𝓝 0) := by
        have := h1.tendsto
        rwa [h2] at this
      exact h3.mono_left nhdsWithin_le_nhds
    have han : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ j ∈ Finset.range (J + 1),
        AnalyticAt ℂ (g j) ((r ^ ((1 : ℝ) / (e : ℝ)) : ℝ) : ℂ) :=
      htend.eventually ((Finset.eventually_all (Finset.range (J + 1))).2
        fun j _ => (hg.an j).eventually_analyticAt)
    obtain ⟨δ, hδ, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (hg.eq.and han)
    have hδ : 0 < δ := hδ
    filter_upwards [Ioo_mem_nhdsGT hδ] with r hr
    have hr0 : 0 < r := hr.1
    have hev : Δ =ᶠ[𝓝 r] fun s => ∑ j ∈ Finset.range (J + 1),
        ((Real.log s : ℝ) : ℂ) ^ j * ((s ^ ((k₀ : ℝ) / (e : ℝ)) : ℝ) : ℂ) *
          g j ((s ^ ((1 : ℝ) / (e : ℝ)) : ℝ) : ℂ) := by
      filter_upwards [isOpen_Ioo.mem_nhds hr] with s hs
      exact (hsub hs).1
    have hanr := (hsub hr).2
    rw [hev.deriv_eq]
    have R1 : r⁻¹ * r ^ ((k₀ : ℝ) / (e : ℝ)) = r ^ (((k₀ - e : ℤ) : ℝ) / (e : ℝ)) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hr0]
      congr 1
      push_cast
      field_simp
      ring
    have R2 : r ^ ((k₀ : ℝ) / (e : ℝ) - 1) = r ^ (((k₀ - e : ℤ) : ℝ) / (e : ℝ)) := by
      congr 1
      push_cast
      field_simp
    have R3 : r ^ ((k₀ : ℝ) / (e : ℝ)) * ((1 : ℝ) / (e : ℝ) * r ^ ((1 : ℝ) / (e : ℝ) - 1)) =
        (1 : ℝ) / (e : ℝ) * r ^ (((k₀ - e : ℤ) : ℝ) / (e : ℝ)) * r ^ ((1 : ℝ) / (e : ℝ)) := by
      have : r ^ ((k₀ : ℝ) / (e : ℝ)) * r ^ ((1 : ℝ) / (e : ℝ) - 1) =
          r ^ (((k₀ - e : ℤ) : ℝ) / (e : ℝ)) * r ^ ((1 : ℝ) / (e : ℝ)) := by
        rw [← Real.rpow_add hr0, ← Real.rpow_add hr0]
        congr 1
        push_cast
        field_simp
        ring
      linear_combination ((1 : ℝ) / (e : ℝ)) * this
    have key : ∀ j ∈ Finset.range (J + 1), HasDerivAt
        (fun s : ℝ => ((Real.log s : ℝ) : ℂ) ^ j * ((s ^ ((k₀ : ℝ) / (e : ℝ)) : ℝ) : ℂ) *
          g j ((s ^ ((1 : ℝ) / (e : ℝ)) : ℝ) : ℂ))
        (↑j * ((Real.log r : ℝ) : ℂ) ^ (j - 1) * ((r ^ (((k₀ - e : ℤ) : ℝ) / (e : ℝ)) : ℝ) : ℂ) *
            g j ((r ^ ((1 : ℝ) / (e : ℝ)) : ℝ) : ℂ) +
          ((Real.log r : ℝ) : ℂ) ^ j * ((r ^ (((k₀ - e : ℤ) : ℝ) / (e : ℝ)) : ℝ) : ℂ) *
            (a * g j ((r ^ ((1 : ℝ) / (e : ℝ)) : ℝ) : ℂ) +
              b * (((r ^ ((1 : ℝ) / (e : ℝ)) : ℝ) : ℂ) *
                _root_.deriv (g j) ((r ^ ((1 : ℝ) / (e : ℝ)) : ℝ) : ℂ)))) r := by
      intro j hj
      have h1 := (Real.hasDerivAt_log hr0.ne').ofReal_comp
      have h2 := (Real.hasDerivAt_rpow_const (p := (k₀ : ℝ) / (e : ℝ)) (Or.inl hr0.ne')).ofReal_comp
      have h3 := (Real.hasDerivAt_rpow_const (p := (1 : ℝ) / (e : ℝ)) (Or.inl hr0.ne')).ofReal_comp
      have h4 := ((hanr j hj).differentiableAt.hasDerivAt).scomp r h3
      have h5 := ((h1.pow j).mul h2).mul h4
      rw [← ops_alg _ _ _ _ ((r⁻¹ : ℝ) : ℂ)
        (((k₀ : ℝ) / (e : ℝ) * r ^ ((k₀ : ℝ) / (e : ℝ) - 1) : ℝ) : ℂ)
        (((1 : ℝ) / (e : ℝ) * r ^ ((1 : ℝ) / (e : ℝ) - 1) : ℝ) : ℂ) a b _ _ j
        (by rw [← Complex.ofReal_mul, R1])
        (by rw [R2, Complex.ofReal_mul, ha])
        (by rw [← Complex.ofReal_mul, R3, Complex.ofReal_mul, Complex.ofReal_mul, hb])]
      exact h5
    rw [(HasDerivAt.fun_sum key).deriv, Finset.sum_add_distrib]
    simp only [mul_add, Finset.sum_add_distrib]
    rw [add_comm]
    congr 1
    rw [Finset.sum_range_succ', Finset.sum_range_succ]
    simp only [lt_irrefl, ite_false, mul_zero, add_zero, Nat.cast_zero, zero_mul]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' : j < J := Finset.mem_range.1 hj
    simp only [hj', ite_true, Nat.add_sub_cancel]
    push_cast
    ring
  · refine (((opsGood_const haQ).mul (hc j hj)).add
      ((opsGood_const hbQ).mul (opsGood_id.mul (hc j hj).deriv))).add ?_
    by_cases hj' : j < J
    · simp only [hj', ite_true]
      have hq : ((j : ℂ) + 1) ∈ opsQ := by
        have := opsQ_ratCast ((j : ℚ) + 1)
        push_cast at this; exact this
      exact (opsGood_const hq).mul ((hc (j + 1) hj').mono (hW j))
    · simp only [hj', ite_false]
      exact opsGood_zero _

theorem CoeffIn.iterDeriv (hW : ∀ j, W (j + 1) ≤ W j) (h : CoeffIn W Δ) (i : ℕ) :
    CoeffIn W (iteratedDeriv i Δ) := by
  induction i with
  | zero => simpa using h
  | succ i ih => rw [iteratedDeriv_succ]; exact ih.deriv hW

/-- **Stability under `ℚ̄(t)[∂_t]`** (last step of Theorem B). -/
theorem CoeffIn.diffOp (hW : ∀ j, W (j + 1) ≤ W j) {Δ : ℝ → ℂ} (h : CoeffIn W Δ) (m : ℕ)
    (p q : Fin (m + 1) → Polynomial ℂ) (hp : ∀ i k, (p i).coeff k ∈ Problem26.KZ.Qbar)
    (hq : ∀ i k, (q i).coeff k ∈ Problem26.KZ.Qbar) (hq0 : ∀ i, q i ≠ 0) :
    CoeffIn W (fun t => ∑ i : Fin (m + 1),
      (p i).eval (t : ℂ) / (q i).eval (t : ℂ) * iteratedDeriv i Δ t) :=
  CoeffIn.sum Finset.univ _ fun i _ =>
    (h.iterDeriv hW i).mul_ratfunc (p i) (q i) (hp i) (hq i) (hq0 i)

end SemialgMoments.ArithVar
