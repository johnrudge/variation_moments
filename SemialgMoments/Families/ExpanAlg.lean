module

public import SemialgMoments.Families.Expan

/-!
# The algebra of expansions

* `ConvExp.add`, `ConvExp.mul`: sums and products of expansions (with a common `e`).
* `hahnOf_add`, `hahnOf_mul`: the Hahn series of sums and products.
* `hahnG P`: the Hahn series of a germ with an expansion; `hahnG_add`, `hahnG_mul`.
-/

@[expose] public section
noncomputable section

namespace SemialgMoments.ArithVar

open Complex Filter Topology Set Finset Polynomial Problem26

/-! ### Taylor series -/

theorem taylor_add {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    taylor (fun z => f z + g z) = taylor f + taylor g := by
  ext n; simp [taylor, opsT_add hf hg]

theorem taylor_mul {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    taylor (fun z => f z * g z) = taylor f * taylor g := by
  ext n; simp [taylor, opsT_mul hf hg, PowerSeries.coeff_mul]

theorem taylor_zero : taylor (fun _ => (0 : ℂ)) = 0 := by
  ext n; simp [taylor, opsT]

theorem analyticAt_fsum' {ι : Type*} (s : Finset ι) {f : ι → ℂ → ℂ} {w : ℂ}
    (h : ∀ i ∈ s, AnalyticAt ℂ (f i) w) : AnalyticAt ℂ (fun z => ∑ i ∈ s, f i z) w := by
  have := Finset.analyticAt_sum s h
  convert this using 1
  funext z; simp [Finset.sum_apply]

theorem taylor_sum {ι : Type*} (s : Finset ι) {f : ι → ℂ → ℂ} (hf : ∀ i, AnalyticAt ℂ (f i) 0) :
    taylor (fun z => ∑ i ∈ s, f i z) = ∑ i ∈ s, taylor (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using taylor_zero
  | insert a s ha ih =>
    have hs : AnalyticAt ℂ (fun z => ∑ i ∈ s, f i z) 0 := analyticAt_fsum' s fun i _ => hf i
    rw [show (fun z => ∑ i ∈ insert a s, f i z) = fun z => f a z + ∑ i ∈ s, f i z by
      funext z; rw [Finset.sum_insert ha]]
    rw [taylor_add (hf a) hs, ih, Finset.sum_insert ha]

theorem taylor_padG {J : ℕ} (g : ℕ → ℂ → ℂ) (j : ℕ) :
    taylor (padG J g j) = if j ≤ J then taylor (g j) else 0 := by
  by_cases hj : j ≤ J
  · rw [ite_eq_left hj]; congr 1; funext w; simp [padG, hj]
  · rw [ite_eq_right hj, ← taylor_zero]; congr 1; funext w; simp [padG, hj]

/-! ### Log polynomials -/

/-- `∑_{j ≤ J} c_j X^j`. -/
def logPoly {R : Type*} [CommRing R] (J : ℕ) (c : ℕ → R) : R[X] :=
  ∑ j ∈ range (J + 1), Polynomial.monomial j (c j)

theorem logPoly_coeff {R : Type*} [CommRing R] (J : ℕ) (c : ℕ → R) (j : ℕ) :
    (logPoly J c).coeff j = if j ≤ J then c j else 0 := by
  rw [logPoly, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_monomial]
  by_cases hj : j ≤ J
  · rw [ite_eq_left hj, Finset.sum_eq_single j (fun b _ hb => ite_eq_right hb)
      (fun h => absurd (Finset.mem_range.2 (by omega)) h), ite_eq_left rfl]
  · rw [ite_eq_right hj]
    exact Finset.sum_eq_zero fun b hb => ite_eq_right (by rw [Finset.mem_range] at hb; omega)

theorem logPoly_eval {R : Type*} [CommRing R] (J : ℕ) (c : ℕ → R) (x : R) :
    (logPoly J c).eval x = ∑ j ∈ range (J + 1), c j * x ^ j := by
  simp [logPoly, Polynomial.eval_finsetSum]

theorem logPoly_mul {R : Type*} [CommRing R] (J J' : ℕ) (c c' : ℕ → R) :
    logPoly J c * logPoly J' c' = logPoly (J + J') (fun j => ∑ p ∈ antidiagonal j,
      (if p.1 ≤ J then c p.1 else 0) * (if p.2 ≤ J' then c' p.2 else 0)) := by
  ext j
  rw [Polynomial.coeff_mul, logPoly_coeff]
  simp only [logPoly_coeff]
  split_ifs with hj
  · rfl
  · refine Finset.sum_eq_zero fun p hp => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    by_cases h1 : p.1 ≤ J
    · rw [ite_eq_right (show ¬ p.2 ≤ J' by omega), mul_zero]
    · rw [ite_eq_right h1, zero_mul]

/-! ### Sums and products of expansions -/

/-- The coefficient functions of a product. -/
def mulG (J J' : ℕ) (g g' : ℕ → ℂ → ℂ) : ℕ → ℂ → ℂ :=
  fun j w => ∑ p ∈ antidiagonal j, padG J g p.1 w * padG J' g' p.2 w

theorem convExp_eval {P : ℝ → ℂ} {e : ℕ} {k₀ : ℤ} {J : ℕ} {g : ℕ → ℂ → ℂ}
    (h : ConvExp P e k₀ J g) : ∀ᶠ r in 𝓝[>] (0 : ℝ), P r =
      ((r ^ ((k₀ : ℝ) / (e : ℝ)) : ℝ) : ℂ) * (logPoly J fun j =>
        g j ((r ^ ((1 : ℝ) / (e : ℝ)) : ℝ) : ℂ)).eval ((Real.log r : ℝ) : ℂ) := by
  filter_upwards [h.eq] with r hr
  rw [hr, logPoly_eval, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

theorem ConvExp.of_eval {P : ℝ → ℂ} {e : ℕ} (he : 0 < e) {k₀ : ℤ} {J : ℕ} {g : ℕ → ℂ → ℂ}
    (han : ∀ j, AnalyticAt ℂ (g j) 0) (hP : ∀ᶠ r in 𝓝[>] (0 : ℝ), P r =
      ((r ^ ((k₀ : ℝ) / (e : ℝ)) : ℝ) : ℂ) * (logPoly J fun j =>
        g j ((r ^ ((1 : ℝ) / (e : ℝ)) : ℝ) : ℂ)).eval ((Real.log r : ℝ) : ℂ)) :
    ConvExp P e k₀ J g := by
  refine ⟨he, han, ?_⟩
  filter_upwards [hP] with r hr
  rw [hr, logPoly_eval, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

theorem padG_eval_eq (J : ℕ) (g : ℕ → ℂ → ℂ) (w : ℂ) (j : ℕ) :
    padG J g j w = if j ≤ J then g j w else 0 := rfl

theorem mulG_an {J J' : ℕ} {g g' : ℕ → ℂ → ℂ} (han : ∀ j, AnalyticAt ℂ (g j) 0)
    (han' : ∀ j, AnalyticAt ℂ (g' j) 0) (j : ℕ) : AnalyticAt ℂ (mulG J J' g g' j) 0 :=
  analyticAt_fsum' (antidiagonal j) fun (p : ℕ × ℕ) _ =>
    (padG_an (J := J) han p.1).mul (padG_an (J := J') han' p.2)

/-- **Products of expansions.** -/
theorem ConvExp.mul {P Q : ℝ → ℂ} {e : ℕ} {k₀ k₀' : ℤ} {J J' : ℕ} {g g' : ℕ → ℂ → ℂ}
    (h1 : ConvExp P e k₀ J g) (h2 : ConvExp Q e k₀' J' g') :
    ConvExp (fun r => P r * Q r) e (k₀ + k₀') (J + J') (mulG J J' g g') := by
  refine ConvExp.of_eval h1.pos (fun j => mulG_an h1.an h2.an j) ?_
  · filter_upwards [convExp_eval h1, convExp_eval h2, self_mem_nhdsWithin] with r hr1 hr2
      (hr0 : 0 < r)
    rw [hr1, hr2]
    have hrp : ((r ^ (((k₀ + k₀' : ℤ) : ℝ) / (e : ℝ)) : ℝ) : ℂ) =
        ((r ^ ((k₀ : ℝ) / (e : ℝ)) : ℝ) : ℂ) * ((r ^ ((k₀' : ℝ) / (e : ℝ)) : ℝ) : ℂ) := by
      rw [← ofReal_mul, ← Real.rpow_add hr0]; push_cast; rw [add_div]
    rw [hrp]
    have hpoly := logPoly_mul J J' (fun j => g j ((r ^ ((1 : ℝ) / (e : ℝ)) : ℝ) : ℂ))
      (fun j => g' j ((r ^ ((1 : ℝ) / (e : ℝ)) : ℝ) : ℂ))
    have hc : (fun j => ∑ p ∈ antidiagonal j,
        (if p.1 ≤ J then g p.1 ((r ^ ((1 : ℝ) / (e : ℝ)) : ℝ) : ℂ) else 0) *
          (if p.2 ≤ J' then g' p.2 ((r ^ ((1 : ℝ) / (e : ℝ)) : ℝ) : ℂ) else 0)) =
        fun j => mulG J J' g g' j ((r ^ ((1 : ℝ) / (e : ℝ)) : ℝ) : ℂ) := by
      funext j; rfl
    rw [hc] at hpoly
    rw [← hpoly, Polynomial.eval_mul]
    ring

/-- **Sums of expansions** with the same `e` and `k₀`. -/
theorem ConvExp.add {P Q : ℝ → ℂ} {e : ℕ} {k₀ : ℤ} {J J' : ℕ} {g g' : ℕ → ℂ → ℂ}
    (h1 : ConvExp P e k₀ J g) (h2 : ConvExp Q e k₀ J' g') :
    ConvExp (fun r => P r + Q r) e k₀ (max J J')
      (fun j w => padG J g j w + padG J' g' j w) := by
  refine ⟨h1.pos, fun j => (padG_an h1.an j).add (padG_an h2.an j), ?_⟩
  filter_upwards [h1.eq, h2.eq] with r hr1 hr2
  rw [hr1, hr2, sum_padG (le_max_left J J'), sum_padG (le_max_right J J'),
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/-! ### The Hahn series of sums and products -/

/-- `hahnOf` through the log polynomial. -/
theorem hahnOf_eq_eval {e : ℕ} (he : 0 < e) (k₀ : ℤ) (J : ℕ) (g : ℕ → ℂ → ℂ) :
    hahnOf e he k₀ J g = HahnSeries.single (toLex ((k₀ : ℚ) / e, (0 : ℤ))) (1 : ℂ) *
      ((logPoly J fun j => taylor (g j)).map (puis he)).eval
        (HahnSeries.single (toLex ((0 : ℚ), (-1 : ℤ))) (1 : ℂ)) := by
  rw [hahnOf, logPoly, Polynomial.map_sum, Polynomial.eval_finsetSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Polynomial.map_monomial, Polynomial.eval_monomial, HahnSeries.single_pow, one_pow]
  have hx : toLex ((k₀ : ℚ) / e, -(j : ℤ)) = toLex ((k₀ : ℚ) / e, (0 : ℤ)) +
      j • toLex ((0 : ℚ), (-1 : ℤ)) := by
    show _ = toLex (((k₀ : ℚ) / e, (0 : ℤ)) + j • ((0 : ℚ), (-1 : ℤ)))
    congr 1
    ext <;> simp
  have h2 : HahnSeries.single (toLex ((k₀ : ℚ) / e, (0 : ℤ)) + j • toLex ((0 : ℚ), (-1 : ℤ)))
      (1 : ℂ) = HahnSeries.single (toLex ((k₀ : ℚ) / e, (0 : ℤ))) 1 *
        HahnSeries.single (j • toLex ((0 : ℚ), (-1 : ℤ))) 1 := by
    rw [HahnSeries.single_mul_single, one_mul]
  rw [hx, h2]
  ring

theorem hahnOf_mul {e : ℕ} (he : 0 < e) {k₀ k₀' : ℤ} {J J' : ℕ} {g g' : ℕ → ℂ → ℂ}
    (han : ∀ j, AnalyticAt ℂ (g j) 0) (han' : ∀ j, AnalyticAt ℂ (g' j) 0) :
    hahnOf e he (k₀ + k₀') (J + J') (mulG J J' g g') =
      hahnOf e he k₀ J g * hahnOf e he k₀' J' g' := by
  rw [hahnOf_eq_eval, hahnOf_eq_eval, hahnOf_eq_eval]
  have hlp : (logPoly (J + J') fun j => taylor (mulG J J' g g' j)) =
      (logPoly J fun j => taylor (g j)) * (logPoly J' fun j => taylor (g' j)) := by
    rw [logPoly_mul]
    congr 1
    funext j
    show taylor (fun w => ∑ p ∈ antidiagonal j, padG J g p.1 w * padG J' g' p.2 w) = _
    have := taylor_sum (antidiagonal j) (f := fun p : ℕ × ℕ => fun w =>
      padG J g p.1 w * padG J' g' p.2 w)
      (fun p => (padG_an han p.1).mul (padG_an han' p.2))
    rw [this]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [taylor_mul (padG_an han p.1) (padG_an han' p.2)]
    have e1 := taylor_padG (J := J) g p.1
    have e2 := taylor_padG (J := J') g' p.2
    exact (congrArg₂ (· * ·) e1 e2)
  rw [hlp, Polynomial.map_mul, Polynomial.eval_mul]
  have hs : HahnSeries.single (toLex (((k₀ + k₀' : ℤ) : ℚ) / e, (0 : ℤ))) (1 : ℂ) =
      HahnSeries.single (toLex ((k₀ : ℚ) / e, (0 : ℤ))) 1 *
        HahnSeries.single (toLex ((k₀' : ℚ) / e, (0 : ℤ))) 1 := by
    have hx : toLex (((k₀ + k₀' : ℤ) : ℚ) / e, (0 : ℤ)) =
        toLex ((k₀ : ℚ) / e, (0 : ℤ)) + toLex ((k₀' : ℚ) / e, (0 : ℤ)) := by
      show _ = toLex (((k₀ : ℚ) / e, (0 : ℤ)) + ((k₀' : ℚ) / e, (0 : ℤ)))
      congr 1
      ext <;> simp [add_div]
    rw [HahnSeries.single_mul_single, one_mul, hx]
  rw [hs]
  ring

theorem hahnOf_add {e : ℕ} (he : 0 < e) {k₀ : ℤ} {J J' : ℕ} {g g' : ℕ → ℂ → ℂ}
    (han : ∀ j, AnalyticAt ℂ (g j) 0) (han' : ∀ j, AnalyticAt ℂ (g' j) 0) :
    hahnOf e he k₀ (max J J') (fun j w => padG J g j w + padG J' g' j w) =
      hahnOf e he k₀ J g + hahnOf e he k₀ J' g' := by
  ext x
  obtain ⟨β, i⟩ := x
  rcases le_or_gt i 0 with hi | hi
  · have : i = -((-i).toNat : ℤ) := by omega
    rw [this]
    show (hahnOf e he k₀ (max J J') _).coeff (toLex (β, -((-i).toNat : ℤ))) =
      (hahnOf e he k₀ J g).coeff (toLex (β, -((-i).toNat : ℤ))) +
        (hahnOf e he k₀ J' g').coeff (toLex (β, -((-i).toNat : ℤ)))
    rw [hahnOf_coeff, hahnOf_coeff, hahnOf_coeff]
    set j := (-i).toNat
    by_cases hb : ∃ n : ℤ, β * e = n
    · obtain ⟨n, hn⟩ := hb
      rw [expCoeff_of he _ _ _ hn, expCoeff_of he _ _ _ hn, expCoeff_of he _ _ _ hn,
        convCoeff_eq_opsT, convCoeff_eq_opsT, convCoeff_eq_opsT]
      split_ifs with hk
      · rw [← opsT_add (padG_an han j) (padG_an han' j)]
        congr 1
        funext w
        simp only [padG]
        by_cases hj : j ≤ J <;> by_cases hj' : j ≤ J' <;>
          simp [hj, hj', show j ≤ max J J' ↔ j ≤ J ∨ j ≤ J' from le_max_iff]
      · simp
    · rw [expCoeff_of_not _ _ _ hb, expCoeff_of_not _ _ _ hb, expCoeff_of_not _ _ _ hb, add_zero]
  · show (hahnOf e he k₀ (max J J') _).coeff (toLex (β, i)) =
      (hahnOf e he k₀ J g).coeff (toLex (β, i)) + (hahnOf e he k₀ J' g').coeff (toLex (β, i))
    rw [hahnOf_coeff_pos _ _ _ _ _ hi, hahnOf_coeff_pos _ _ _ _ _ hi,
      hahnOf_coeff_pos _ _ _ _ _ hi, add_zero]

/-! ### The Hahn series of a germ -/

/-- `P` has an expansion (eqB) near `0+`. -/
def HasExp (P : ℝ → ℂ) : Prop := ∃ (e : ℕ) (k₀ : ℤ) (J : ℕ) (g : ℕ → ℂ → ℂ), ConvExp P e k₀ J g

open scoped Classical in
/-- The Hahn series of a germ at `0+` (zero if it has no expansion). -/
def hahnG (P : ℝ → ℂ) : HS :=
  if h : ∃ H : HS, ∃ (e : ℕ) (k₀ : ℤ) (J : ℕ) (g : ℕ → ℂ → ℂ) (hc : ConvExp P e k₀ J g),
    H = hahnOf e hc.pos k₀ J g then h.choose else 0

theorem hahnG_eq {P : ℝ → ℂ} {e : ℕ} {k₀ : ℤ} {J : ℕ} {g : ℕ → ℂ → ℂ}
    (hc : ConvExp P e k₀ J g) : hahnG P = hahnOf e hc.pos k₀ J g := by
  have hex : ∃ H : HS, ∃ (e : ℕ) (k₀ : ℤ) (J : ℕ) (g : ℕ → ℂ → ℂ)
      (hc : ConvExp P e k₀ J g), H = hahnOf e hc.pos k₀ J g := ⟨_, e, k₀, J, g, hc, rfl⟩
  rw [hahnG, dite_eq_left hex]
  obtain ⟨e', k₀', J', g', hc', hH⟩ := hex.choose_spec
  rw [hH]
  exact hahnOf_unique hc' hc

theorem ConvExp.congr' {P Q : ℝ → ℂ} {e : ℕ} {k₀ : ℤ} {J : ℕ} {g : ℕ → ℂ → ℂ}
    (hc : ConvExp P e k₀ J g) (h : ∀ᶠ r in 𝓝[>] (0 : ℝ), P r = Q r) : ConvExp Q e k₀ J g :=
  ⟨hc.pos, hc.an, by filter_upwards [hc.eq, h] with r h1 h2; rw [← h2, h1]⟩

theorem hahnG_congr {P Q : ℝ → ℂ} (hP : HasExp P) (h : ∀ᶠ r in 𝓝[>] (0 : ℝ), P r = Q r) :
    hahnG P = hahnG Q := by
  obtain ⟨e, k₀, J, g, hc⟩ := hP
  rw [hahnG_eq hc, hahnG_eq (hc.congr' h)]

theorem HasExp.congr {P Q : ℝ → ℂ} (hP : HasExp P) (h : ∀ᶠ r in 𝓝[>] (0 : ℝ), P r = Q r) :
    HasExp Q := by
  obtain ⟨e, k₀, J, g, hc⟩ := hP
  exact ⟨e, k₀, J, g, hc.congr' h⟩

theorem hahnG_mul {P Q : ℝ → ℂ} (hP : HasExp P) (hQ : HasExp Q) :
    hahnG (fun r => P r * Q r) = hahnG P * hahnG Q := by
  obtain ⟨e, k₀, J, g, h1⟩ := hP
  obtain ⟨e', k₀', J', g', h2⟩ := hQ
  have r1 := h1.refine h2.pos 0
  have r2 := h2.refine h1.pos 0
  rw [mul_comm e' e] at r2
  have hm := r1.mul r2
  rw [hahnG_eq hm, hahnG_eq r1, hahnG_eq r2]
  exact hahnOf_mul _ r1.an r2.an

theorem HasExp.mul {P Q : ℝ → ℂ} (hP : HasExp P) (hQ : HasExp Q) :
    HasExp (fun r => P r * Q r) := by
  obtain ⟨e, k₀, J, g, h1⟩ := hP
  obtain ⟨e', k₀', J', g', h2⟩ := hQ
  have r1 := h1.refine h2.pos 0
  have r2 := h2.refine h1.pos 0
  rw [mul_comm e' e] at r2
  exact ⟨_, _, _, _, r1.mul r2⟩

theorem common_refine {P Q : ℝ → ℂ} {e e' : ℕ} {k₀ k₀' : ℤ} {J J' : ℕ} {g g' : ℕ → ℂ → ℂ}
    (h1 : ConvExp P e k₀ J g) (h2 : ConvExp Q e' k₀' J' g') :
    ∃ (E : ℕ) (K : ℤ) (G G' : ℕ → ℂ → ℂ), ConvExp P E K J G ∧ ConvExp Q E K J' G' := by
  set K := min (k₀ * e') (k₀' * e)
  have hK1 : k₀ * e' - ((k₀ * e' - K).toNat : ℕ) = K := by
    have : K ≤ k₀ * e' := min_le_left _ _
    omega
  have hK2 : k₀' * e - ((k₀' * e - K).toNat : ℕ) = K := by
    have : K ≤ k₀' * e := min_le_right _ _
    omega
  have r1 := h1.refine h2.pos (k₀ * e' - K).toNat
  have r2 := h2.refine h1.pos (k₀' * e - K).toNat
  rw [hK1] at r1
  rw [hK2, mul_comm e' e] at r2
  exact ⟨_, _, _, _, r1, r2⟩

theorem hahnG_add {P Q : ℝ → ℂ} (hP : HasExp P) (hQ : HasExp Q) :
    hahnG (fun r => P r + Q r) = hahnG P + hahnG Q := by
  obtain ⟨e, k₀, J, g, h1⟩ := hP
  obtain ⟨e', k₀', J', g', h2⟩ := hQ
  obtain ⟨E, K, G, G', r1, r2⟩ := common_refine h1 h2
  rw [hahnG_eq (r1.add r2), hahnG_eq r1, hahnG_eq r2]
  exact hahnOf_add _ r1.an r2.an

theorem HasExp.add {P Q : ℝ → ℂ} (hP : HasExp P) (hQ : HasExp Q) :
    HasExp (fun r => P r + Q r) := by
  obtain ⟨e, k₀, J, g, h1⟩ := hP
  obtain ⟨e', k₀', J', g', h2⟩ := hQ
  obtain ⟨E, K, G, G', r1, r2⟩ := common_refine h1 h2
  exact ⟨_, _, _, _, r1.add r2⟩

theorem convExp_one : ConvExp (fun _ => (1 : ℂ)) 1 0 0 (fun _ _ => 1) :=
  ⟨one_pos, fun _ => analyticAt_const, Eventually.of_forall fun r => by simp⟩

theorem HasExp.one : HasExp (fun _ => (1 : ℂ)) := ⟨_, _, _, _, convExp_one⟩

theorem hahnG_one : hahnG (fun _ => (1 : ℂ)) = 1 := by
  rw [hahnG_eq convExp_one, hahnOf]
  simp only [zero_add, Finset.range_one, Finset.sum_singleton, Int.cast_zero, Nat.cast_one,
    div_one, CharP.cast_eq_zero, neg_zero]
  have ht : taylor (fun _ => (1 : ℂ)) = 1 := by
    ext n
    rcases n with _ | n
    · simp [taylor, opsT]
    · simp [taylor, opsT, iteratedDeriv_const]
  rw [ht, (puis _).map_one, mul_one]
  rfl

theorem opsT_zero_of_hahnOf {e : ℕ} (he : 0 < e) {k₀ : ℤ} {J : ℕ} {g : ℕ → ℂ → ℂ}
    (h : hahnOf e he k₀ J g = 0) {j : ℕ} (hj : j ≤ J) (n : ℕ) : opsT n (g j) = 0 := by
  have he' : (e : ℚ) ≠ 0 := by exact_mod_cast he.ne'
  set nn : ℤ := (n : ℤ) + k₀ with hnn
  have hβ : ((nn : ℚ) / e) * e = (nn : ℚ) := div_mul_cancel₀ _ he'
  have h1 : (hahnOf e he k₀ J g).coeff (toLex ((nn : ℚ) / e, -(j : ℤ))) = 0 := by
    rw [h]; rfl
  rw [hahnOf_coeff, expCoeff_of he _ _ _ hβ, convCoeff_eq_opsT, ite_eq_left (by omega)] at h1
  have hp : padG J g j = g j := by funext w; simp [padG, hj]
  have hidx : (nn - k₀).toNat = n := by omega
  rw [hp, hidx] at h1
  exact h1

/-- A germ whose Hahn series vanishes vanishes near `0+`. -/
theorem eq_zero_of_hahnG {P : ℝ → ℂ} (hP : HasExp P) (h : hahnG P = 0) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), P r = 0 := by
  obtain ⟨e, k₀, J, g, hc⟩ := hP
  have he := hc.pos
  rw [hahnG_eq hc] at h
  have hz : ∀ j ≤ J, g j =ᶠ[𝓝 0] 0 := by
    intro j hj
    have hT : ∀ n : ℕ, opsT n (g j) = 0 := fun n => opsT_zero_of_hahnOf he h hj n
    filter_upwards [opsT_hasSum (hc.an j)] with z hz
    have h0 : (fun n => opsT n (g j) * z ^ n) = fun _ => 0 := by funext n; rw [hT n, zero_mul]
    rw [h0] at hz
    exact hz.unique hasSum_zero
  have hev : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ j ∈ range (J + 1),
      g j ((r ^ ((1 : ℝ) / (e : ℝ)) : ℝ) : ℂ) = 0 := by
    have htend : Tendsto (fun r : ℝ => (((r ^ ((1 : ℝ) / (e : ℝ)) : ℝ)) : ℂ)) (𝓝[>] 0) (𝓝 0) := by
      have h1 : Tendsto (fun r : ℝ => r ^ ((1 : ℝ) / (e : ℝ))) (𝓝[>] 0) (𝓝 0) := by
        have := (Real.continuousAt_rpow_const 0 ((1 : ℝ) / e) (Or.inr (by positivity))).tendsto
        rw [Real.zero_rpow (by positivity)] at this
        exact this.mono_left nhdsWithin_le_nhds
      have := (continuous_ofReal.tendsto 0).comp h1
      rw [ofReal_zero] at this
      exact this
    rw [Filter.eventually_all_finset]
    intro j hj
    exact htend.eventually (hz j (by rw [Finset.mem_range] at hj; omega))
  filter_upwards [hc.eq, hev] with r hr hr'
  rw [hr]
  exact Finset.sum_eq_zero fun j hj => by rw [hr' j hj, mul_zero]

end SemialgMoments.ArithVar
