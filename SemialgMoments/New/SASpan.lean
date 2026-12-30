module

public import SemialgMoments.New.PeriodLevel
public import OAI.NumberTheory.Transcendence.MumfordTate.KZ.Subgraph

/-!
# The semialgebraic-integrand filtration `𝒮_d`

`𝒮_d` is the `ℚ̄`-span of absolutely convergent integrals of *semialgebraic* functions in at
most `d` real variables, as against `𝒦_d` (`kzSpan`), where the integrand must be rational.
-/

@[expose] public section
noncomputable section

namespace SemialgMoments

open MeasureTheory
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.KZ
open OAI.NumberTheory.Transcendence.Geo

variable {n : ℕ}

/-- Membership of the signed subgraph, stated without `Real.sqrt`: this is the form in which
semialgebraicity is visible, since it only compares `y ^ 2` with `± f x`. -/
theorem mem_signedRegion_iff (f : (Fin n → ℝ) → ℝ) (y : ℝ) (x : Fin n → ℝ) :
    (y, x) ∈ signedRegion f ↔ (0 < y ∧ y ^ 2 ≤ f x) ∨ (y ≤ 0 ∧ y ^ 2 < - f x) := by
  simp only [signedRegion, Set.mem_ofPred_eq, Set.mem_Ioc]
  constructor
  · rintro ⟨h1, h2⟩
    rcases le_or_gt y 0 with hy | hy
    · refine Or.inr ⟨hy, ?_⟩
      have hfx : 0 ≤ -f x := by
        by_contra hc
        push Not at hc
        rw [Real.sqrt_eq_zero_of_nonpos hc.le] at h1
        linarith
      have ha : Real.sqrt (-f x) ^ 2 = -f x := Real.sq_sqrt hfx
      nlinarith [Real.sqrt_nonneg (-f x)]
    · refine Or.inl ⟨hy, ?_⟩
      have hfx : 0 ≤ f x := by
        by_contra hc
        push Not at hc
        rw [Real.sqrt_eq_zero_of_nonpos hc.le] at h2
        linarith
      have ha : Real.sqrt (f x) ^ 2 = f x := Real.sq_sqrt hfx
      nlinarith [Real.sqrt_nonneg (f x)]
  · rintro (⟨hy, hle⟩ | ⟨hy, hlt⟩)
    · have hfx : 0 ≤ f x := by nlinarith
      constructor
      · have : Real.sqrt (-f x) = 0 := Real.sqrt_eq_zero_of_nonpos (by linarith)
        rw [this]; linarith
      · nlinarith [Real.sq_sqrt hfx, Real.sqrt_nonneg (f x)]
    · have hfx : f x < 0 := by nlinarith
      constructor
      · nlinarith [Real.sq_sqrt (by linarith : (0:ℝ) ≤ -f x), Real.sqrt_nonneg (-f x)]
      · rw [Real.sqrt_eq_zero_of_nonpos hfx.le]; exact hy

/-- The signed subgraph of a semialgebraic function is semialgebraic, as a subset of
`ℝ^{n+1}` with the extra variable in coordinate `0`. -/
theorem sa_signedRegion {f : (Fin n → ℝ) → ℝ} (hf : SA (∅ : Set ℝ) f) :
    SA (∅ : Set ℝ) (fun z : Fin (n + 1) → ℝ =>
      (z 0, fun i => z ((0 : Fin (n + 1)).succAbove i)) ∈ signedRegion f) := by
  have hcongr : ∀ z : Fin (n + 1) → ℝ,
      ((z 0, fun i => z ((0 : Fin (n + 1)).succAbove i)) ∈ signedRegion f ↔
        (0 < z 0 ∧ z 0 ^ 2 ≤ f (fun i => z ((0 : Fin (n + 1)).succAbove i))) ∨
        (z 0 ≤ 0 ∧ z 0 ^ 2 < - f (fun i => z ((0 : Fin (n + 1)).succAbove i)))) :=
    fun z => mem_signedRegion_iff f _ _
  have hcomp : SA (∅ : Set ℝ)
      (fun z : Fin (n + 1) → ℝ => f (fun i => z ((0 : Fin (n + 1)).succAbove i))) := by
    sadef
  refine SA.congr' ?_ (fun z => (hcongr z).symm)
  sadef

/-- **One extra variable converts a semialgebraic integrand into a rational one.**
An absolutely convergent integral of a semialgebraic function of `n` variables is a
Kontsevich-Zagier integral in `n + 1` variables.  This is the inclusion `𝒮_n ⊆ 𝒦_{n+1}`. -/
theorem isRealPeriodIn_of_sa {f : (Fin n → ℝ) → ℝ} (hf : SA (∅ : Set ℝ) f)
    (hi : Integrable f) : IsRealPeriodIn (n + 1) (∫ x, f x) := by
  have hqe : Geo.SA.QE := Geo.SA.QE.assembled
  have hqf := (sa_signedRegion hf).qf_empty (algebraMap realAlg ℝ)
  refine isRealPeriodIn_signedRegion f hi ?_ hqf
  have hms := hqf.measurableSet
  let e := MeasurableEquiv.piFinSuccAbove (n := n) (fun _ => ℝ) 0
  have hpre : e ⁻¹' signedRegion f =
      {z : Fin (n + 1) → ℝ |
        (z 0, fun i => z ((0 : Fin (n + 1)).succAbove i)) ∈ signedRegion f} := rfl
  exact (MeasurableEquiv.measurableSet_preimage e).mp (hpre ▸ hms)

/-! ## The filtration `𝒮_d` -/

/-- `r` is an absolutely convergent integral of a semialgebraic function of `n` variables. -/
def IsSARealIn (n : ℕ) (r : ℝ) : Prop :=
  ∃ f : (Fin n → ℝ) → ℝ, SA (∅ : Set ℝ) f ∧ Integrable f ∧ ∫ x, f x = r

/-- `𝒮_d`: the `ℚ̄`-span of absolutely convergent integrals of semialgebraic functions in at
most `d` real variables.  Compare `kzSpan`, where the integrand must be rational. -/
def saSpan (d : ℕ) : Submodule Problem26.KZ.Qbar ℂ :=
  Submodule.span Problem26.KZ.Qbar
    (Complex.ofReal '' {r : ℝ | ∃ n ≤ d, IsSARealIn n r})

theorem saSpan_mono {d e : ℕ} (h : d ≤ e) : saSpan d ≤ saSpan e := by
  refine Submodule.span_mono (Set.image_mono ?_)
  rintro r ⟨n, hn, hr⟩
  exact ⟨n, hn.trans h, hr⟩

/-- **`𝒮_d ⊆ 𝒦_{d+1}`.**  One extra variable buys the passage from semialgebraic integrands
to rational ones. -/
theorem saSpan_le_kzSpan (d : ℕ) : saSpan d ≤ kzSpan (d + 1) := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨r, ⟨n, hn, f, hf, hi, rfl⟩, rfl⟩
  refine Submodule.subset_span ⟨_, ⟨n + 1, Nat.succ_le_succ hn, ?_⟩, rfl⟩
  exact (isKZRealIn_iff _ _).mpr (isRealPeriodIn_of_sa hf hi)

/-! ## Products: `𝒮_i · 𝒮_j ⊆ 𝒮_{i+j}` -/

section Product
variable {i j : ℕ}

/-- The measure-preserving splitting of `ℝ^{i+j}` into `ℝ^i × ℝ^j`. -/
def splitEquiv (i j : ℕ) : ((Fin i → ℝ) × (Fin j → ℝ)) ≃ᵐ (Fin (i + j) → ℝ) :=
  (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin i ⊕ Fin j => ℝ)).symm.trans
    (MeasurableEquiv.piCongrLeft (fun _ : Fin (i + j) => ℝ) finSumFinEquiv)

theorem measurePreserving_splitEquiv (i j : ℕ) :
    MeasurePreserving (splitEquiv i j) volume volume :=
  (MeasureTheory.volume_measurePreserving_piCongrLeft
      (fun _ : Fin (i + j) => ℝ) finSumFinEquiv).comp
    (MeasureTheory.volume_measurePreserving_sumPiEquivProdPi_symm
      (fun _ : Fin i ⊕ Fin j => ℝ))

theorem splitEquiv_apply_castAdd (z : (Fin i → ℝ) × (Fin j → ℝ)) (a : Fin i) :
    splitEquiv i j z (Fin.castAdd j a) = z.1 a := by
  rw [← finSumFinEquiv_apply_left]
  simp only [splitEquiv, MeasurableEquiv.coe_trans, Function.comp_apply,
    MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply,
    MeasurableEquiv.coe_sumPiEquivProdPi_symm]
  rfl

theorem splitEquiv_apply_natAdd (z : (Fin i → ℝ) × (Fin j → ℝ)) (b : Fin j) :
    splitEquiv i j z (Fin.natAdd i b) = z.2 b := by
  rw [← finSumFinEquiv_apply_right]
  simp only [splitEquiv, MeasurableEquiv.coe_trans, Function.comp_apply,
    MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply,
    MeasurableEquiv.coe_sumPiEquivProdPi_symm]
  rfl

/-- The product of two semialgebraic integrals is a semialgebraic integral in the sum of the
variable counts. -/
theorem IsSARealIn.mul {r s : ℝ} (hr : IsSARealIn i r) (hs : IsSARealIn j s) :
    IsSARealIn (i + j) (r * s) := by
  obtain ⟨f, hf, hfi, rfl⟩ := hr
  obtain ⟨g, hg, hgi, rfl⟩ := hs
  classical
  refine ⟨fun z =>
    f (fun a => z (finSumFinEquiv (Sum.inl a))) * g (fun b => z (finSumFinEquiv (Sum.inr b))),
    by sadef, ?_, ?_⟩
  all_goals
    have hcomp : ∀ z : (Fin i → ℝ) × (Fin j → ℝ),
        (fun w : Fin (i + j) → ℝ =>
          f (fun a => w (finSumFinEquiv (Sum.inl a))) *
            g (fun b => w (finSumFinEquiv (Sum.inr b)))) (splitEquiv i j z)
          = f z.1 * g z.2 := by
      intro z
      simp [splitEquiv_apply_castAdd, splitEquiv_apply_natAdd]
    have hprod : Integrable (fun z : (Fin i → ℝ) × (Fin j → ℝ) => f z.1 * g z.2) volume := by
      rw [MeasureTheory.Measure.volume_eq_prod]
      exact hfi.mul_prod hgi
  · rw [← (measurePreserving_splitEquiv i j).integrable_comp_emb
      (splitEquiv i j).measurableEmbedding]
    exact hprod.congr (by filter_upwards with z using (hcomp z).symm)
  · rw [← (measurePreserving_splitEquiv i j).integral_comp
      (splitEquiv i j).measurableEmbedding]
    simp only [hcomp]
    rw [MeasureTheory.Measure.volume_eq_prod]
    exact MeasureTheory.integral_prod_mul f g

end Product

/-! ## The reverse inclusion `𝒦_d ⊆ 𝒮_d` -/

section Reverse
variable {m : ℕ}

/-- A sign condition is semialgebraic. -/
theorem sa_signCond (c : MvPolynomial (Fin m) Problem26.KZ.RealAlg × Bool) :
    SA (∅ : Set ℝ) (fun x : Fin m → ℝ => Problem26.KZ.SignCond x c) := by
  unfold Problem26.KZ.SignCond
  by_cases hc : c.2 = true
  · simp only [hc, ite_true]; sadef
  · simp only [Bool.not_eq_true] at hc
    simp only [hc, Bool.false_eq_true, ite_false]; sadef

/-- A clause, a finite conjunction of sign conditions, is semialgebraic. -/
theorem sa_clause (clause : List (MvPolynomial (Fin m) Problem26.KZ.RealAlg × Bool)) :
    SA (∅ : Set ℝ) (fun x : Fin m → ℝ => ∀ c ∈ clause, Problem26.KZ.SignCond x c) := by
  induction clause with
  | nil =>
      refine SA.congr' (p := fun _ : Fin m → ℝ => True) (by sadef) fun x => ?_
      simp
  | cons c cs ih =>
      have h1 := sa_signCond (m := m) c
      refine SA.congr'
        (p := fun x : Fin m → ℝ =>
          Problem26.KZ.SignCond x c ∧ ∀ d ∈ cs, Problem26.KZ.SignCond x d) (by sadef) fun x => ?_
      simp [List.forall_mem_cons]

/-- A domain in disjunctive normal form is semialgebraic. -/
theorem sa_domain (region : List (List (MvPolynomial (Fin m) Problem26.KZ.RealAlg × Bool))) :
    SA (∅ : Set ℝ) (fun x : Fin m → ℝ => x ∈ Problem26.KZ.Domain region) := by
  induction region with
  | nil =>
      refine SA.congr' (p := fun _ : Fin m → ℝ => False) (by sadef) fun x => ?_
      simp [Problem26.KZ.Domain]
  | cons c cs ih =>
      have h1 := sa_clause (m := m) c
      refine SA.congr'
        (p := fun x : Fin m → ℝ =>
          (∀ d ∈ c, Problem26.KZ.SignCond x d) ∨ x ∈ Problem26.KZ.Domain cs) (by sadef) fun x => ?_
      simp only [Problem26.KZ.Domain, Set.mem_iUnion, List.mem_cons, Set.mem_ofPred_eq]
      constructor
      · rintro (h | ⟨cl, hcl, h⟩)
        · exact ⟨c, Or.inl rfl, h⟩
        · exact ⟨cl, Or.inr hcl, h⟩
      · rintro ⟨cl, (rfl | hcl), h⟩
        · exact Or.inl h
        · exact Or.inr ⟨cl, hcl, h⟩

/-- A rational-integrand KZ integral is a semialgebraic integral in the *same* number of
variables: extend the integrand by zero off the domain. -/
theorem isSARealIn_of_isKZRealIn {r : ℝ} (h : IsKZRealIn m r) : IsSARealIn m r := by
  classical
  obtain ⟨region, P, Q, hQ, hint, hval⟩ := h
  have hqe : Geo.SA.QE := Geo.SA.QE.assembled
  have hms : MeasurableSet (Problem26.KZ.Domain region) :=
    ((sa_domain region).qf_empty (algebraMap realAlg ℝ)).measurableSet
  have hdom := sa_domain (m := m) region
  refine ⟨fun x => if x ∈ Problem26.KZ.Domain region then
      Problem26.KZ.ev P x / Problem26.KZ.ev Q x else 0, by sadef, ?_, ?_⟩
  · rw [show (fun x : Fin m → ℝ => if x ∈ Problem26.KZ.Domain region then
        Problem26.KZ.ev P x / Problem26.KZ.ev Q x else 0)
      = (Problem26.KZ.Domain region).indicator
          (fun x => Problem26.KZ.ev P x / Problem26.KZ.ev Q x) from rfl]
    exact (integrable_indicator_iff hms).mpr hint
  · rw [show (fun x : Fin m → ℝ => if x ∈ Problem26.KZ.Domain region then
        Problem26.KZ.ev P x / Problem26.KZ.ev Q x else 0)
      = (Problem26.KZ.Domain region).indicator
          (fun x => Problem26.KZ.ev P x / Problem26.KZ.ev Q x) from rfl]
    rw [integral_indicator hms]
    exact hval

end Reverse

/-! ## The arithmetic corollary -/

/-- **`𝒮_i · 𝒮_j ⊆ 𝒮_{i+j}`.** -/
theorem saSpan_mul_le (i j : ℕ) : saSpan i * saSpan j ≤ saSpan (i + j) := by
  rw [saSpan, saSpan, Submodule.span_mul_span]
  refine Submodule.span_le.mpr ?_
  rintro w hw
  obtain ⟨u, hu, v, hv, rfl⟩ := Set.mem_mul.mp hw
  obtain ⟨r, ⟨m, hm, hr⟩, rfl⟩ := hu
  obtain ⟨s, ⟨n, hn, hs⟩, rfl⟩ := hv
  refine Submodule.subset_span ⟨r * s, ⟨m + n, by omega, ?_⟩, by push_cast; ring⟩
  exact hr.mul hs

/-- **`𝒦_d ⊆ 𝒮_d`.**  Together with `saSpan_le_kzSpan` this is the sandwich
`𝒦_d ⊆ 𝒮_d ⊆ 𝒦_{d+1}` of the survey, §10. -/
theorem kzSpan_le_saSpan (d : ℕ) : kzSpan d ≤ saSpan d := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨r, ⟨n, hn, hr⟩, rfl⟩
  exact Submodule.subset_span ⟨r, ⟨n, hn, isSARealIn_of_isKZRealIn hr⟩, rfl⟩

/-- Squares drop into twice the level. -/
theorem sq_mem_saSpan {d : ℕ} {z : ℂ} (hz : z ∈ saSpan d) : z ^ 2 ∈ saSpan (d + d) := by
  rw [sq]
  exact saSpan_mul_le d d (Submodule.mul_mem_mul hz hz)

/-- **Corollary 10.2, first half.**  `𝒮_d ∩ π^{d+1}·𝒫 = {0}`: a `ℚ̄`-linear combination of
absolutely convergent integrals of semialgebraic functions in at most `d` variables is never
`π^{d+1}` times a period, unless it is zero.

The proof is the squaring argument: `z²` lies in `𝒮_{2d} ⊆ 𝒦_{2d+1}`, where the level bound
`period_level_kz` applies to `z² = π^{(2d+1)+1} y²`. -/
theorem saSpan_period_level {d : ℕ} {z y : ℂ} (hz : z ∈ saSpan d)
    (hy : y ∈ Problem26.KZ.periodRing) (h : z = (Real.pi : ℂ) ^ (d + 1) * y) : z = 0 := by
  have hk : z ^ 2 ∈ kzSpan (d + d + 1) := saSpan_le_kzSpan (d + d) (sq_mem_saSpan hz)
  have hy2 : y ^ 2 ∈ Problem26.KZ.periodRing := by rw [sq]; exact mul_mem hy hy
  have hsplit : z ^ 2 = (Real.pi : ℂ) ^ (d + d + 1 + 1) * y ^ 2 := by
    rw [h, mul_pow, ← pow_mul]
    congr 2
    omega
  have hzero : z ^ 2 = 0 := period_level_kz hk hy2 hsplit
  exact pow_eq_zero_iff (two_ne_zero) |>.mp hzero

/-- `π` is a one-variable semialgebraic integral. -/
theorem isSARealIn_one_pi : IsSARealIn 1 Real.pi := by
  have hmp := MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ
  have hemb := (MeasurableEquiv.funUnique (Fin 1) ℝ).measurableEmbedding
  have hfun : ∀ x : Fin 1 → ℝ, MeasurableEquiv.funUnique (Fin 1) ℝ x = x 0 := fun _ => rfl
  refine ⟨fun x => (1 + x 0 ^ 2)⁻¹, by sadef, ?_, ?_⟩
  · rw [show (fun x : Fin 1 → ℝ => (1 + x 0 ^ 2)⁻¹)
        = (fun y : ℝ => (1 + y ^ 2)⁻¹) ∘ (MeasurableEquiv.funUnique (Fin 1) ℝ) from rfl]
    exact (hmp.integrable_comp_emb hemb).mpr integrable_inv_one_add_sq
  · have h := hmp.integral_comp hemb (fun y : ℝ => (1 + y ^ 2)⁻¹)
    rw [integral_univ_inv_one_add_sq] at h
    exact h

/-- `π^{d+1}` is a semialgebraic integral in `d+1` variables. -/
theorem isSARealIn_pi_pow : ∀ d : ℕ, IsSARealIn (d + 1) (Real.pi ^ (d + 1))
  | 0 => by simpa using isSARealIn_one_pi
  | (d + 1) => by
      have h := (isSARealIn_pi_pow d).mul isSARealIn_one_pi
      rwa [← pow_succ] at h

/-- `π^{d+1} ∈ 𝒮_{d+1}`. -/
theorem pi_pow_mem_saSpan (d : ℕ) : ((Real.pi : ℂ) ^ (d + 1)) ∈ saSpan (d + 1) :=
  Submodule.subset_span
    ⟨Real.pi ^ (d + 1), ⟨d + 1, le_refl _, isSARealIn_pi_pow d⟩, by push_cast; ring⟩

/-- `π^{d+1} ∉ 𝒮_d`. -/
theorem pi_pow_not_mem_saSpan (d : ℕ) : ((Real.pi : ℂ) ^ (d + 1)) ∉ saSpan d := by
  intro hmem
  have h0 : ((Real.pi : ℂ) ^ (d + 1)) = 0 :=
    saSpan_period_level hmem (one_mem _) (by rw [mul_one])
  exact (pow_ne_zero _ (by exact_mod_cast Real.pi_ne_zero)) h0

/-- **Corollary 10.2, second half: the filtration is strict.**  `𝒮_d ⊊ 𝒮_{d+1}`. -/
theorem saSpan_lt (d : ℕ) : saSpan d < saSpan (d + 1) :=
  lt_of_le_of_ne (saSpan_mono (Nat.le_succ d)) fun h =>
    pi_pow_not_mem_saSpan d (h ▸ pi_pow_mem_saSpan d)

/-- **The exact level of `π^j`.**  For `j ≥ 1`, `π^j` lies in `𝒮_d` precisely when `d ≥ j`:
expressing `π^j` as a `ℚ̄`-combination of semialgebraic integrals needs exactly `j` variables,
no fewer.  This is the first row of the dimension table of the survey, §10. -/
theorem pi_pow_mem_saSpan_iff {j d : ℕ} (hj : 1 ≤ j) :
    ((Real.pi : ℂ) ^ j ∈ saSpan d) ↔ j ≤ d := by
  obtain ⟨e, rfl⟩ : ∃ e, j = e + 1 := ⟨j - 1, by omega⟩
  constructor
  · intro hmem
    by_contra hlt
    exact pi_pow_not_mem_saSpan e (saSpan_mono (by omega) hmem)
  · intro hle
    exact saSpan_mono hle (pi_pow_mem_saSpan e)

end SemialgMoments

end
end
