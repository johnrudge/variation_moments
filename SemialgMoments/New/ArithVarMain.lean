module

public import SemialgMoments.New.ArithVarVar
public import SemialgMoments.New.ArithVarMellinAn
public import SemialgMoments.New.ArithVarMellinSA
public import SemialgMoments.New.ArithVarConv
public import SemialgMoments.New.ArithVarBranches

/-!
# Arithmetic variation: Proposition 4.5 and Theorems A, B, C

* `prop_moving_approx`, `prop_moving`, `prop_moving_nilR`: **Proposition 4.5**.  If `P ∈ ℐ_q`
  (presentation `K` with the mass bound of Lemma 4.3) then the coefficient of `r^β (log r)^j` in
  any expansion of `P` lies in `𝒮_{q-j}` (and vanishes for `j > q`).
* `thmB_coeff`, `thmB`, `thmB_finite_iff`: **Theorem B** from the hypothesis `VarInclusion`.
* `thmC_iff`, `thmC`: **Theorem C** from the hypothesis `VarInclusion`.
-/

@[expose] public section
noncomputable section

namespace SemialgMoments.ArithVar

open Complex Filter Topology Set MeasureTheory Problem26 Asymptotics
open OAI.NumberTheory.Transcendence

/-! ## Proposition 4.5 -/

/-- **Proposition 4.5, finite-approximant form.**  Let `P ∈ ℐ_q` be given by `K` satisfying the
mass bound.  If near `0+`, `P(r) = Σ_{(β',l) ∈ T} a_{β',l} r^{β'} (log r)^l + O(r^{β+η})`, `η > 0`,
then `a_{β,j} ∈ 𝒮_{q-j}`, and `a_{β,j} = 0` for `j > q`. -/
theorem prop_moving_approx {q : ℕ} {K : (Fin (q + 1) → ℝ) → ℂ} {P : ℝ → ℂ}
    (hK : ParamRep q K P) (hM : MassBound K) (T : Finset (ℚ × ℕ)) (a : ℚ × ℕ → ℂ) (β : ℚ)
    {η : ℝ} (hη : 0 < η)
    (hexp : (fun r : ℝ => P r - nilR T a r) =O[𝓝[>] (0 : ℝ)] fun r : ℝ => r ^ ((β : ℝ) + η))
    (j : ℕ) (hj : (β, j) ∈ T) : a (β, j) ∈ saSpan (q - j) ∧ (q < j → a (β, j) = 0) := by
  have hside := mellinSide_of_expansion P T a β hη (T.sup Prod.snd)
    (fun p hp => Finset.le_sup (f := Prod.snd) hp) hexp
  have := coeff_mem_of_mellinSide hK hM β _ _ hside j (Finset.le_sup (f := Prod.snd) hj)
  simpa only [hj, ite_true] using this

/-- **Proposition 4.5 for finite sums.** -/
theorem prop_moving_nilR {q : ℕ} {K : (Fin (q + 1) → ℝ) → ℂ} {P : ℝ → ℂ}
    (hK : ParamRep q K P) (hM : MassBound K) (T : Finset (ℚ × ℕ)) (c : ℚ × ℕ → ℂ)
    (hP : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), P r = nilR T c r) (p : ℚ × ℕ) (hp : p ∈ T) :
    c p ∈ saSpan (q - p.2) ∧ (q < p.2 → c p = 0) := by
  refine prop_moving_approx hK hM T c p.1 one_pos ?_ p.2 hp
  have : (fun r : ℝ => P r - nilR T c r) =ᶠ[𝓝[>] (0 : ℝ)] fun _ => 0 := by
    filter_upwards [hP] with r hr
    rw [hr, sub_self]
  exact this.trans_isBigO (isBigO_zero _ _)

/-- A partial sum of a Puiseux–log expansion as a finite sum over `ℚ × ℕ`. -/
theorem plPartial_eq_nilR {e : ℕ} (he : 0 < e) (k₀ K : ℤ) (J : ℕ) (c : ℤ → ℕ → ℂ) (r : ℝ) :
    plPartial e k₀ K J c r =
      nilR ((Finset.Ico k₀ K ×ˢ Finset.range (J + 1)).image
        (fun x : ℤ × ℕ => (((x.1 : ℚ) / (e : ℚ)), x.2)))
        (fun p => c ⌊p.1 * (e : ℚ)⌋ p.2) r := by
  have he' : (e : ℚ) ≠ 0 := by exact_mod_cast he.ne'
  unfold plPartial nilR
  rw [Finset.sum_image, Finset.sum_product]
  · refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
    have h1 : ⌊(k : ℚ) / (e : ℚ) * (e : ℚ)⌋ = k := by
      rw [div_mul_cancel₀ _ he']; exact Int.floor_intCast k
    simp only [h1]
    push_cast
    rfl
  · rintro ⟨k, j⟩ - ⟨k', j'⟩ - h
    simp only [Prod.mk.injEq] at h ⊢
    refine ⟨?_, h.2⟩
    have := h.1
    field_simp at this
    exact_mod_cast this

/-- **Proposition 4.5.**  If `P ∈ ℐ_q` (presentation `K` with the mass bound) has the expansion
`Σ c_{k,j} r^{k/e} (log r)^j`, then `c_{k,j} ∈ 𝒮_{q-j}`, and `c_{k,j} = 0` for `j > q`. -/
theorem prop_moving {q : ℕ} {K : (Fin (q + 1) → ℝ) → ℂ} {P : ℝ → ℂ}
    (hK : ParamRep q K P) (hM : MassBound K) {e : ℕ} {k₀ : ℤ} {J : ℕ} {c : ℤ → ℕ → ℂ}
    (h : PLExp' P e k₀ J c) (k : ℤ) (hk : k₀ ≤ k) (j : ℕ) (hj : j ≤ J) :
    c k j ∈ saSpan (q - j) ∧ (q < j → c k j = 0) := by
  have he' : (e : ℚ) ≠ 0 := by exact_mod_cast h.pos.ne'
  have happ := h.approx k
  simp only [plPartial_eq_nilR h.pos] at happ
  have hη : (0 : ℝ) < 1 / (2 * (e : ℝ)) := by
    have : (0 : ℝ) < e := by exact_mod_cast h.pos
    positivity
  have hβ : (((k : ℚ) / (e : ℚ) : ℚ) : ℝ) = (k : ℝ) / (e : ℝ) := by push_cast; rfl
  rw [← hβ] at happ
  have := prop_moving_approx hK hM _ _ ((k : ℚ) / (e : ℚ)) hη happ j
    (Finset.mem_image.2 ⟨(k, j), Finset.mem_product.2
      ⟨Finset.mem_Ico.2 ⟨hk, by omega⟩, Finset.mem_range.2 (by omega)⟩, rfl⟩)
  have h1 : ⌊(k : ℚ) / (e : ℚ) * (e : ℚ)⌋ = k := by
    rw [div_mul_cancel₀ _ he']; exact Int.floor_intCast k
  simpa only [h1] using this

/-! ## From `2πi ℐ_{n-1}` to coefficients in `π 𝒮_{n-1-j}` -/

theorem pi_notMem_saSpan_zero : (Real.pi : ℂ) ∉ saSpan 0 := by
  simpa using pi_pow_not_mem_saSpan 0

/-- If `P = lam • Δ` near `0+` with `P ∈ ℐ_q` (mass bound), the coefficients of a finite
approximant of `Δ` satisfy `lam · a_{β,j} ∈ 𝒮_{q-j}`. -/
theorem coeff_scaled {q : ℕ} {K : (Fin (q + 1) → ℝ) → ℂ} {P Δ : ℝ → ℂ}
    (hK : ParamRep q K P) (hM : MassBound K) (lam : ℂ)
    (hP : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), P r = lam * Δ r)
    (T : Finset (ℚ × ℕ)) (a : ℚ × ℕ → ℂ) (β : ℚ) {η : ℝ} (hη : 0 < η)
    (hexp : (fun r : ℝ => Δ r - nilR T a r) =O[𝓝[>] (0 : ℝ)] fun r : ℝ => r ^ ((β : ℝ) + η))
    (j : ℕ) (hj : (β, j) ∈ T) :
    lam * a (β, j) ∈ saSpan (q - j) ∧ (q < j → lam * a (β, j) = 0) := by
  refine prop_moving_approx hK hM T (fun p => lam * a p) β hη ?_ j hj
  refine ((hexp.const_mul_left lam).congr' ?_ EventuallyEq.rfl)
  filter_upwards [hP] with r hr
  rw [hr]
  unfold nilR
  rw [mul_sub, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun p _ => by ring

/-- **The coefficient bound for elements of `2πi ℐ_{n-1}`** (with the mass bound of Lemma 4.3):
the coefficients of a finite approximant lie in `π 𝒮_{n-1-j}`. -/
theorem piSA_of_inTwoPiI {n : ℕ} {Δ : ℝ → ℂ} (hΔ : InTwoPiI n Δ)
    (hM : ∀ q, n = q + 1 → MassHyp q)
    (T : Finset (ℚ × ℕ)) (a : ℚ × ℕ → ℂ) (β : ℚ) {η : ℝ} (hη : 0 < η)
    (hexp : (fun r : ℝ => Δ r - nilR T a r) =O[𝓝[>] (0 : ℝ)] fun r : ℝ => r ^ ((β : ℝ) + η))
    (j : ℕ) (hj : (β, j) ∈ T) : FiltVar.piSA n j (a (β, j)) := by
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  rcases n with _ | q
  · -- `Δ = 0` near `0+`: every coefficient vanishes
    left
    by_contra hne
    obtain ⟨K, hK, hMB⟩ := inIM_zero 0
    have := coeff_scaled hK hMB ((Real.pi : ℂ) / a (β, j)) (Δ := Δ) (by
      filter_upwards [hΔ] with r hr
      rw [hr, mul_zero]) T a β hη hexp j hj
    rw [div_mul_cancel₀ _ hne] at this
    rcases Nat.eq_zero_or_pos j with h0 | h0
    · subst h0
      exact pi_notMem_saSpan_zero this.1
    · exact hpi (this.2 h0)
  · obtain ⟨P, ⟨K, hK⟩, hP⟩ := hΔ
    have h2 : (2 * (Real.pi : ℂ) * I) ≠ 0 := by simp [hpi]
    have := coeff_scaled hK (hM q rfl K P hK) (1 / (2 * Real.pi * I)) (Δ := Δ) (by
      filter_upwards [hP] with r hr
      rw [hr]; field_simp) T a β hη hexp j hj
    by_cases hjq : q < j
    · left
      have h3 := this.2 hjq
      rcases mul_eq_zero.1 h3 with h | h
      · exact absurd h (one_div_ne_zero h2)
      · exact h
    · right
      refine ⟨by omega, 2 * I * (1 / (2 * Real.pi * I) * a (β, j)), ?_, by field_simp⟩
      rw [show q + 1 - 1 - j = q - j by omega]
      refine qbar_mul_mem_saSpan (mul_mem ?_ FiltVar.I_mem_Qbar) this.1
      exact_mod_cast natCast_mem KZ.Qbar 2

/-- Coefficient bound for an expansion of an element of `2πi ℐ_{n-1}`. -/
theorem piSA_of_plExp' {n : ℕ} {Δ : ℝ → ℂ} (hΔ : InTwoPiI n Δ)
    (hM : ∀ q, n = q + 1 → MassHyp q) {e : ℕ} {k₀ : ℤ} {J : ℕ} {c : ℤ → ℕ → ℂ}
    (h : PLExp' Δ e k₀ J c) (k : ℤ) (hk : k₀ ≤ k) (j : ℕ) (hj : j ≤ J) :
    FiltVar.piSA n j (c k j) := by
  have he' : (e : ℚ) ≠ 0 := by exact_mod_cast h.pos.ne'
  have happ := h.approx k
  simp only [plPartial_eq_nilR h.pos] at happ
  have hη : (0 : ℝ) < 1 / (2 * (e : ℝ)) := by
    have : (0 : ℝ) < e := by exact_mod_cast h.pos
    positivity
  have hβ : (((k : ℚ) / (e : ℚ) : ℚ) : ℝ) = (k : ℝ) / (e : ℝ) := by push_cast; rfl
  rw [← hβ] at happ
  have := piSA_of_inTwoPiI hΔ hM _ _ ((k : ℚ) / (e : ℚ)) hη happ j
    (Finset.mem_image.2 ⟨(k, j), Finset.mem_product.2
      ⟨Finset.mem_Ico.2 ⟨hk, by omega⟩, Finset.mem_range.2 (by omega)⟩, rfl⟩)
  have h1 : ⌊(k : ℚ) / (e : ℚ) * (e : ℚ)⌋ = k := by
    rw [div_mul_cancel₀ _ he']; exact Int.floor_intCast k
  simpa only [h1] using this

/-! ## Theorem B -/

/-- **Theorem B, coefficient bound.**  Assume the geometric inclusion `𝒱_n ⊆ 2πi ℐ_{n-1}` and the
mass bound of Lemma 4.3.  Then for every `Δ ∈ 𝒱_n` and EVERY expansion
`Δ ~ Σ c_{k,j} t^{k/e} (log t)^j`, `c_{k,j} ∈ π 𝒮_{n-1-j}` (in particular `c_{k,j} = 0` for
`j ≥ n`). -/
theorem thmB_coeff {n : ℕ} (hV : VarInclusion n) (hM : ∀ q, n = q + 1 → MassHyp q)
    {Δ : ℝ → ℂ} (hΔ : InV n Δ) {e : ℕ} {k₀ : ℤ} {J : ℕ} {c : ℤ → ℕ → ℂ}
    (h : PLExp' Δ e k₀ J c) (k : ℤ) (hk : k₀ ≤ k) (j : ℕ) (hj : j ≤ J) :
    FiltVar.piSA n j (c k j) :=
  piSA_of_plExp' (hV Δ hΔ) hM h k hk j hj

theorem ConvExp.const_mul {P : ℝ → ℂ} {e : ℕ} {k₀ : ℤ} {J : ℕ} {g : ℕ → ℂ → ℂ}
    (h : ConvExp P e k₀ J g) (lam : ℂ) {Δ : ℝ → ℂ}
    (hΔ : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), Δ r = lam * P r) :
    ConvExp Δ e k₀ J (fun j z => lam * g j z) where
  pos := h.pos
  an j := analyticAt_const.mul (h.an j)
  eq := by
    filter_upwards [h.eq, hΔ] with r hr hr'
    rw [hr', hr, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring

/-- **Theorem B, first part.**  Assume the geometric inclusion and both conclusions of Lemma 4.3
in dimension `q = n - 1`.  Every `Δ ∈ 𝒱_{q+1}` has a convergent expansion (2.5), whose coefficients
lie in `π 𝒮_{q-j}`.  (Uniqueness of the coefficients: `PLExp'.unique`.) -/
theorem thmB {q : ℕ} (hV : VarInclusion (q + 1)) (hM : MassHyp q) (hE : ExpHyp q)
    {Δ : ℝ → ℂ} (hΔ : InV (q + 1) Δ) :
    ∃ (e : ℕ) (k₀ : ℤ) (J : ℕ) (g : ℕ → ℂ → ℂ), ConvExp Δ e k₀ J g ∧
      ∀ (k : ℤ) (j : ℕ), j ≤ J → FiltVar.piSA (q + 1) j (convCoeff g k₀ k j) := by
  obtain ⟨P, ⟨K, hK⟩, hP⟩ := hV Δ hΔ
  obtain ⟨e, k₀, J, g, hg⟩ := hE K P hK
  have hc := hg.const_mul (2 * Real.pi * I) hP
  refine ⟨e, k₀, J, _, hc, fun k j hj => ?_⟩
  by_cases hk : k₀ ≤ k
  · refine thmB_coeff hV (fun q' hq' => ?_) hΔ hc.plExp' k hk j hj
    obtain rfl : q = q' := by omega
    exact hM
  · left
    simp [convCoeff, hk]

/-- **Theorem B, finite sums: formula (minjump).**  Under the geometric inclusion and the mass
bound, a finite sum `Σ c_{β,j} t^β (log t)^j` (distinct pairs `(β, j)`) belongs to `𝒱_n` if and
only if every `c_{β,j} ∈ π 𝒮_{n-1-j}`; i.e. the least such `n` is `max (1 + j + ℓ(c_{β,j}/π))`.
The implication `←` is unconditional (`thmB_converse`). -/
theorem thmB_finite_iff {n : ℕ} (hV : VarInclusion n) (hM : ∀ q, n = q + 1 → MassHyp q)
    (T : Finset (ℚ × ℕ)) (c : ℚ × ℕ → ℂ) :
    InV n (nilR T c) ↔ ∀ p ∈ T, FiltVar.piSA n p.2 (c p) := by
  refine ⟨fun h p hp => ?_, thmB_converse T c⟩
  refine piSA_of_inTwoPiI (hV _ h) hM T c p.1 one_pos ?_ p.2 hp
  simp only [sub_self]
  exact isBigO_zero _ _

/-! ## Theorem C -/

/-- The Lerch variation on the positive ray as a finite sum. -/
theorem lerch_var_eq_nilR (E : Finset (ℚ × ℕ)) (A : ℚ × ℕ → ℂ) (hE : ∀ p ∈ E, 1 ≤ p.2)
    {t : ℝ} (ht : 0 < t) :
    -(2 * Real.pi * I * lerchDens E A (t : ℂ)) =
      nilR (E.image fun p => (-p.1, p.2 - 1))
        (fun p => -(2 * Real.pi * I) * A (-p.1, p.2 + 1) / (p.2.factorial : ℂ)) t := by
  unfold nilR lerchDens
  rw [Finset.sum_image, Finset.mul_sum, ← Finset.sum_neg_distrib]
  · refine Finset.sum_congr rfl fun p hp => ?_
    have h1 : p.2 - 1 + 1 = p.2 := Nat.sub_add_cancel (hE p hp)
    simp only [neg_neg, h1]
    rw [Complex.ofReal_cpow ht.le, Complex.ofReal_log ht.le]
    push_cast
    ring
  · intro p hp p' hp' h
    simp only [Prod.mk.injEq, neg_inj] at h
    have := hE p hp
    have := hE p' hp'
    exact Prod.ext h.1 (by omega)

/-- **Theorem C, as an equivalence.**  Let `M_m = Σ_{(a,d) ∈ E} A_{a,d}/(m+a)^d` with `a ∈ ℚ_{>0}`,
`d ≥ 1`, distinct pairs, `A_{a,d} ≠ 0` arbitrary complex numbers.  Under the geometric inclusion
and the mass bound, `M` has a presentation of dimension `≤ n` iff `d + ℓ(A_{a,d}) ≤ n` for every
pair, i.e. `d ≤ n` and `A_{a,d} ∈ 𝒮_{n-d}`.  The implication `←` is unconditional
(`hasPres_lerch_sum`). -/
theorem thmC_iff {n : ℕ} (hV : VarInclusion n) (hM : ∀ q, n = q + 1 → MassHyp q)
    (E : Finset (ℚ × ℕ)) (A : ℚ × ℕ → ℂ) (hE : ∀ p ∈ E, 0 < p.1 ∧ 1 ≤ p.2)
    (hA : ∀ p ∈ E, A p ≠ 0) :
    HasPres n (fun m : ℕ => ∑ p ∈ E, A p / ((m : ℂ) + ((p.1 : ℚ) : ℂ)) ^ p.2) ↔
      ∀ p ∈ E, p.2 ≤ n ∧ A p ∈ saSpan (n - p.2) := by
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  refine ⟨fun h p hp => ?_, fun h => hasPres_lerch_sum E A fun p hp =>
    ⟨(hE p hp).1, (h p hp).1, (h p hp).2⟩⟩
  have hInV : InV n (fun t : ℝ => -(2 * Real.pi * I * lerchDens E A (t : ℂ))) :=
    ⟨_, h, varOf_lerch E A hE⟩
  have hd := (hE p hp).2
  have key := piSA_of_inTwoPiI (hV _ hInV) hM _ _ (-p.1) one_pos (by
    have : (fun r : ℝ => -(2 * Real.pi * I * lerchDens E A (r : ℂ)) -
        nilR (E.image fun p => (-p.1, p.2 - 1))
        (fun p => -(2 * Real.pi * I) * A (-p.1, p.2 + 1) / (p.2.factorial : ℂ)) r)
        =ᶠ[𝓝[>] (0 : ℝ)] fun _ => 0 := by
      filter_upwards [self_mem_nhdsWithin] with r hr
      rw [lerch_var_eq_nilR E A (fun p hp => (hE p hp).2) hr, sub_self]
    exact this.trans_isBigO (isBigO_zero _ _)) (p.2 - 1) (Finset.mem_image.2 ⟨p, hp, rfl⟩)
  simp only [neg_neg, Nat.sub_add_cancel hd] at key
  have hfac : ((p.2 - 1).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  rcases key with h0 | ⟨hlt, s, hs, hcs⟩
  · exfalso
    have h2 : (2 * (Real.pi : ℂ) * I) ≠ 0 := by simp [hpi]
    rw [div_eq_zero_iff] at h0
    rcases h0 with h0 | h0
    · rcases mul_eq_zero.1 h0 with h1 | h1
      · exact h2 (neg_eq_zero.1 h1)
      · exact hA p hp h1
    · exact hfac h0
  · refine ⟨by omega, ?_⟩
    have hAs : A p = (I / 2 * ((p.2 - 1).factorial : ℂ)) * s := by
      have : -(2 * (Real.pi : ℂ) * I) * A p = Real.pi * s * ((p.2 - 1).factorial : ℂ) := by
        rw [← hcs]; field_simp
      have h3 : -(2 * I) * A p = s * ((p.2 - 1).factorial : ℂ) := by
        apply mul_left_cancel₀ hpi; linear_combination this
      have hI : I * I = -1 := Complex.I_mul_I
      linear_combination (I / 2) * h3 + (A p) * hI
    rw [hAs, show n - p.2 = n - 1 - (p.2 - 1) by omega]
    refine qbar_mul_mem_saSpan (mul_mem (div_mem FiltVar.I_mem_Qbar ?_) (natCast_mem _ _)) hs
    exact_mod_cast natCast_mem KZ.Qbar 2

/-! ### The `ℕ∞` form -/

theorem iInf_natCast_le_iff {S : Set ℕ} (hS : ∀ a b, a ∈ S → a ≤ b → b ∈ S) (m : ℕ) :
    (⨅ n ∈ S, (n : ℕ∞)) ≤ m ↔ m ∈ S := by
  refine ⟨fun h => ?_, fun h => iInf₂_le m h⟩
  by_contra hm
  have : ((m + 1 : ℕ) : ℕ∞) ≤ ⨅ n ∈ S, (n : ℕ∞) := le_iInf₂ fun n hn => by
    have : m < n := by
      by_contra hlt
      exact hm (hS n m hn (not_lt.1 hlt))
    exact_mod_cast this
  have h2 := this.trans h
  have : m + 1 ≤ m := by exact_mod_cast h2
  omega

theorem ell_le_iff (A : ℂ) (m : ℕ) : ell A ≤ m ↔ A ∈ saSpan m :=
  iInf_natCast_le_iff (fun _ _ ha hab => saSpan_mono hab ha) m

theorem mdim_le_iff (M : ℕ → ℂ) (n : ℕ) : mdim M ≤ n ↔ HasPres n M :=
  iInf_natCast_le_iff (fun _ _ ha hab => ha.mono hab) n

theorem add_ell_le_iff (d : ℕ) (A : ℂ) (n : ℕ) :
    (d : ℕ∞) + ell A ≤ n ↔ d ≤ n ∧ A ∈ saSpan (n - d) := by
  constructor
  · intro h
    have hl : ell A ≠ ⊤ := fun ht => by rw [ht] at h; simp at h
    obtain ⟨l, hl'⟩ := ENat.ne_top_iff_exists.1 hl
    rw [← hl'] at h
    have h' : d + l ≤ n := by exact_mod_cast h
    refine ⟨by omega, (ell_le_iff A _).1 ?_⟩
    rw [← hl']
    exact_mod_cast (by omega : l ≤ n - d)
  · rintro ⟨hd, hA⟩
    have := (ell_le_iff A _).2 hA
    calc (d : ℕ∞) + ell A ≤ (d : ℕ∞) + ((n - d : ℕ) : ℕ∞) := by gcongr
      _ = ((d + (n - d) : ℕ) : ℕ∞) := by push_cast; rfl
      _ = n := by congr 1; omega

theorem enat_eq_of_forall_le_natCast_iff {x y : ℕ∞} (h : ∀ n : ℕ, x ≤ n ↔ y ≤ n) : x = y := by
  refine le_antisymm ?_ ?_
  · induction y with
    | top => exact le_top
    | coe m => exact (h m).2 le_rfl
  · induction x with
    | top => exact le_top
    | coe m => exact (h m).1 le_rfl

/-- **Theorem C.**  `mdim(M) = max_{(a,d) ∈ E} (d + ℓ(A_{a,d}))` in `ℕ∞` (the formula includes
infinite dimension), under the geometric inclusion and the mass bound in all dimensions. -/
theorem thmC (hV : ∀ n, VarInclusion n) (hM : ∀ q, MassHyp q)
    (E : Finset (ℚ × ℕ)) (A : ℚ × ℕ → ℂ) (hE : ∀ p ∈ E, 0 < p.1 ∧ 1 ≤ p.2)
    (hA : ∀ p ∈ E, A p ≠ 0) :
    mdim (fun m : ℕ => ∑ p ∈ E, A p / ((m : ℂ) + ((p.1 : ℚ) : ℂ)) ^ p.2) =
      E.sup (fun p => (p.2 : ℕ∞) + ell (A p)) := by
  refine enat_eq_of_forall_le_natCast_iff fun n => ?_
  rw [mdim_le_iff, thmC_iff (hV n) (fun q _ => hM q) E A hE hA, Finset.sup_le_iff]
  exact forall₂_congr fun p _ => (add_ell_le_iff p.2 (A p) n).symm

/-- Upper bound in Theorem C, unconditional. -/
theorem thmC_upper (E : Finset (ℚ × ℕ)) (A : ℚ × ℕ → ℂ) (hE : ∀ p ∈ E, 0 < p.1) :
    mdim (fun m : ℕ => ∑ p ∈ E, A p / ((m : ℂ) + ((p.1 : ℚ) : ℂ)) ^ p.2) ≤
      E.sup (fun p => (p.2 : ℕ∞) + ell (A p)) := by
  generalize hx : E.sup (fun p => (p.2 : ℕ∞) + ell (A p)) = x
  induction x with
  | top => exact le_top
  | coe n =>
    rw [mdim_le_iff]
    refine hasPres_lerch_sum E A fun p hp => ?_
    have : (p.2 : ℕ∞) + ell (A p) ≤ n := by
      rw [← hx]; exact Finset.le_sup (f := fun p => (p.2 : ℕ∞) + ell (A p)) hp
    exact ⟨hE p hp, (add_ell_le_iff _ _ _).1 this⟩

end SemialgMoments.ArithVar
