module

public import SemialgMoments.New.ZetaUpper
public import OAIVendor.NumberTheory.Transcendence.MixedTate.Hoffman.Series

/-!
# Upper bound for multiple zeta values: `ζ(s) ∈ 𝒦_{wt s}`

For an admissible `s = (s₁, …, s_k)` of weight `w = Σ sᵢ`, `ζ(s)` is a Kontsevich–Zagier integral
over the cube `(0,1]^w` with a rational integrand.

Conventions are those of `Hoffman.mzv`: `ζ(s) = Σ_{m₁ < ⋯ < m_k} ∏ (mᵢ+1)^{-sᵢ}`, the last
entry being `≥ 2`.  Writing `s = r.reverse ++ [a]` and `pv r N` for the partial sums over
`m < N`, one has `ζ(s) = Σ_N pv r N · (N+1)^{-a}` and `pv (b :: r) M = Σ_{N<M} pv r N (N+1)^{-b}`.

The generating series `Σ_N pv r N yᴺ` is the cube integral of `R r y`, where
`R [] y = 1/(1-y)` and `R (b :: r) y x = y/(1-y) · R r (y · x₁⋯x_b) (x_{b+1}, …)`:
expand `(N+1)^{-b} = ∫_{(0,1]^b} (∏ u)^N`, sum the geometric series, use Tonelli.
Then `ζ(s) = ∫_{(0,1]^w} R r (x₁⋯x_a) (x_{a+1}, …) dx`, a rational integrand in `w` variables.
-/

@[expose] public section
noncomputable section

namespace SemialgMoments.MZVUpper

open MeasureTheory Set ENNReal
open SemialgMoments.ZetaUpper
open OAI.NumberTheory.Transcendence.MixedTate.Hoffman
open OAI.NumberTheory.Transcendence.MixedTate.Hoffman.SeriesProof
  (partialValue partialValue_empty partial_append_diff partial_append_zero tendsto_box)

/-! ## Partial sums -/

/-- Partial sums of the series of `r.reverse` over `m < N`. -/
def pv (r : List ℕ) (N : ℕ) : ℝ := partialValue r.reverse.get N

theorem partialValue_nonneg (s : List ℕ) (N : ℕ) : 0 ≤ partialValue s.get N :=
  Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => by positivity

theorem pv_nonneg (r : List ℕ) (N : ℕ) : 0 ≤ pv r N := partialValue_nonneg _ _

theorem pv_nil (N : ℕ) : pv [] N = 1 := partialValue_empty _ _

theorem partialValue_append (s : List ℕ) (a n : ℕ) :
    partialValue (s ++ [a]).get n =
      ∑ N ∈ Finset.range n, partialValue s.get N / ((N : ℝ) + 1) ^ a := by
  induction n with
  | zero => rw [partial_append_zero]; simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih]
    have := partial_append_diff s a n
    linarith

theorem pv_cons (b : ℕ) (r : List ℕ) (M : ℕ) :
    pv (b :: r) M = ∑ N ∈ Finset.range M, pv r N / ((N : ℝ) + 1) ^ b := by
  unfold pv
  rw [show (b :: r).reverse = r.reverse ++ [b] from List.reverse_cons ..]
  exact partialValue_append _ _ _

/-- `ζ(s ++ [a]) = Σ_N pv(s) N · (N+1)^{-a}`. -/
theorem hasSum_mzv_append {s : List ℕ} {a : ℕ} (hs : Admissible (s ++ [a])) :
    HasSum (fun N : ℕ => partialValue s.get N / ((N : ℝ) + 1) ^ a) (mzv (s ++ [a])) := by
  have h1 : HasSum (mzvTerm (s ++ [a])) (mzv (s ++ [a])) := hs.hasSum.summable.hasSum
  have h2 := (show Filter.Tendsto (fun T => ∑ m ∈ T, mzvTerm (s ++ [a]) m) Filter.atTop
      (nhds (mzv (s ++ [a]))) from h1).comp (tendsto_box _)
  refine (hasSum_iff_tendsto_nat_of_nonneg
    (fun N => div_nonneg (partialValue_nonneg _ _) (by positivity)) _).mpr ?_
  refine h2.congr fun n => ?_
  rw [Function.comp_apply, ← partialValue_append]
  rfl

/-! ## Two series identities in `ℝ≥0∞` -/

theorem tsum_tail (Y : ℝ≥0∞) (N : ℕ) :
    ∑' M : ℕ, (if N < M then Y ^ M else 0) = Y ^ (N + 1) * (1 - Y)⁻¹ := by
  have hinj : Function.Injective (fun K : ℕ => K + (N + 1)) := fun a b h => by simpa using h
  rw [← hinj.tsum_eq (f := fun M => if N < M then Y ^ M else 0)]
  · simp only [show ∀ K, N < K + (N + 1) from fun K => by omega, ite_true]
    simp_rw [pow_add, ENNReal.tsum_mul_right, ENNReal.tsum_geometric, mul_comm]
  · intro M hM
    simp only [Function.mem_support, ne_eq, ite_eq_right_iff, not_forall] at hM
    obtain ⟨h, _⟩ := hM
    exact ⟨M - (N + 1), by simp only; omega⟩

theorem series_shift (c : ℕ → ℝ≥0∞) (Y : ℝ≥0∞) :
    ∑' M : ℕ, (∑ N ∈ Finset.range M, c N) * Y ^ M = Y * (1 - Y)⁻¹ * ∑' N, c N * Y ^ N := by
  have h1 : ∀ M, (∑ N ∈ Finset.range M, c N) * Y ^ M
      = ∑' N, if N < M then c N * Y ^ M else 0 := by
    intro M
    rw [tsum_eq_sum (s := Finset.range M) (fun N hN => by
      simp only [Finset.mem_range] at hN; simp [hN]), Finset.sum_mul]
    exact Finset.sum_congr rfl fun N hN => by simp [Finset.mem_range.mp hN]
  simp_rw [h1]
  rw [ENNReal.tsum_comm]
  have h2 : ∀ N, ∑' M, (if N < M then c N * Y ^ M else 0) = c N * (Y ^ (N + 1) * (1 - Y)⁻¹) := by
    intro N
    rw [← tsum_tail, ← ENNReal.tsum_mul_left]
    congr 1; funext M
    split_ifs <;> simp
  simp_rw [h2]
  rw [← ENNReal.tsum_mul_left]
  congr 1; funext N
  ring

/-! ## Splitting the cube -/

/-- The measure on `(0,1]`. -/
abbrev ν : Measure ℝ := volume.restrict (Ioc (0 : ℝ) 1)

theorem mp_split (b n : ℕ) :
    MeasurePreserving (splitEquiv b n) ((μc b).prod (μc n)) (μc (b + n)) :=
  (measurePreserving_piCongrLeft (fun _ : Fin (b + n) => ν) finSumFinEquiv).comp
    (measurePreserving_sumPiEquivProdPi_symm (fun _ : Fin b ⊕ Fin n => ν))

theorem lintegral_split {b n : ℕ} (F : (Fin (b + n) → ℝ) → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ x, F x ∂(μc (b + n)) = ∫⁻ u, ∫⁻ v, F (splitEquiv b n (u, v)) ∂(μc n) ∂(μc b) := by
  rw [← (mp_split b n).lintegral_comp_emb (splitEquiv b n).measurableEmbedding]
  exact lintegral_prod _ (hF.comp (splitEquiv b n).measurable).aemeasurable

theorem ae_mem_cube {k : ℕ} : ∀ᵐ x ∂(μc k), ∀ i, 0 < x i ∧ x i ≤ 1 := by
  rw [← restrict_cube]
  filter_upwards [ae_restrict_mem measurableSet_cube] with x hx
  simpa [mem_pi] using hx

theorem lintegral_prod_pow (b N : ℕ) :
    ∫⁻ u, ENNReal.ofReal ((∏ j, u j) ^ N) ∂(μc b) = ENNReal.ofReal ((1 / ((N : ℝ) + 1)) ^ b) := by
  rw [← integral_prod_pow (k := b) N, ofReal_integral_eq_lintegral_ofReal (integrable_prod_pow N)]
  filter_upwards [ae_mem_cube] with u hu
  exact pow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) N

/-! ## The integrand -/

/-- The product of the first `b` coordinates. -/
def blk {b n : ℕ} (x : Fin (b + n) → ℝ) : ℝ := ∏ j : Fin b, x (Fin.castAdd n j)

/-- The last `n` coordinates. -/
def rest {b n : ℕ} (x : Fin (b + n) → ℝ) : Fin n → ℝ := fun i => x (Fin.natAdd b i)

theorem blk_split {b n : ℕ} (u : Fin b → ℝ) (v : Fin n → ℝ) :
    blk (splitEquiv b n (u, v)) = ∏ j, u j := by
  simp [blk, splitEquiv_apply_castAdd]

theorem rest_split {b n : ℕ} (u : Fin b → ℝ) (v : Fin n → ℝ) :
    rest (splitEquiv b n (u, v)) = v := by
  funext i; simp [rest, splitEquiv_apply_natAdd]

/-- `R [] y = 1/(1-y)`, `R (b :: r) y x = y/(1-y) · R r (y · x₁⋯x_b) (x_{b+1}, …)`. -/
def R : (r : List ℕ) → ℝ → (Fin r.sum → ℝ) → ℝ
  | [], y, _ => 1 / (1 - y)
  | b :: r, y, x => y / (1 - y) * R r (y * blk (b := b) (n := r.sum) x) (rest (b := b) x)

theorem R_cons (b : ℕ) (r : List ℕ) (y : ℝ) (x : Fin (b + r.sum) → ℝ) :
    R (b :: r) y x = y / (1 - y) * R r (y * blk x) (rest x) := rfl

theorem measurable_R : ∀ r : List ℕ, Measurable (fun p : ℝ × (Fin r.sum → ℝ) => R r p.1 p.2)
  | [] => by simp only [R]; fun_prop
  | b :: r => by
      have ih := measurable_R r
      have hb : Measurable (fun p : ℝ × (Fin (b + r.sum) → ℝ) =>
          (p.1 * blk (b := b) (n := r.sum) p.2, rest (b := b) p.2)) := by
        unfold blk rest; fun_prop
      have h1 : Measurable fun p : ℝ × (Fin (b + r.sum) → ℝ) => p.1 / (1 - p.1) := by fun_prop
      exact h1.mul (ih.comp hb)

theorem measurable_R_at (r : List ℕ) (y : ℝ) : Measurable (R r y) :=
  (measurable_R r).comp (measurable_const.prodMk measurable_id)

theorem R_nonneg : ∀ (r : List ℕ) {y : ℝ} (x : Fin r.sum → ℝ), 0 ≤ y → y ≤ 1 →
    (∀ i, 0 ≤ x i ∧ x i ≤ 1) → 0 ≤ R r y x
  | [], y, _, _, h1, _ => div_nonneg zero_le_one (by linarith)
  | b :: r, y, x, h0, h1, hx => by
      rw [R_cons b r y x]
      have hp0 : 0 ≤ blk (b := b) (n := r.sum) x := Finset.prod_nonneg fun i _ => (hx _).1
      have hp1 : blk (b := b) (n := r.sum) x ≤ 1 :=
        Finset.prod_le_one₀ (fun i _ => (hx _).1) (fun i _ => (hx _).2)
      exact mul_nonneg (div_nonneg h0 (by linarith))
        (R_nonneg r _ (mul_nonneg h0 hp0) (by nlinarith) fun i => hx _)

theorem ofReal_div_one_sub {y : ℝ} (h0 : 0 ≤ y) (h1 : y < 1) :
    ENNReal.ofReal (y / (1 - y)) = ENNReal.ofReal y * (1 - ENNReal.ofReal y)⁻¹ := by
  rw [ENNReal.ofReal_div_of_pos (by linarith), div_eq_mul_inv, ENNReal.ofReal_sub _ h0,
    ENNReal.ofReal_one]

/-- **Generating series.**  `∫_{(0,1]^{Σ r}} R r y = Σ_N pv r N · yᴺ` for `0 ≤ y < 1`. -/
theorem lintegral_R : ∀ (r : List ℕ) {y : ℝ}, 0 ≤ y → y < 1 →
    ∫⁻ x, ENNReal.ofReal (R r y x) ∂(μc r.sum)
      = ∑' N, ENNReal.ofReal (pv r N) * ENNReal.ofReal y ^ N
  | [], y, h0, h1 => by
      have hμ : (μc ([] : List ℕ).sum) Set.univ = 1 := by rw [Measure.pi_univ]; simp
      simp only [R, pv_nil, ENNReal.ofReal_one, one_mul, ENNReal.tsum_geometric, lintegral_const,
        hμ, mul_one]
      rw [one_div, ENNReal.ofReal_inv_of_pos (by linarith), ENNReal.ofReal_sub _ h0,
        ENNReal.ofReal_one]
  | b :: r, y, h0, h1 => by
      have hmeas : ∀ z : ℝ, Measurable fun v => ENNReal.ofReal (R r z v) :=
        fun z => ENNReal.measurable_ofReal.comp (measurable_R_at r z)
      calc ∫⁻ x, ENNReal.ofReal (R (b :: r) y x) ∂(μc (b :: r).sum)
          = ∫⁻ u, ∫⁻ v, ENNReal.ofReal (R (b :: r) y (splitEquiv b r.sum (u, v)))
              ∂(μc r.sum) ∂(μc b) :=
            lintegral_split (b := b) (n := r.sum) _
              (ENNReal.measurable_ofReal.comp (measurable_R_at (b :: r) y))
        _ = ∫⁻ u, ENNReal.ofReal (y / (1 - y)) *
              ∫⁻ v, ENNReal.ofReal (R r (y * ∏ j, u j) v) ∂(μc r.sum) ∂(μc b) := by
            congr 1; funext u
            rw [← lintegral_const_mul _ (hmeas _)]
            congr 1; funext v
            rw [R_cons, blk_split, rest_split, ENNReal.ofReal_mul (div_nonneg h0 (by linarith))]
        _ = ENNReal.ofReal (y / (1 - y)) * ∫⁻ u, ∑' N, ENNReal.ofReal (pv r N) *
              ENNReal.ofReal y ^ N * ENNReal.ofReal ((∏ j, u j) ^ N) ∂(μc b) := by
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
            congr 1
            refine lintegral_congr_ae ?_
            filter_upwards [ae_mem_cube] with u hu
            have hp0 : 0 ≤ ∏ j, u j := Finset.prod_nonneg fun i _ => (hu i).1.le
            have hp1 : ∏ j, u j ≤ 1 :=
              Finset.prod_le_one₀ (fun i _ => (hu i).1.le) (fun i _ => (hu i).2)
            rw [lintegral_R r (mul_nonneg h0 hp0)
              (lt_of_le_of_lt (mul_le_of_le_one_right h0 hp1) h1)]
            congr 1; funext N
            rw [ENNReal.ofReal_mul h0, mul_pow, ENNReal.ofReal_pow hp0, mul_assoc]
        _ = ENNReal.ofReal (y / (1 - y)) * ∑' N,
              ENNReal.ofReal (pv r N / ((N : ℝ) + 1) ^ b) * ENNReal.ofReal y ^ N := by
            congr 1
            rw [lintegral_tsum fun N => (Measurable.aemeasurable (by fun_prop))]
            congr 1; funext N
            rw [lintegral_const_mul _ (by fun_prop), lintegral_prod_pow,
              div_eq_mul_one_div _ (((N : ℝ) + 1) ^ b), ← one_div_pow,
              ENNReal.ofReal_mul (pv_nonneg r N)]
            ring
        _ = ∑' M, ENNReal.ofReal (pv (b :: r) M) * ENNReal.ofReal y ^ M := by
            rw [ofReal_div_one_sub h0 h1, ← series_shift]
            congr 1; funext M
            rw [pv_cons, ENNReal.ofReal_sum_of_nonneg
              (fun N _ => div_nonneg (pv_nonneg r N) (by positivity))]

/-! ## The value -/

/-- The integrand for `ζ(r.reverse ++ [a])` on `(0,1]^{a + Σ r}`. -/
def T (r : List ℕ) (a : ℕ) (x : Fin (a + r.sum) → ℝ) : ℝ := R r (blk x) (rest x)

theorem measurable_T (r : List ℕ) (a : ℕ) : Measurable (T r a) := by
  have hb : Measurable (fun x : Fin (a + r.sum) → ℝ => (blk (b := a) x, rest (b := a) x)) := by
    unfold blk rest; fun_prop
  exact (measurable_R r).comp hb

theorem lintegral_T (r : List ℕ) {a : ℕ} (ha : 1 ≤ a) :
    ∫⁻ x, ENNReal.ofReal (T r a x) ∂(μc (a + r.sum))
      = ∑' N, ENNReal.ofReal (pv r N / ((N : ℝ) + 1) ^ a) := by
  calc ∫⁻ x, ENNReal.ofReal (T r a x) ∂(μc (a + r.sum))
      = ∫⁻ u, ∫⁻ v, ENNReal.ofReal (T r a (splitEquiv a r.sum (u, v))) ∂(μc r.sum) ∂(μc a) :=
        lintegral_split _ (ENNReal.measurable_ofReal.comp (measurable_T r a))
    _ = ∫⁻ u, ∑' N, ENNReal.ofReal (pv r N) * ENNReal.ofReal ((∏ j, u j) ^ N) ∂(μc a) := by
        refine lintegral_congr_ae ?_
        filter_upwards [ae_prod_mem ha] with u hu
        simp only [T, blk_split, rest_split]
        rw [lintegral_R r hu.1 hu.2]
        congr 1; funext N
        rw [ENNReal.ofReal_pow hu.1]
    _ = ∑' N, ENNReal.ofReal (pv r N / ((N : ℝ) + 1) ^ a) := by
        rw [lintegral_tsum fun N => (Measurable.aemeasurable (by fun_prop))]
        congr 1; funext N
        rw [lintegral_const_mul _ (by fun_prop), lintegral_prod_pow,
          div_eq_mul_one_div _ (((N : ℝ) + 1) ^ a), ← one_div_pow,
          ENNReal.ofReal_mul (pv_nonneg r N)]

theorem T_nonneg (r : List ℕ) (a : ℕ) : 0 ≤ᵐ[μc (a + r.sum)] T r a := by
  filter_upwards [ae_mem_cube] with x hx
  exact R_nonneg r _ (Finset.prod_nonneg fun i _ => (hx _).1.le)
    (Finset.prod_le_one₀ (fun i _ => (hx _).1.le) (fun i _ => (hx _).2))
    (fun i => ⟨(hx _).1.le, (hx _).2⟩)

/-- **The cube integral.**  `ζ(r.reverse ++ [a]) = ∫_{(0,1]^{a + Σ r}} T r a`, absolutely
convergent. -/
theorem integrable_and_integral_T {r : List ℕ} {a : ℕ} (hs : Admissible (r.reverse ++ [a])) :
    Integrable (T r a) (μc (a + r.sum)) ∧
      ∫ x, T r a x ∂(μc (a + r.sum)) = mzv (r.reverse ++ [a]) := by
  have ha : 2 ≤ a := hs.2 a (by simp)
  have hS := hasSum_mzv_append hs
  have hlin : ∫⁻ x, ENNReal.ofReal (T r a x) ∂(μc (a + r.sum))
      = ENNReal.ofReal (mzv (r.reverse ++ [a])) := by
    rw [lintegral_T r (by omega), ← hS.tsum_eq,
      ENNReal.ofReal_tsum_of_nonneg
        (f := fun N : ℕ => partialValue r.reverse.get N / ((N : ℝ) + 1) ^ a)
        (fun N => div_nonneg (partialValue_nonneg _ N) (by positivity)) hS.summable]
    rfl
  have hint : Integrable (T r a) (μc (a + r.sum)) :=
    ⟨(measurable_T r a).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (T_nonneg r a)).mpr (by rw [hlin]; exact ENNReal.ofReal_lt_top)⟩
  refine ⟨hint, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (T_nonneg r a) (measurable_T r a).aestronglyMeasurable,
    hlin, ENNReal.toReal_ofReal hs.mzv_pos.le]

/-! ## The rational integrand -/

open Problem26.KZ (RealAlg ev Domain)
open MvPolynomial (rename aeval X)

/-- Reindexing for the recursion. -/
def ρ (σ : Type) (b n : ℕ) : (σ ⊕ Fin b) ⊕ Fin n → σ ⊕ Fin (b + n)
  | .inl (.inl i) => .inl i
  | .inl (.inr j) => .inr (Fin.castAdd n j)
  | .inr i => .inr (Fin.natAdd b i)

/-- The multiplier passed down the recursion. -/
def mult {σ : Type} (b : ℕ) (m : MvPolynomial σ RealAlg) : MvPolynomial (σ ⊕ Fin b) RealAlg :=
  rename Sum.inl m * ∏ j : Fin b, X (Sum.inr j)

/-- Numerator of `R r m`, with `m` a polynomial in outer variables `σ`. -/
def num : (r : List ℕ) → {σ : Type} → MvPolynomial σ RealAlg →
    MvPolynomial (σ ⊕ Fin r.sum) RealAlg
  | [], _, _ => 1
  | b :: r, σ, m => rename Sum.inl m *
      rename (ρ σ b r.sum) (num r (mult b m))

/-- Denominator of `R r m`. -/
def den : (r : List ℕ) → {σ : Type} → MvPolynomial σ RealAlg →
    MvPolynomial (σ ⊕ Fin r.sum) RealAlg
  | [], _, m => 1 - rename Sum.inl m
  | b :: r, σ, m => (1 - rename Sum.inl m) *
      rename (ρ σ b r.sum) (den r (mult b m))

theorem elim_comp_ρ {σ : Type} {b n : ℕ} (z : σ → ℝ) (x : Fin (b + n) → ℝ) :
    Sum.elim z x ∘ ρ σ b n = Sum.elim (Sum.elim z (fun j => x (Fin.castAdd n j))) (rest x) := by
  funext i; rcases i with (i | j) | i <;> rfl

theorem aeval_mult {σ : Type} {b : ℕ} (m : MvPolynomial σ RealAlg) (z : σ → ℝ) (w : Fin b → ℝ) :
    aeval (Sum.elim z w) (mult b m) = aeval z m * ∏ j, w j := by
  simp [mult, MvPolynomial.aeval_rename, map_prod, Function.comp_def]

theorem aeval_num_nil {σ : Type} (m : MvPolynomial σ RealAlg) (z : σ → ℝ)
    (x : Fin ([] : List ℕ).sum → ℝ) : aeval (Sum.elim z x) (num [] m) = 1 := map_one _

theorem aeval_den_nil {σ : Type} (m : MvPolynomial σ RealAlg) (z : σ → ℝ)
    (x : Fin ([] : List ℕ).sum → ℝ) : aeval (Sum.elim z x) (den [] m) = 1 - aeval z m := by
  show aeval (Sum.elim z x) (1 - rename Sum.inl m) = _
  rw [map_sub, map_one, MvPolynomial.aeval_rename, Sum.elim_comp_inl]

theorem aeval_num_cons {σ : Type} (b : ℕ) (r : List ℕ) (m : MvPolynomial σ RealAlg) (z : σ → ℝ)
    (x : Fin (b + r.sum) → ℝ) :
    aeval (Sum.elim z x) (num (b :: r) m)
      = aeval z m * aeval (Sum.elim (Sum.elim z (fun j => x (Fin.castAdd r.sum j))) (rest x))
          (num r (mult b m)) := by
  show aeval (Sum.elim z x) (rename Sum.inl m * rename (ρ σ b r.sum) (num r (mult b m))) = _
  rw [map_mul, MvPolynomial.aeval_rename, MvPolynomial.aeval_rename, Sum.elim_comp_inl,
    elim_comp_ρ]

theorem aeval_den_cons {σ : Type} (b : ℕ) (r : List ℕ) (m : MvPolynomial σ RealAlg) (z : σ → ℝ)
    (x : Fin (b + r.sum) → ℝ) :
    aeval (Sum.elim z x) (den (b :: r) m)
      = (1 - aeval z m) * aeval (Sum.elim (Sum.elim z (fun j => x (Fin.castAdd r.sum j))) (rest x))
          (den r (mult b m)) := by
  show aeval (Sum.elim z x) ((1 - rename Sum.inl m) * rename (ρ σ b r.sum) (den r (mult b m))) = _
  rw [map_mul, map_sub, map_one, MvPolynomial.aeval_rename, MvPolynomial.aeval_rename,
    Sum.elim_comp_inl, elim_comp_ρ]

theorem eval_num_div_den : ∀ (r : List ℕ) {σ : Type} (m : MvPolynomial σ RealAlg) (z : σ → ℝ)
    (x : Fin r.sum → ℝ),
    aeval (Sum.elim z x) (num r m) / aeval (Sum.elim z x) (den r m) = R r (aeval z m) x
  | [], σ, m, z, x => by
      rw [aeval_num_nil, aeval_den_nil]; rfl
  | b :: r, σ, m, z, x => by
      have key : ∀ x' : Fin (b + r.sum) → ℝ,
          aeval (Sum.elim z x') (num (b :: r) m) / aeval (Sum.elim z x') (den (b :: r) m)
            = R (b :: r) (aeval z m) x' := by
        intro x'
        rw [aeval_num_cons, aeval_den_cons, mul_div_mul_comm, eval_num_div_den r, aeval_mult,
          R_cons b r _ x']
        rfl
      exact key x

theorem eval_den_zero : ∀ (r : List ℕ) {σ : Type} (m : MvPolynomial σ RealAlg) (z : σ → ℝ),
    aeval z m = 0 → aeval (Sum.elim z (0 : Fin r.sum → ℝ)) (den r m) = 1
  | [], σ, m, z, h => by rw [aeval_den_nil, h, sub_zero]
  | b :: r, σ, m, z, h => by
      have key : aeval (Sum.elim z (0 : Fin (b + r.sum) → ℝ)) (den (b :: r) m) = 1 := by
        rw [aeval_den_cons, h, sub_zero, one_mul]
        exact eval_den_zero r _ _ (by rw [aeval_mult, h, zero_mul])
      exact key

theorem ev_eq_aeval {n : ℕ} (P : MvPolynomial (Fin n) RealAlg) (x : Fin n → ℝ) :
    ev P x = aeval x P := by
  simp [ev, MvPolynomial.eval_map, MvPolynomial.aeval_def]

/-- The numerator on `ℝ^{a + Σ r}`. -/
def Ptop (r : List ℕ) (a : ℕ) : MvPolynomial (Fin (a + r.sum)) RealAlg :=
  rename finSumFinEquiv (num r (σ := Fin a) (∏ j, X j))

/-- The denominator on `ℝ^{a + Σ r}`. -/
def Qtop (r : List ℕ) (a : ℕ) : MvPolynomial (Fin (a + r.sum)) RealAlg :=
  rename finSumFinEquiv (den r (σ := Fin a) (∏ j, X j))

theorem comp_finSumFinEquiv {a n : ℕ} (x : Fin (a + n) → ℝ) :
    x ∘ finSumFinEquiv = Sum.elim (fun j => x (Fin.castAdd n j)) (rest x) := by
  funext i; rcases i with j | i <;> simp [rest]

theorem ev_top (r : List ℕ) (a : ℕ) (x : Fin (a + r.sum) → ℝ) :
    ev (Ptop r a) x / ev (Qtop r a) x = T r a x := by
  rw [ev_eq_aeval, ev_eq_aeval, Ptop, Qtop, MvPolynomial.aeval_rename,
    MvPolynomial.aeval_rename, comp_finSumFinEquiv, eval_num_div_den, T]
  congr 1
  simp [map_prod, blk]

theorem Qtop_ne_zero (r : List ℕ) {a : ℕ} (ha : 1 ≤ a) : Qtop r a ≠ 0 := by
  intro h
  have := congrArg (aeval (0 : Fin (a + r.sum) → ℝ)) h
  rw [Qtop, MvPolynomial.aeval_rename, map_zero] at this
  have h0 : (0 : Fin (a + r.sum) → ℝ) ∘ finSumFinEquiv
      = Sum.elim (0 : Fin a → ℝ) (0 : Fin r.sum → ℝ) := by
    funext i; rcases i with j | i <;> rfl
  rw [h0, eval_den_zero r _ _ (by
    simp only [map_prod, MvPolynomial.aeval_X, Pi.zero_apply]
    exact Finset.prod_eq_zero (Finset.mem_univ ⟨0, ha⟩) rfl)] at this
  exact one_ne_zero this

/-- **`ζ(r.reverse ++ [a])` is a KZ integral in `a + Σ r` variables.** -/
theorem isKZRealIn_mzv {r : List ℕ} {a : ℕ} (hs : Admissible (r.reverse ++ [a])) :
    IsKZRealIn (a + r.sum) (mzv (r.reverse ++ [a])) := by
  have ha : 2 ≤ a := hs.2 a (by simp)
  obtain ⟨hint, hval⟩ := integrable_and_integral_T hs
  have hfun : (fun x => ev (Ptop r a) x / ev (Qtop r a) x) = T r a := funext (ev_top r a)
  refine ⟨[clause (a + r.sum)], Ptop r a, Qtop r a, Qtop_ne_zero r (by omega), ?_, ?_⟩
  · rw [hfun, domain_eq, IntegrableOn, restrict_cube]; exact hint
  · rw [hfun, domain_eq, restrict_cube]; exact hval

/-- **`ζ(s) ∈ 𝒦_{wt s}`** for every non-empty admissible `s`. -/
theorem mzv_mem_kzSpan {s : List ℕ} (hs : Admissible s) (hne : s ≠ []) :
    (mzv s : ℂ) ∈ kzSpan s.sum := by
  obtain ⟨s', a, rfl⟩ : ∃ s' a, s = s' ++ [a] := by
    rcases List.eq_nil_or_concat s with h | ⟨s', a, h⟩
    · exact (hne h).elim
    · exact ⟨s', a, by simpa using h⟩
  have hs' : Admissible (s'.reverse.reverse ++ [a]) := by rwa [List.reverse_reverse]
  have h := isKZRealIn_mzv hs'
  rw [List.reverse_reverse] at h
  refine Submodule.subset_span ⟨_, ⟨a + s'.reverse.sum, le_of_eq ?_, h⟩, rfl⟩
  simp [List.sum_reverse, add_comm]

/-- **`ζ(s) ∈ 𝒮_{wt s}`.** -/
theorem mzv_mem_saSpan {s : List ℕ} (hs : Admissible s) (hne : s ≠ []) :
    (mzv s : ℂ) ∈ saSpan s.sum :=
  kzSpan_le_saSpan _ (mzv_mem_kzSpan hs hne)

end SemialgMoments.MZVUpper
