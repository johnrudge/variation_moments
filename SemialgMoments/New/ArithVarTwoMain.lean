module

public import SemialgMoments.New.ArithVarTwoSA
public import SemialgMoments.New.ArithVarTwoPer
public import SemialgMoments.New.ArithVarTwoPL
public import SemialgMoments.New.ArithVarTwoShear

/-!
# Auxiliary lemmas for the transport lemma
-/

@[expose] public section
noncomputable section

open Filter Topology Set Polynomial MeasureTheory unitInterval Problem26
open OAI.NumberTheory.Transcendence

namespace SemialgMoments.ArithVar.Two

open SemialgMoments.OneVar SemialgMoments.Monodromy SemialgMoments.ArithVar.Incl

theorem gauss_mem_qbar (a b : ℚ) : ((a : ℂ) + (b : ℂ) * Complex.I) ∈ KZ.Qbar := by
  have hI : Complex.I ∈ KZ.Qbar := mem_algebraicClosure_iff.2 (Complex.isIntegral_I ℚ).isAlgebraic
  have ha : (a : ℂ) ∈ KZ.Qbar := by
    have : (a : ℂ) = algebraMap ℚ ℂ a := by simp
    rw [this]; exact KZ.Qbar.algebraMap_mem _
  have hb : (b : ℂ) ∈ KZ.Qbar := by
    have : (b : ℂ) = algebraMap ℚ ℂ b := by simp
    rw [this]; exact KZ.Qbar.algebraMap_mem _
  exact KZ.Qbar.add_mem ha (KZ.Qbar.mul_mem hb hI)

theorem eventually_Ioo_of_nhdsGT {p : ℝ → Prop} (h : ∀ᶠ r in 𝓝[>] (0 : ℝ), p r) :
    ∃ ε > 0, ∀ r ∈ Ioo 0 ε, p r := by
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 h
  exact ⟨u, hu, fun r hr => hsub hr⟩

/-- Concatenation of two homotopies. -/
theorem concat_homotopy (A B : I × I → ℂ) (hA : Continuous A) (hB : Continuous B)
    (hAB : ∀ t, A (1, t) = B (0, t)) :
    ∃ HH : I × I → ℂ, Continuous HH ∧ (∀ t, HH (0, t) = A (0, t)) ∧ (∀ t, HH (1, t) = B (1, t)) ∧
      ∀ s t, (∃ s', HH (s, t) = A (s', t)) ∨ (∃ s', HH (s, t) = B (s', t)) := by
  set pr : ℝ → I := projIcc 0 1 zero_le_one
  have hpr : Continuous pr := continuous_projIcc
  refine ⟨fun q => if (q.1 : ℝ) ≤ 1 / 2 then A (pr (2 * q.1), q.2) else B (pr (2 * q.1 - 1), q.2),
    ?_, fun t => ?_, fun t => ?_, fun s t => ?_⟩
  · refine Continuous.if_le ?_ ?_ (continuous_subtype_val.comp continuous_fst) continuous_const ?_
    · exact (hA.comp ((hpr.comp (continuous_const.mul
        (continuous_subtype_val.comp continuous_fst))).prodMk continuous_snd))
    · exact (hB.comp ((hpr.comp ((continuous_const.mul
        (continuous_subtype_val.comp continuous_fst)).sub continuous_const)).prodMk
        continuous_snd))
    · intro q hq
      rw [hq]
      have e1 : pr (2 * (1 / 2)) = 1 := by
        simp only [pr]; rw [show (2 : ℝ) * (1 / 2) = 1 by norm_num]; exact projIcc_right _
      have e2 : pr (2 * (1 / 2) - 1) = 0 := by
        simp only [pr]; rw [show (2 : ℝ) * (1 / 2) - 1 = 0 by norm_num]; exact projIcc_left _
      rw [e1, e2, hAB]
  · simp only [Icc.coe_zero, show (0 : ℝ) ≤ 1 / 2 by norm_num, ite_true, mul_zero]
    simp only [pr, projIcc_left]; rfl
  · simp only [Icc.coe_one, show ¬ (1 : ℝ) ≤ 1 / 2 by norm_num, ite_false]
    simp only [pr, show (2 : ℝ) * 1 - 1 = 1 by norm_num, projIcc_right]; rfl
  · by_cases h : (s : ℝ) ≤ 1 / 2
    · exact Or.inl ⟨pr (2 * s), by simp only [h, ite_true]⟩
    · exact Or.inr ⟨pr (2 * s - 1), by simp only [h, ite_false]⟩

theorem mem_Ioo_of_interp {a b ε u : ℝ} (ha : a ∈ Ioo 0 ε) (hb : b ∈ Ioo 0 ε) (h0 : 0 ≤ u)
    (h1 : u ≤ 1) : a + u * (b - a) ∈ Ioo 0 ε := by
  obtain ⟨ha0, ha1⟩ := ha
  obtain ⟨hb0, hb1⟩ := hb
  have e : a + u * (b - a) = (1 - u) * a + u * b := by ring
  rw [e]
  have h1' : 0 ≤ 1 - u := by linarith
  constructor
  · rcases eq_or_lt_of_le h0 with h | h
    · rw [← h]; linarith
    · nlinarith [mul_nonneg h1' ha0.le, mul_pos h hb0]
  · rcases eq_or_lt_of_le h0 with h | h
    · rw [← h]; linarith
    · nlinarith [mul_le_mul_of_nonneg_left ha1.le h1', mul_lt_mul_of_pos_left hb1 h]

end SemialgMoments.ArithVar.Two
