module

public import SemialgMoments.Families.ThmCMero1
public import SemialgMoments.New.ThmCDens

/-!
# Theorem C, step 2: meromorphic continuation of a truncated Mellin transform

Let `P` be integrable on `(0, ε]`, `0 < ε ≤ 1`, with an asymptotic expansion
`PLExp' P e k₀ J c` at `0+`. The Mellin transform of `1_{(0,ε]} P` continues to a meromorphic
function `F` on `ℂ`. It is analytic away from the points `-k/e`, `k ≥ k₀`, `k > -e`, and at
`-k/e` its principal part is `Σ_{j ≤ J} c_{k,j} (-1)^j j!/(s + k/e)^{j+1}`.

The continuation is glued from the half-plane continuations
`F_K = Σ_{k₀ ≤ k < K, j ≤ J} c_{k,j} termT(k/e, j) + mellin(1_{(0,ε]} (P - partial sum))`.
Integrability of `P` forces `c_{k,j} = 0` for `k ≤ -e` (`vanish_low`), by comparing with the
bound `|mellin| ≤ ∫|P|` on `Re s ≥ 1`.
-/

open MeasureTheory Set Filter Topology Asymptotics Complex
open SemialgMoments.ArithVar

@[expose] public section
noncomputable section

namespace SemialgMoments.ThmCMero

/-- `t^{k/e} (log t)^j` with complex powers. -/
def termF (e : ℕ) (k : ℤ) (j : ℕ) (t : ℝ) : ℂ := (t : ℂ) ^ ((k : ℂ) / (e : ℂ)) * logPow j t

theorem plPartial_eq {e : ℕ} {k₀ K : ℤ} {J : ℕ} {c : ℤ → ℕ → ℂ} {t : ℝ} (ht : 0 < t) :
    plPartial e k₀ K J c t =
      ∑ k ∈ Finset.Ico k₀ K, ∑ j ∈ Finset.range (J + 1), c k j * termF e k j t := by
  unfold plPartial termF logPow
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.ofReal_cpow ht.le]
  push_cast
  ring

theorem continuousOn_plPartial (e : ℕ) (k₀ K : ℤ) (J : ℕ) (c : ℤ → ℕ → ℂ) :
    ContinuousOn (plPartial e k₀ K J c) (Ioi 0) := by
  unfold plPartial
  refine continuousOn_finsetSum _ fun k _ => continuousOn_finsetSum _ fun j _ => ?_
  intro t ht
  have ht0 : t ≠ 0 := ne_of_gt ht
  refine ContinuousAt.continuousWithinAt ((continuousAt_const.mul ?_).mul ?_)
  · exact continuous_ofReal.continuousAt.comp (Real.continuousAt_rpow_const _ _ (Or.inl ht0))
  · exact (continuous_ofReal.continuousAt.comp (Real.continuousAt_log ht0)).pow _

section Cont

variable {P : ℝ → ℂ} {ε : ℝ} {e : ℕ} {k₀ : ℤ} {J : ℕ} {c : ℤ → ℕ → ℂ}

/-- The remainder after the terms with `k < K`, cut off at `ε`. -/
def remF (P : ℝ → ℂ) (ε : ℝ) (e : ℕ) (k₀ K : ℤ) (J : ℕ) (c : ℤ → ℕ → ℂ) : ℝ → ℂ :=
  indicator (Ioc 0 ε) fun t => P t - plPartial e k₀ K J c t

/-- The half-plane continuation `F_K`. -/
def FK (P : ℝ → ℂ) (ε : ℝ) (e : ℕ) (k₀ K : ℤ) (J : ℕ) (c : ℤ → ℕ → ℂ) (s : ℂ) : ℂ :=
  (∑ k ∈ Finset.Ico k₀ K, ∑ j ∈ Finset.range (J + 1),
      c k j * termT ε ((k : ℂ) / (e : ℂ)) j s) + mellin (remF P ε e k₀ K J c) s

theorem locInt_remF (hPi : IntegrableOn P (Ioc 0 ε)) (K : ℤ) :
    LocallyIntegrableOn (remF P ε e k₀ K J c) (Ioi 0) := by
  have h1 : LocallyIntegrableOn (indicator (Ioc 0 ε) P) (Ioi 0) :=
    ((integrable_indicator_iff measurableSet_Ioc).2 hPi).locallyIntegrable.locallyIntegrableOn _
  have h2 := locallyIntegrableOn_indicator (continuousOn_plPartial e k₀ K J c)
    (S := Ioc 0 ε) measurableSet_Ioc
  have : remF P ε e k₀ K J c = fun t => indicator (Ioc 0 ε) P t -
      indicator (Ioc 0 ε) (plPartial e k₀ K J c) t := by
    funext t; by_cases ht : t ∈ Ioc 0 ε <;> simp [remF, ht]
  rw [this]
  exact h1.sub h2

theorem remF_bot (hε : 0 < ε) (hP : PLExp' P e k₀ J c) (K : ℤ) :
    remF P ε e k₀ K J c =O[𝓝[>] 0] (· ^ (-(-(((K : ℝ) - 1 / 2) / (e : ℝ))))) := by
  simp only [neg_neg]
  refine (hP.asymp K).congr' ?_ EventuallyEq.rfl
  filter_upwards [Ioo_mem_nhdsGT hε] with t ht
  simp [remF, indicator_of_mem (show t ∈ Ioc 0 ε from ⟨ht.1, ht.2.le⟩)]

theorem remF_top (K : ℤ) (a : ℝ) : remF P ε e k₀ K J c =O[atTop] (· ^ (-a)) :=
  isBigO_atTop_of_eventually_zero (indicator_Ioc_eventually_zero ε _) a

theorem mellinConvergent_remF (hε : 0 < ε) (hPi : IntegrableOn P (Ioc 0 ε))
    (hP : PLExp' P e k₀ J c) (K : ℤ) {s : ℂ} (hs : -(((K : ℝ) - 1 / 2) / (e : ℝ)) < s.re) :
    MellinConvergent (remF P ε e k₀ K J c) s :=
  mellinConvergent_of_isBigO_rpow (a := s.re + 1) (locInt_remF hPi K) (remF_top K _)
    (by linarith) (remF_bot hε hP K) hs

theorem differentiableAt_remF (hε : 0 < ε) (hPi : IntegrableOn P (Ioc 0 ε))
    (hP : PLExp' P e k₀ J c) (K : ℤ) {s : ℂ} (hs : -(((K : ℝ) - 1 / 2) / (e : ℝ)) < s.re) :
    DifferentiableAt ℂ (mellin (remF P ε e k₀ K J c)) s :=
  mellin_differentiableAt_of_isBigO_rpow (a := s.re + 1) (locInt_remF hPi K) (remF_top K _)
    (by linarith) (remF_bot hε hP K) hs

theorem hasMellin_finset_sum {ι : Type*} (S : Finset ι) (f : ι → ℝ → ℂ) (m : ι → ℂ) {s : ℂ}
    (h : ∀ i ∈ S, HasMellin (f i) s (m i)) :
    HasMellin (fun t => ∑ i ∈ S, f i t) s (∑ i ∈ S, m i) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨?_, by simp [mellin]⟩
    simp [MellinConvergent]
  | insert a S ha ih =>
    have hS := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    have hA := h a (Finset.mem_insert_self a S)
    have := hasMellin_add hA.1 hS.1
    simp only [Finset.sum_insert ha]
    exact ⟨this.1, by rw [this.2, hA.2, hS.2]⟩

/-- The Mellin transform of a finite combination of terms. -/
theorem hasMellin_terms (hε : 0 < ε) (hε1 : ε ≤ 1) (K K' : ℤ) {s : ℂ}
    (hs : ∀ k : ℤ, K ≤ k → 0 < s.re + (k : ℝ) / (e : ℝ)) :
    HasMellin (indicator (Ioc 0 ε) fun t => ∑ k ∈ Finset.Ico K K', ∑ j ∈ Finset.range (J + 1),
        c k j * termF e k j t) s
      (∑ k ∈ Finset.Ico K K', ∑ j ∈ Finset.range (J + 1),
        c k j * termT ε ((k : ℂ) / (e : ℂ)) j s) := by
  have hfun : (indicator (Ioc 0 ε) fun t => ∑ k ∈ Finset.Ico K K', ∑ j ∈ Finset.range (J + 1),
      c k j * termF e k j t) = fun t => ∑ k ∈ Finset.Ico K K', ∑ j ∈ Finset.range (J + 1),
        c k j • indicator (Ioc 0 ε) (termF e k j) t := by
    funext t
    by_cases ht : t ∈ Ioc 0 ε <;> simp [ht]
  rw [hfun]
  refine hasMellin_finset_sum _ _ _ fun k hk => hasMellin_finset_sum _ _ _ fun j _ => ?_
  have hk' : K ≤ k := (Finset.mem_Ico.1 hk).1
  have hre : 0 < (s + (k : ℂ) / (e : ℂ)).re := by
    have : ((k : ℂ) / (e : ℂ)).re = (k : ℝ) / (e : ℝ) := by
      rw [show (k : ℂ) / (e : ℂ) = (((k : ℝ) / (e : ℝ) : ℝ) : ℂ) by push_cast; rfl, ofReal_re]
    rw [add_re, this]; exact hs k hk'
  have h : HasMellin (indicator (Ioc 0 ε) (termF e k j)) s _ :=
    hasMellin_term hε hε1 ((k : ℂ) / (e : ℂ)) j hre
  have h2 := hasMellin_const_smul h.1 (c k j)
  exact ⟨h2.1, by rw [h2.2, h.2, smul_eq_mul]⟩

/-- Moving terms between the remainder and the explicit part. -/
theorem remF_split {K K' : ℤ} (hk : k₀ ≤ K) (hKK : K ≤ K') :
    remF P ε e k₀ K J c = fun t => remF P ε e k₀ K' J c t + indicator (Ioc 0 ε) (fun t =>
      ∑ k ∈ Finset.Ico K K', ∑ j ∈ Finset.range (J + 1), c k j * termF e k j t) t := by
  funext t
  by_cases ht : t ∈ Ioc 0 ε
  · simp only [remF, indicator_of_mem ht]
    rw [plPartial_eq ht.1, plPartial_eq ht.1, ← Finset.Ico_union_Ico_eq_Ico hk hKK,
      Finset.sum_union (Finset.Ico_disjoint_Ico_consecutive _ _ _)]
    ring
  · rw [remF, remF, indicator_of_notMem ht, indicator_of_notMem ht, indicator_of_notMem ht,
      add_zero]

end Cont

end SemialgMoments.ThmCMero
