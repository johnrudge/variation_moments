module

public import SemialgMoments.New.ArithVarTwoDefs
public import SemialgMoments.New.ArithVarParam

/-!
# Configurations near `0+` and parameter integrals in one variable

* `germ_dichotomy`: a semialgebraic property of `r` holds on all of some `(0, ε)` or fails on all
  of some `(0, ε)`;
* `exists_roots_enum`: if `Q(r, ·) ≢ 0` for small `r > 0`, then on a short interval `(0, ε)` the
  roots of `Q(r, ·)` are exactly `σ_0(r), …, σ_{M-1}(r)` (the lexicographically ordered roots),
  pairwise distinct and continuous;
* `InI.add`, `InI.zsmul`, `InI.congr`, `inI_one_of_interval`: the class `ℐ_1` is a group, and a
  semialgebraic family of integrals over `[0, 1]` lies in it.
-/

@[expose] public section
noncomputable section

open Filter Topology Set Polynomial MeasureTheory Problem26
open OAI.NumberTheory.Transcendence

namespace SemialgMoments.ArithVar.Two

open SemialgMoments.OneVar SemialgMoments.ArithVar.Incl

/-! ## Germs of semialgebraic properties at `0+` -/

open Classical in
theorem germ_dichotomy {p : ℝ → Prop} (hp : Geo.SA ∅ p) {x₀ : ℝ} (hx₀ : 0 < x₀) :
    ∃ ε, 0 < ε ∧ ε ≤ x₀ ∧ ((∀ r ∈ Ioo 0 ε, p r) ∨ (∀ r ∈ Ioo 0 ε, ¬ p r)) := by
  set ind : ℝ → ℝ := fun r => if p r then 1 else 0 with hind
  have hsa : Geo.SA ∅ ind := by sadef
  obtain ⟨ε, hε, hεx, hεB⟩ := exists_Ioo_avoid (sa_continuousAt_finite hsa) hx₀
  refine ⟨ε, hε, hεx, ?_⟩
  have hloc : ∀ x ∈ Ioo 0 ε, ∀ᶠ y in 𝓝 x, (p y ↔ p x) := by
    intro x hx
    have hca : ContinuousAt ind x := not_not.1 (hεB x hx)
    have := hca.eventually (Metric.ball_mem_nhds (ind x) (by norm_num : (0 : ℝ) < 1 / 2))
    filter_upwards [this] with y hy
    rw [Real.dist_eq] at hy
    by_cases h1 : p y <;> by_cases h2 : p x <;> simp only [hind, h1, h2, ite_true, ite_false] at hy <;>
      norm_num at hy <;> tauto
  set x₁ := ε / 2 with hx₁def
  have hx₁ : x₁ ∈ Ioo 0 ε := ⟨by positivity, by linarith⟩
  by_cases h : p x₁
  · exact Or.inl fun r hr => Ioo_const hloc hx₁ hr h
  · refine Or.inr fun r hr hpr => h ?_
    exact Ioo_const hloc hr hx₁ hpr

/-! ## The roots of `Q(r, ·)` near `0+` -/

theorem kth_lt_ncard {Q : KZ.Qbar[X][X]} {x : ℝ} (hZ : (rootsAt Q x).Finite) {j : ℕ} {w : ℂ}
    (h : Kth Q j x w) : j < (rootsAt Q x).ncard := by
  have h1 := kth_of_root hZ h.1
  rw [kth_inj h h1.1]
  exact h1.2

open Classical in
/-- On a short interval the roots of `Q(r, ·)` are the continuous, pairwise distinct functions
`σ_0, …, σ_{M-1}`. -/
theorem exists_roots_enum (Q : KZ.Qbar[X][X]) {r₂ : ℝ} (hr₂ : 0 < r₂)
    (hQ : ∀ r ∈ Ioc (0 : ℝ) r₂, specR Q r ≠ 0) :
    ∃ ε, 0 < ε ∧ ε ≤ r₂ ∧ ∃ M : ℕ, (∀ k < M, ContinuousOn (sigma Q k) (Ioo 0 ε)) ∧
      ∀ r ∈ Ioo 0 ε, (rootsAt Q r).ncard = M ∧ ∀ k < M, Kth Q k r (sigma Q k r) := by
  set d := Q.natDegree with hd
  set ind : ℕ → ℝ → ℝ := fun j x => if ∃ w, Kth Q j x w then (1 : ℝ) else 0 with hind
  set B : Set ℝ := ⋃ j ∈ Finset.range (d + 1),
      ({x | ¬ ContinuousAt (fun y => (sigma Q j y).re) x} ∪
      {x | ¬ ContinuousAt (fun y => (sigma Q j y).im) x} ∪ {x | ¬ ContinuousAt (ind j) x})
    with hB
  have hBfin : B.Finite := by
    refine Finite.biUnion (Finset.finite_toSet _) fun j _ => ?_
    refine ((sa_continuousAt_finite ?_).union (sa_continuousAt_finite ?_)).union
      (sa_continuousAt_finite (sa_ind Q j))
    · have := sa_sigma Q j; sadef
    · have := sa_sigma Q j; sadef
  obtain ⟨ε, hε, hεx₀, hεB⟩ := exists_Ioo_avoid hBfin hr₂
  have hI : ∀ x ∈ Ioo 0 ε, x ∈ Ioc 0 r₂ := fun x hx => ⟨hx.1, (hx.2.trans_le hεx₀).le⟩
  have hfin : ∀ x ∈ Ioo 0 ε, (rootsAt Q x).Finite ∧ (rootsAt Q x).ncard ≤ d := fun x hx =>
    rootsAt_finite (hQ x (hI x hx))
  have hcont : ∀ x ∈ Ioo 0 ε, ∀ j ≤ d, ContinuousAt (sigma Q j) x ∧ ContinuousAt (ind j) x := by
    intro x hx j hj
    have hj' : j ∈ Finset.range (d + 1) := Finset.mem_range.2 (Nat.lt_succ_of_le hj)
    have hnot := hεB x hx
    simp only [hB, mem_iUnion, mem_union, mem_ofPred_eq, not_exists, not_or] at hnot
    have h3 := hnot j hj'
    exact ⟨continuousAt_of_re_im (not_not.1 h3.1.1) (not_not.1 h3.1.2), not_not.1 h3.2⟩
  have hindc : ∀ x ∈ Ioo 0 ε, ∀ j ≤ d, ∀ᶠ y in 𝓝 x, ((∃ w, Kth Q j y w) ↔ ∃ w, Kth Q j x w) := by
    intro x hx j hj
    have hca := (hcont x hx j hj).2
    have := hca.eventually (Metric.ball_mem_nhds (ind j x) (by norm_num : (0 : ℝ) < 1 / 2))
    filter_upwards [this] with y hy
    rw [Real.dist_eq] at hy
    by_cases h1 : ∃ w, Kth Q j y w <;> by_cases h2 : ∃ w, Kth Q j x w <;>
      simp only [hind, h1, h2, ite_true, ite_false] at hy <;> norm_num at hy <;> tauto
  have hconst : ∀ j ≤ d, ∀ x ∈ Ioo 0 ε, ∀ y ∈ Ioo 0 ε,
      (∃ w, Kth Q j x w) → ∃ w, Kth Q j y w := fun j hj x hx y hy =>
    Ioo_const (P := fun z => ∃ w, Kth Q j z w) (fun z hz => hindc z hz j hj) hx hy
  -- `∃ j-th root ↔ j < ncard`
  have hiff : ∀ x ∈ Ioo 0 ε, ∀ j, (∃ w, Kth Q j x w) ↔ j < (rootsAt Q x).ncard := by
    intro x hx j
    exact ⟨fun ⟨w, hw⟩ => kth_lt_ncard (hfin x hx).1 hw, fun h => exists_kth (hfin x hx).1 h⟩
  set x₁ := ε / 2 with hx₁def
  have hx₁ : x₁ ∈ Ioo 0 ε := ⟨by positivity, by linarith⟩
  set M := (rootsAt Q x₁).ncard with hM
  have hMd : M ≤ d := (hfin x₁ hx₁).2
  have hcard : ∀ x ∈ Ioo 0 ε, (rootsAt Q x).ncard = M := by
    intro x hx
    have hxd := (hfin x hx).2
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · -- `ncard x < M`: the `(ncard x)`-th root exists at `x₁` but not at `x`
      have := (hiff x hx _).1 (hconst _ (by omega) x₁ hx₁ x hx ((hiff x₁ hx₁ _).2 h))
      omega
    · have := (hiff x₁ hx₁ _).1 (hconst _ (by omega) x hx x₁ hx₁ ((hiff x hx _).2 h))
      omega
  refine ⟨ε, hε, hεx₀, M, fun k hk => ?_, fun r hr => ⟨hcard r hr, fun k hk => ?_⟩⟩
  · exact fun x hx => (hcont x hx k (by omega)).1.continuousWithinAt
  · exact kth_sigma ((hiff r hr k).2 (by rw [hcard r hr]; exact hk))

/-- Every root is one of the `σ_k`, and the `σ_k` are pairwise distinct. -/
theorem roots_eq_sigma {Q : KZ.Qbar[X][X]} {r : ℝ} {M : ℕ} (hZ : (rootsAt Q r).Finite)
    (hM : (rootsAt Q r).ncard = M) (hK : ∀ k < M, Kth Q k r (sigma Q k r)) :
    (∀ x : ℂ, bev Q (r : ℂ) x = 0 ↔ ∃ k < M, x = sigma Q k r) ∧
      ∀ k < M, ∀ l < M, sigma Q k r = sigma Q l r → k = l := by
  refine ⟨fun x => ⟨fun hx => ?_, ?_⟩, fun k hk l hl e => ?_⟩
  · obtain ⟨h1, h2⟩ := kth_of_root hZ hx
    exact ⟨_, hM ▸ h2, (sigma_spec h1).symm⟩
  · rintro ⟨k, hk, rfl⟩
    exact (hK k hk).1
  · have h1 := hK k hk
    rw [e] at h1
    exact kth_inj h1 (hK l hl)

/-! ## The class `ℐ_q` is a group -/

section K

variable {k : Set ℝ}

theorem _root_.SemialgMoments.ArithVar.InIK.congr {q : ℕ} {P P' : ℝ → ℂ} (h : InIK k q P)
    (he : ∀ᶠ r in 𝓝[>] (0 : ℝ), P' r = P r) : InIK k q P' := by
  obtain ⟨K, hK⟩ := h
  refine ⟨K, hK.sa, ?_⟩
  filter_upwards [hK.ev, he] with r hr h
  exact ⟨hr.1, h.trans hr.2⟩

theorem inIK_zero (k : Set ℝ) (q : ℕ) : InIK k q (fun _ => (0 : ℂ)) := by
  refine ⟨fun _ => 0, Geo.SA.zero, Eventually.of_forall fun r => ⟨?_, ?_⟩⟩
  · exact integrable_zero _ _ _
  · show (0 : ℂ) = ∫ _ : Fin q → ℝ, (0 : ℂ)
    simp

theorem _root_.SemialgMoments.ArithVar.InIK.add {q : ℕ} {P₁ P₂ : ℝ → ℂ} (h₁ : InIK k q P₁)
    (h₂ : InIK k q P₂) : InIK k q (fun r => P₁ r + P₂ r) := by
  obtain ⟨K₁, hK₁⟩ := h₁
  obtain ⟨K₂, hK₂⟩ := h₂
  have s1 := hK₁.sa
  have s2 := hK₂.sa
  have hsa : Geo.SA k (fun y => K₁ y + K₂ y) := by sadef
  refine ⟨fun y => K₁ y + K₂ y, hsa, ?_⟩
  filter_upwards [hK₁.ev, hK₂.ev] with r h1 h2
  refine ⟨h1.1.add h2.1, ?_⟩
  rw [h1.2, h2.2, ← integral_add h1.1 h2.1]
  rfl

/-- `ℐ_q` over `k` is stable under multiplication by constants over `k`. -/
theorem _root_.SemialgMoments.ArithVar.InIK.const_mul {q : ℕ} {P : ℝ → ℂ} {c : ℂ}
    (hc : Geo.SA.Const k c) (h : InIK k q P) : InIK k q (fun r => c * P r) := by
  obtain ⟨K, hK⟩ := h
  have s1 := hK.sa
  have s2 : Geo.SA k (fun _ : Fin (q + 1) → ℝ => c) := Geo.SA.const hc
  have hsa : Geo.SA k (fun y => c * K y) := by sadef
  refine ⟨fun y => c * K y, hsa, ?_⟩
  filter_upwards [hK.ev] with r h1
  refine ⟨h1.1.const_mul _, ?_⟩
  rw [h1.2, ← integral_const_mul]
  rfl

theorem _root_.SemialgMoments.ArithVar.InIK.zsmul {q : ℕ} {P : ℝ → ℂ} (n : ℤ) (h : InIK k q P) :
    InIK k q (fun r => (n : ℂ) * P r) := by
  have hc : ((n : ℂ)) ∈ KZ.Qbar := by
    have : ((n : ℂ)) = algebraMap ℚ ℂ (n : ℚ) := by simp
    rw [this]
    exact KZ.Qbar.algebraMap_mem _
  have s2 : Geo.SA ∅ (fun _ : Unit => (n : ℂ)) := sa_qbar hc
  exact h.const_mul s2.of_empty

theorem _root_.SemialgMoments.ArithVar.InIK.sum {q : ℕ} {ι : Type*} (s : Finset ι)
    {P : ι → ℝ → ℂ} (h : ∀ i ∈ s, InIK k q (P i)) : InIK k q (fun r => ∑ i ∈ s, P i r) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using inIK_zero k q
  | insert a s ha ih =>
    have h1 := h a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    refine (h1.add h2).congr (Eventually.of_forall fun r => ?_)
    rw [Finset.sum_insert ha]

end K


theorem _root_.SemialgMoments.ArithVar.InI.congr {q : ℕ} {P P' : ℝ → ℂ} (h : InI q P)
    (he : ∀ᶠ r in 𝓝[>] (0 : ℝ), P' r = P r) : InI q P' := by
  obtain ⟨K, hK⟩ := h
  refine ⟨K, hK.sa, ?_⟩
  filter_upwards [hK.ev, he] with r hr h
  exact ⟨hr.1, h.trans hr.2⟩

theorem inI_zero' (q : ℕ) : InI q (fun _ => (0 : ℂ)) := (inIM_zero q).inI

theorem _root_.SemialgMoments.ArithVar.InI.add {q : ℕ} {P₁ P₂ : ℝ → ℂ} (h₁ : InI q P₁) (h₂ : InI q P₂) :
    InI q (fun r => P₁ r + P₂ r) := by
  obtain ⟨K₁, hK₁⟩ := h₁
  obtain ⟨K₂, hK₂⟩ := h₂
  have s1 := hK₁.sa
  have s2 := hK₂.sa
  have hsa : Geo.SA ∅ (fun y => K₁ y + K₂ y) := by sadef
  refine ⟨fun y => K₁ y + K₂ y, hsa, ?_⟩
  filter_upwards [hK₁.ev, hK₂.ev] with r h1 h2
  refine ⟨h1.1.add h2.1, ?_⟩
  rw [h1.2, h2.2, ← integral_add h1.1 h2.1]
  rfl

theorem _root_.SemialgMoments.ArithVar.InI.zsmul {q : ℕ} {P : ℝ → ℂ} (n : ℤ) (h : InI q P) :
    InI q (fun r => (n : ℂ) * P r) := by
  obtain ⟨K, hK⟩ := h
  have s1 := hK.sa
  have hc : ((n : ℂ)) ∈ KZ.Qbar := by
    have : ((n : ℂ)) = algebraMap ℚ ℂ (n : ℚ) := by simp
    rw [this]
    exact KZ.Qbar.algebraMap_mem _
  have s2 : Geo.SA ∅ (fun _ : Fin (q + 1) → ℝ => (n : ℂ)) := sa_qbar hc
  have hsa : Geo.SA ∅ (fun y => (n : ℂ) * K y) := by sadef
  refine ⟨fun y => (n : ℂ) * K y, hsa, ?_⟩
  filter_upwards [hK.ev] with r h1
  refine ⟨h1.1.const_mul _, ?_⟩
  rw [h1.2, ← integral_const_mul]
  rfl

theorem _root_.SemialgMoments.ArithVar.InI.sum {q : ℕ} {ι : Type*} (s : Finset ι) {P : ι → ℝ → ℂ} (h : ∀ i ∈ s, InI q (P i)) :
    InI q (fun r => ∑ i ∈ s, P i r) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using inI_zero' q
  | insert a s ha ih =>
    have h1 := h a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    refine (h1.add h2).congr (Eventually.of_forall fun r => ?_)
    rw [Finset.sum_insert ha]

/-! ## Integrals over `[0, 1]` -/

open Classical in
/-- A semialgebraic family of integrals over `[0, 1]` lies in `ℐ_1`. -/
theorem inI_one_of_interval {k : ℝ → ℝ → ℂ} (hk : Geo.SA ∅ (fun q : ℝ × ℝ => k q.1 q.2))
    {P : ℝ → ℂ} (hP : ∀ᶠ r in 𝓝[>] (0 : ℝ),
      IntervalIntegrable (k r) volume 0 1 ∧ P r = ∫ τ in (0 : ℝ)..1, k r τ) :
    InI 1 P := by
  set K : (Fin 2 → ℝ) → ℂ := fun y => if 0 < y 1 ∧ y 1 < 1 then k (y 0) (y 1) else 0 with hK
  have hsa : Geo.SA ∅ K := by
    have hk' : Geo.SA ∅ (fun y : Fin 2 → ℝ => k (y 0) (y 1)) := by
      have : Geo.SA ∅ (fun y : Fin 2 → ℝ => (y 0, y 1)) := by sadef
      exact hk.comp this
    sadef
  refine ⟨K, hsa, ?_⟩
  filter_upwards [hP] with r ⟨hi, he⟩
  have hfib : fib K r = (fun τ : ℝ => (Ioo (0 : ℝ) 1).indicator (k r) τ) ∘
      (MeasurableEquiv.funUnique (Fin 1) ℝ) := by
    funext x
    simp only [fib, hK, Function.comp_apply, MeasurableEquiv.funUnique_apply, indicator, mem_Ioo]
    have h1 : (Fin.cons r x : Fin 2 → ℝ) 1 = x default := rfl
    have h0 : (Fin.cons r x : Fin 2 → ℝ) 0 = r := rfl
    rw [h1, h0]
  have hmp := volume_preserving_funUnique (Fin 1) ℝ
  have hint : IntegrableOn (k r) (Ioo (0 : ℝ) 1) := by
    have := (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).1 hi
    exact this
  refine ⟨?_, ?_⟩
  · rw [hfib]
    exact (hmp.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).2
      ((integrable_indicator_iff measurableSet_Ioo).2 hint)
  · rw [hfib, he]
    have e2 := hmp.integral_comp' (fun τ : ℝ => (Ioo (0 : ℝ) 1).indicator (k r) τ)
    refine Eq.trans ?_ e2.symm
    rw [integral_indicator measurableSet_Ioo, intervalIntegral.integral_of_le zero_le_one,
      integral_Ioc_eq_integral_Ioo]

end SemialgMoments.ArithVar.Two
