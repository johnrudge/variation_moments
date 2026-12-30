module

public import SemialgMoments.Families.ThmCMero2

/-!
# Theorem C, step 3: gluing, analyticity and principal parts

`Fglob` is the meromorphic continuation of `mellin (1_{(0,ε]} P)`. It agrees with `FK K` on
`Re s > -(K - 1/2)/e` (`Fglob_eq_FK`), it is analytic off `{-k/e : k ≥ k₀}` (`analyticAt_Fglob`),
and at `-k/e` its principal part is `Σ_j c_{k,j} (-1)^j j!/(s + k/e)^{j+1}` (`laurent_Fglob`).
-/

open MeasureTheory Set Filter Topology Asymptotics Complex
open SemialgMoments.ArithVar

@[expose] public section
noncomputable section

namespace SemialgMoments.ThmCMero

variable {P : ℝ → ℂ} {ε : ℝ} {e : ℕ} {k₀ : ℤ} {J : ℕ} {c : ℤ → ℕ → ℂ}

theorem re_kdiv (k : ℤ) (e : ℕ) : ((k : ℂ) / (e : ℂ)).re = (k : ℝ) / (e : ℝ) := by
  rw [show (k : ℂ) / (e : ℂ) = (((k : ℝ) / (e : ℝ) : ℝ) : ℂ) by push_cast; rfl, ofReal_re]

theorem mellin_remF_split (hε : 0 < ε) (hε1 : ε ≤ 1) (hPi : IntegrableOn P (Ioc 0 ε))
    (hP : PLExp' P e k₀ J c) {K K' : ℤ} (hk : k₀ ≤ K) (hKK : K ≤ K') {s : ℂ}
    (hs1 : -(((K' : ℝ) - 1 / 2) / (e : ℝ)) < s.re)
    (hs2 : ∀ k : ℤ, K ≤ k → 0 < s.re + (k : ℝ) / (e : ℝ)) :
    mellin (remF P ε e k₀ K J c) s = mellin (remF P ε e k₀ K' J c) s +
      ∑ k ∈ Finset.Ico K K', ∑ j ∈ Finset.range (J + 1),
        c k j * termT ε ((k : ℂ) / (e : ℂ)) j s := by
  rw [remF_split hk hKK]
  have h1 := mellinConvergent_remF hε hPi hP K' hs1
  have h2 := hasMellin_terms (J := J) (c := c) hε hε1 K K' hs2
  rw [(hasMellin_add h1 h2.1).2, h2.2]

theorem hs2_of {K : ℤ} (he : 0 < e) {s : ℂ} (hs : -(((K : ℝ) - 1 / 2) / (e : ℝ)) < s.re) :
    ∀ k : ℤ, K ≤ k → 0 < s.re + (k : ℝ) / (e : ℝ) := by
  intro k hk
  have he' : (0 : ℝ) < e := by exact_mod_cast he
  have hk' : (K : ℝ) ≤ k := by exact_mod_cast hk
  have : -(((K : ℝ) - 1 / 2) / (e : ℝ)) + (k : ℝ) / (e : ℝ) > 0 := by
    have h : -(((K : ℝ) - 1 / 2) / (e : ℝ)) + (k : ℝ) / (e : ℝ) = ((k : ℝ) - K + 1 / 2) / e := by
      field_simp; ring
    rw [h]
    exact div_pos (by linarith) he'
  linarith

theorem hs1_mono {K K' : ℤ} (he : 0 < e) (hKK : K ≤ K') {s : ℂ}
    (hs : -(((K : ℝ) - 1 / 2) / (e : ℝ)) < s.re) : -(((K' : ℝ) - 1 / 2) / (e : ℝ)) < s.re := by
  have he' : (0 : ℝ) < e := by exact_mod_cast he
  have hk' : (K : ℝ) ≤ K' := by exact_mod_cast hKK
  refine lt_of_le_of_lt ?_ hs
  rw [neg_le_neg_iff]
  exact div_le_div_of_nonneg_right (by linarith) he'.le

theorem FK_eq (hε : 0 < ε) (hε1 : ε ≤ 1) (hPi : IntegrableOn P (Ioc 0 ε))
    (hP : PLExp' P e k₀ J c) {K K' : ℤ} (hk : k₀ ≤ K) (hKK : K ≤ K') {s : ℂ}
    (hs : -(((K : ℝ) - 1 / 2) / (e : ℝ)) < s.re) :
    FK P ε e k₀ K J c s = FK P ε e k₀ K' J c s := by
  unfold FK
  rw [mellin_remF_split hε hε1 hPi hP hk hKK (hs1_mono hP.pos hKK hs) (hs2_of hP.pos hs),
    ← Finset.Ico_union_Ico_eq_Ico hk hKK,
    Finset.sum_union (Finset.Ico_disjoint_Ico_consecutive _ _ _)]
  ring

theorem remF_k₀ : remF P ε e k₀ k₀ J c = indicator (Ioc 0 ε) P := by
  funext t
  simp [remF, plPartial]

/-- `FK K` is the Mellin transform where every term converges. -/
theorem FK_eq_mellin (hε : 0 < ε) (hε1 : ε ≤ 1) (hPi : IntegrableOn P (Ioc 0 ε))
    (hP : PLExp' P e k₀ J c) {K : ℤ} (hk : k₀ ≤ K) {s : ℂ}
    (hs : -(((K : ℝ) - 1 / 2) / (e : ℝ)) < s.re)
    (hs0 : ∀ k : ℤ, k₀ ≤ k → 0 < s.re + (k : ℝ) / (e : ℝ)) :
    FK P ε e k₀ K J c s = mellin (indicator (Ioc 0 ε) P) s := by
  rw [← remF_k₀ (e := e) (J := J) (c := c) (k₀ := k₀), mellin_remF_split hε hε1 hPi hP le_rfl hk hs hs0]
  unfold FK
  ring

/-- A cut-off adapted to `s`. -/
def Kof (e : ℕ) (k₀ : ℤ) (s : ℂ) : ℤ := max k₀ (⌈-((e : ℝ) * s.re)⌉ + 1)

theorem le_Kof (s : ℂ) : k₀ ≤ Kof e k₀ s := le_max_left _ _

theorem Kof_spec (he : 0 < e) (s : ℂ) : -((((Kof e k₀ s : ℤ) : ℝ) - 1 / 2) / (e : ℝ)) < s.re := by
  have he' : (0 : ℝ) < e := by exact_mod_cast he
  have h1 : ((⌈-((e : ℝ) * s.re)⌉ + 1 : ℤ) : ℝ) ≤ ((Kof e k₀ s : ℤ) : ℝ) :=
    Int.cast_le.2 (le_max_right _ _)
  push_cast at h1
  have h2 := Int.le_ceil (-((e : ℝ) * s.re))
  rw [neg_lt, lt_div_iff₀ he']
  nlinarith

/-- **The glued continuation.** -/
def Fglob (P : ℝ → ℂ) (ε : ℝ) (e : ℕ) (k₀ : ℤ) (J : ℕ) (c : ℤ → ℕ → ℂ) (s : ℂ) : ℂ :=
  FK P ε e k₀ (Kof e k₀ s) J c s

theorem Fglob_eq_FK (hε : 0 < ε) (hε1 : ε ≤ 1) (hPi : IntegrableOn P (Ioc 0 ε))
    (hP : PLExp' P e k₀ J c) {K : ℤ} (hk : k₀ ≤ K) {s : ℂ}
    (hs : -(((K : ℝ) - 1 / 2) / (e : ℝ)) < s.re) :
    Fglob P ε e k₀ J c s = FK P ε e k₀ K J c s := by
  unfold Fglob
  rw [FK_eq hε hε1 hPi hP (le_Kof s) (le_max_left _ K) (Kof_spec hP.pos s),
    FK_eq hε hε1 hPi hP hk (le_max_right (Kof e k₀ s) K) hs]

theorem Fglob_eq_mellin (hε : 0 < ε) (hε1 : ε ≤ 1) (hPi : IntegrableOn P (Ioc 0 ε))
    (hP : PLExp' P e k₀ J c) {s : ℂ} (hs0 : ∀ k : ℤ, k₀ ≤ k → 0 < s.re + (k : ℝ) / (e : ℝ)) :
    Fglob P ε e k₀ J c s = mellin (indicator (Ioc 0 ε) P) s :=
  FK_eq_mellin hε hε1 hPi hP (le_Kof s) (Kof_spec hP.pos s) hs0

theorem eventually_Fglob_eq (hε : 0 < ε) (hε1 : ε ≤ 1) (hPi : IntegrableOn P (Ioc 0 ε))
    (hP : PLExp' P e k₀ J c) {K : ℤ} (hk : k₀ ≤ K) {s₀ : ℂ}
    (hs : -(((K : ℝ) - 1 / 2) / (e : ℝ)) < s₀.re) :
    Fglob P ε e k₀ J c =ᶠ[𝓝 s₀] FK P ε e k₀ K J c := by
  have hopen : IsOpen {z : ℂ | -(((K : ℝ) - 1 / 2) / (e : ℝ)) < z.re} :=
    isOpen_lt continuous_const continuous_re
  filter_upwards [hopen.mem_nhds hs] with z hz
  exact Fglob_eq_FK hε hε1 hPi hP hk hz

theorem analyticAt_mellin_remF (hε : 0 < ε) (hPi : IntegrableOn P (Ioc 0 ε))
    (hP : PLExp' P e k₀ J c) (K : ℤ) {s₀ : ℂ} (hs : -(((K : ℝ) - 1 / 2) / (e : ℝ)) < s₀.re) :
    AnalyticAt ℂ (mellin (remF P ε e k₀ K J c)) s₀ := by
  have hopen : IsOpen {z : ℂ | -(((K : ℝ) - 1 / 2) / (e : ℝ)) < z.re} :=
    isOpen_lt continuous_const continuous_re
  exact DifferentiableOn.analyticAt (fun z hz => (differentiableAt_remF hε hPi hP K hz).differentiableWithinAt)
    (hopen.mem_nhds hs)

theorem analyticAt_FK (hε : 0 < ε) (hPi : IntegrableOn P (Ioc 0 ε))
    (hP : PLExp' P e k₀ J c) (K : ℤ) {s₀ : ℂ} (hs : -(((K : ℝ) - 1 / 2) / (e : ℝ)) < s₀.re)
    (hpole : ∀ k ∈ Finset.Ico k₀ K, s₀ + (k : ℂ) / (e : ℂ) ≠ 0) :
    AnalyticAt ℂ (FK P ε e k₀ K J c) s₀ := by
  unfold FK
  refine AnalyticAt.add ?_ (analyticAt_mellin_remF hε hPi hP K hs)
  have hsum : ∀ (S : Finset ℤ), (∀ k ∈ S, s₀ + (k : ℂ) / (e : ℂ) ≠ 0) →
      AnalyticAt ℂ (fun s => ∑ k ∈ S, ∑ j ∈ Finset.range (J + 1),
        c k j * termT ε ((k : ℂ) / (e : ℂ)) j s) s₀ := by
    intro S hS
    refine Finset.analyticAt_fun_sum _ fun k hk => Finset.analyticAt_fun_sum _ fun j _ => ?_
    exact analyticAt_const.mul (analyticAt_termT hε _ j (hS k hk))
  exact hsum _ hpole

/-- **Analyticity off the poles.** -/
theorem analyticAt_Fglob (hε : 0 < ε) (hε1 : ε ≤ 1) (hPi : IntegrableOn P (Ioc 0 ε))
    (hP : PLExp' P e k₀ J c) {s₀ : ℂ} (hpole : ∀ k : ℤ, k₀ ≤ k → s₀ + (k : ℂ) / (e : ℂ) ≠ 0) :
    AnalyticAt ℂ (Fglob P ε e k₀ J c) s₀ := by
  have hs := Kof_spec (k₀ := k₀) hP.pos s₀
  refine (analyticAt_FK hε hPi hP _ hs fun k hk => hpole k (Finset.mem_Ico.1 hk).1).congr
    (eventually_Fglob_eq hε hε1 hPi hP (le_Kof s₀) hs).symm

/-- The principal part at `-k/e`. -/
def polarAt (e : ℕ) (J : ℕ) (c : ℤ → ℕ → ℂ) (k : ℤ) (s : ℂ) : ℂ :=
  ∑ j ∈ Finset.range (J + 1),
    c k j * ((-1) ^ j * (j.factorial : ℂ)) / (s + (k : ℂ) / (e : ℂ)) ^ (j + 1)

/-- **Principal parts.** -/
theorem laurent_Fglob (hε : 0 < ε) (hε1 : ε ≤ 1) (hPi : IntegrableOn P (Ioc 0 ε))
    (hP : PLExp' P e k₀ J c) {k₁ : ℤ} (hk₁ : k₀ ≤ k₁) :
    ∃ G : ℂ → ℂ, AnalyticAt ℂ G (-((k₁ : ℂ) / (e : ℂ))) ∧
      ∀ᶠ s in 𝓝 (-((k₁ : ℂ) / (e : ℂ))),
        Fglob P ε e k₀ J c s = polarAt e J c k₁ s + G s := by
  set s₀ : ℂ := -((k₁ : ℂ) / (e : ℂ)) with hs₀
  have he : (e : ℂ) ≠ 0 := by exact_mod_cast hP.pos.ne'
  set K : ℤ := max (Kof e k₀ s₀) (k₁ + 1) with hK
  have hkK : k₀ ≤ K := (le_Kof s₀).trans (le_max_left _ _)
  have hs : -(((K : ℝ) - 1 / 2) / (e : ℝ)) < s₀.re :=
    hs1_mono hP.pos (le_max_left _ _) (Kof_spec hP.pos s₀)
  have hmem : k₁ ∈ Finset.Ico k₀ K := Finset.mem_Ico.2 ⟨hk₁, by omega⟩
  refine ⟨fun s => FK P ε e k₀ K J c s - polarAt e J c k₁ s, ?_, ?_⟩
  · have hfun : (fun s => FK P ε e k₀ K J c s - polarAt e J c k₁ s) = fun s =>
        (∑ k ∈ (Finset.Ico k₀ K).erase k₁, ∑ j ∈ Finset.range (J + 1),
          c k j * termT ε ((k : ℂ) / (e : ℂ)) j s) +
        (∑ j ∈ Finset.range (J + 1), c k₁ j * (termT ε ((k₁ : ℂ) / (e : ℂ)) j s -
          (-1) ^ j * (j.factorial : ℂ) / (s + (k₁ : ℂ) / (e : ℂ)) ^ (j + 1))) +
        mellin (remF P ε e k₀ K J c) s := by
      funext s
      unfold FK polarAt
      rw [← Finset.add_sum_erase _ _ hmem]
      simp only [mul_sub, Finset.sum_sub_distrib, mul_div_assoc]
      ring
    rw [hfun]
    refine AnalyticAt.add (AnalyticAt.add ?_ ?_) (analyticAt_mellin_remF hε hPi hP K hs)
    · refine Finset.analyticAt_fun_sum _ fun k hk => Finset.analyticAt_fun_sum _ fun j _ => ?_
      refine analyticAt_const.mul (analyticAt_termT hε _ j ?_)
      have hne : k ≠ k₁ := Finset.ne_of_mem_erase hk
      rw [hs₀, neg_add_eq_sub, ← sub_div]
      refine div_ne_zero ?_ he
      rw [sub_ne_zero]
      exact_mod_cast hne
    · exact Finset.analyticAt_fun_sum _ fun j _ =>
        analyticAt_const.mul (analyticAt_termT_sub hε _ j s₀)
  · filter_upwards [eventually_Fglob_eq hε hε1 hPi hP hkK hs] with s hs'
    rw [hs']
    ring

end SemialgMoments.ThmCMero
