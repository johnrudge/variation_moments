module

public import SemialgMoments.New.ArithVarDefs
public import SemialgMoments.New.ArithVarRpow
public import SemialgMoments.New.FiltVarUpper

/-!
# Arithmetic variation: the upper bound in Theorem C

For rational `a > 0`, appending a variable `y ∈ (0,1)` with density `y^{a-1}` and multiplying the
observable by `y` divides the `m`-th moment by `m + a`.  Hence if `A ∈ 𝒮_q` then `A/(m+a)^d` has a
presentation of dimension `q + d`, and a finite sum `Σ A_p/(m+a_p)^{d_p}` with
`A_p ∈ 𝒮_{n-d_p}` has a presentation of dimension `n`.
-/

@[expose] public section
noncomputable section

namespace SemialgMoments.ArithVar

open MeasureTheory Set Problem26
open OAI.NumberTheory.Transcendence

/-- The density `y^{a-1}` on `(0,1)`. -/
def uppInd (a : ℚ) (y : ℝ) : ℂ := if 0 < y ∧ y < 1 then ((rpowQ (a - 1) y : ℝ) : ℂ) else 0

theorem upp_fun_eq (a : ℚ) (m : ℕ) :
    (fun y : ℝ => (y : ℂ) ^ m * uppInd a y)
      = fun y : ℝ => (((Ioo (0 : ℝ) 1).indicator
          (fun y : ℝ => y ^ ((m : ℝ) + (a : ℝ) - 1)) y : ℝ) : ℂ) := by
  funext y
  by_cases hy : y ∈ Ioo (0 : ℝ) 1
  · have hy' : 0 < y ∧ y < 1 := hy
    rw [Set.indicator_of_mem hy, uppInd, ite_eq_left_of_eq_true _ _ (eq_true hy'), rpowQ_of_pos _ hy.1]
    have : y ^ ((m : ℝ) + (a : ℝ) - 1) = y ^ m * y ^ (((a - 1 : ℚ) : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hy.1]
      congr 1
      push_cast
      ring
    rw [this]
    push_cast
    rfl
  · have hy' : ¬ (0 < y ∧ y < 1) := hy
    rw [Set.indicator_of_notMem hy, uppInd, ite_eq_right_of_eq_false _ _ (eq_false hy')]
    simp

theorem upp_intervalIntegrable {a : ℚ} (ha : 0 < a) (m : ℕ) :
    IntervalIntegrable (fun y : ℝ => y ^ ((m : ℝ) + (a : ℝ) - 1)) volume 0 1 := by
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  exact intervalIntegral.intervalIntegrable_rpow' (by linarith)

theorem upp_integrable {a : ℚ} (ha : 0 < a) (m : ℕ) :
    Integrable (fun y : ℝ => (y : ℂ) ^ m * uppInd a y) := by
  rw [upp_fun_eq]
  refine Integrable.ofReal ?_
  exact (integrable_indicator_iff measurableSet_Ioo).2
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).1 (upp_intervalIntegrable ha m))

theorem upp_integral {a : ℚ} (ha : 0 < a) (m : ℕ) :
    ∫ y : ℝ, (y : ℂ) ^ m * uppInd a y = 1 / ((m : ℂ) + ((a : ℚ) : ℂ)) := by
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  rw [upp_fun_eq]
  refine (integral_ofReal (𝕜 := ℂ) (f := (Ioo (0 : ℝ) 1).indicator
    (fun y : ℝ => y ^ ((m : ℝ) + (a : ℝ) - 1)))).trans ?_
  rw [integral_indicator measurableSet_Ioo,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    integral_rpow (Or.inl (by linarith))]
  have h0 : (m : ℝ) + (a : ℝ) - 1 + 1 ≠ 0 := by linarith
  rw [Real.one_rpow, Real.zero_rpow h0, sub_zero, sub_add_cancel]
  push_cast
  rfl

section Append
variable {N : ℕ}

/-- The density times `y^{a-1}` on `(0,1)` in the new variable (coordinate `0`). -/
def uppG (a : ℚ) (g : (Fin N → ℝ) → ℂ) : (Fin (N + 1) → ℝ) → ℂ :=
  fun y => uppInd a (y 0) * g (fun i => y i.succ)

theorem upp_app_eq (a : ℚ) (f g : (Fin N → ℝ) → ℂ) (m : ℕ) :
    (fun y => FiltVar.appF f y ^ m * uppG a g y) = (fun z : ℝ × (Fin N → ℝ) =>
      ((z.1 : ℂ) ^ m * uppInd a z.1) * (f z.2 ^ m * g z.2)) ∘
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (N + 1) => ℝ) 0) := by
  funext y
  simp only [FiltVar.appF, uppG, Function.comp_apply, MeasurableEquiv.piFinSuccAbove_apply,
    Fin.insertNthEquiv_zero, Fin.consEquiv_symm_apply, mul_pow]
  have ht : Fin.tail y = fun i => y i.succ := rfl
  rw [ht]
  ring

theorem upp_integrable_app {a : ℚ} (ha : 0 < a) {f g : (Fin N → ℝ) → ℂ} {m : ℕ}
    (h : Integrable (fun x => f x ^ m * g x)) :
    Integrable (fun y => FiltVar.appF f y ^ m * uppG a g y) := by
  rw [upp_app_eq]
  have hmp := volume_preserving_piFinSuccAbove (fun _ : Fin (N + 1) => ℝ) 0
  refine (hmp.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).2 ?_
  exact (upp_integrable ha m).mul_prod h

theorem upp_integral_app {a : ℚ} (ha : 0 < a) (f g : (Fin N → ℝ) → ℂ) (m : ℕ) :
    ∫ y, FiltVar.appF f y ^ m * uppG a g y
      = (∫ x, f x ^ m * g x) / ((m : ℂ) + ((a : ℚ) : ℂ)) := by
  rw [upp_app_eq]
  have hmp := volume_preserving_piFinSuccAbove (fun _ : Fin (N + 1) => ℝ) 0
  simp only [Function.comp_def]
  rw [hmp.integral_comp' (f := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (N + 1) => ℝ) 0)
    (fun z : ℝ × (Fin N → ℝ) => ((z.1 : ℂ) ^ m * uppInd a z.1) * (f z.2 ^ m * g z.2))]
  rw [show (volume : Measure (ℝ × (Fin N → ℝ))) = (volume : Measure ℝ).prod volume from rfl,
    integral_prod_mul (fun y : ℝ => (y : ℂ) ^ m * uppInd a y) (fun x => f x ^ m * g x),
    upp_integral ha]
  ring

/-- Explicit form of `OneTerm_appendShift`. -/
theorem upp_oneTerm_append {f g : (Fin N → ℝ) → ℂ} {M : ℕ → ℂ} (h : FiltVar.OneTerm N f g M)
    {a : ℚ} (ha : 0 < a) :
    FiltVar.OneTerm (N + 1) (FiltVar.appF f) (uppG a g)
      (fun m => M m / ((m : ℂ) + ((a : ℚ) : ℂ))) where
  sa_f := by
    have := h.sa_f
    unfold FiltVar.appF
    sadef
  sa_g := by
    have := h.sa_g
    have hr := sa_rpowQ (a - 1)
    unfold uppG uppInd
    sadef
  integrable := fun m => upp_integrable_app ha (h.integrable m)
  moment := fun m => by rw [upp_integral_app ha, h.moment]

end Append

/-- Appending a variable `y ∈ (0,1)` with density `y^{a-1}` and multiplying the observable by `y`
divides the `m`-th moment by `m + a`. -/
theorem OneTerm_appendShift {N : ℕ} {f g : (Fin N → ℝ) → ℂ} {M : ℕ → ℂ} (h : FiltVar.OneTerm N f g M)
    {a : ℚ} (ha : 0 < a) :
    ∃ f' g' : (Fin (N + 1) → ℝ) → ℂ, FiltVar.OneTerm (N + 1) f' g' (fun m => M m / ((m : ℂ) + ((a : ℚ) : ℂ))) :=
  ⟨_, _, upp_oneTerm_append h ha⟩

theorem upp_exists_append {N : ℕ} {f g : (Fin N → ℝ) → ℂ} {M : ℕ → ℂ} (h : FiltVar.OneTerm N f g M)
    {a : ℚ} (ha : 0 < a) (d : ℕ) :
    ∃ f' g' : (Fin (N + d) → ℝ) → ℂ,
      FiltVar.OneTerm (N + d) f' g' (fun m => M m / ((m : ℂ) + ((a : ℚ) : ℂ)) ^ d) := by
  induction d with
  | zero => exact ⟨f, g, h.congr fun m => by simp⟩
  | succ d ih =>
    obtain ⟨f', g', h'⟩ := ih
    obtain ⟨f'', g'', h''⟩ := OneTerm_appendShift h' ha
    exact ⟨f'', g'', h''.congr fun m => by rw [pow_succ, div_div]⟩

theorem hasPres_div_shift_pow {q : ℕ} {A : ℂ} (hA : A ∈ saSpan q) {a : ℚ} (ha : 0 < a) (d : ℕ) :
    HasPres (q + d) (fun m => A / ((m : ℂ) + ((a : ℚ) : ℂ)) ^ d) := by
  induction hA using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨r, ⟨n, hn, hr⟩, rfl⟩ := hx
    obtain ⟨g, hg⟩ := FiltVar.oneTerm_of_isSARealIn hr
    obtain ⟨f', g', h'⟩ := upp_exists_append hg ha d
    exact ⟨h'.pair, fun _ => Nat.add_le_add_right hn d, fun m => h'.pair_moment m⟩
  | zero => exact ⟨emptyPair, fun i => i.elim0, fun m => by rw [emptyPair_moment]; simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨P, hP, hPm⟩ := hx
    obtain ⟨Q, hQ, hQm⟩ := hy
    refine ⟨P.add Q, fun i => ?_, fun m => by
      rw [SemialgPair.add_moment, hPm, hQm]; exact (add_div _ _ _).symm⟩
    show SemialgPair.addN P Q (finSumFinEquiv.symm i) ≤ q + d
    rcases finSumFinEquiv.symm i with a | b
    · exact hP a
    · exact hQ b
  | smul c x _ hx =>
    obtain ⟨P, hP, hPm⟩ := hx
    refine ⟨FiltVar.smulPair P c c.2, hP, fun m => ?_⟩
    rw [FiltVar.smulPair_moment, hPm]
    show _ = (c : ℂ) * x / _
    ring

theorem HasPres.add {n : ℕ} {M M' : ℕ → ℂ} (h : HasPres n M) (h' : HasPres n M') :
    HasPres n (fun m => M m + M' m) := by
  obtain ⟨P, hP, hPm⟩ := h
  obtain ⟨Q, hQ, hQm⟩ := h'
  refine ⟨P.add Q, fun i => ?_, fun m => by rw [SemialgPair.add_moment, hPm, hQm]⟩
  show SemialgPair.addN P Q (finSumFinEquiv.symm i) ≤ n
  rcases finSumFinEquiv.symm i with a | b
  · exact hP a
  · exact hQ b

theorem HasPres.mono {n n' : ℕ} {M : ℕ → ℂ} (h : HasPres n M) (hn : n ≤ n') : HasPres n' M := by
  obtain ⟨P, hP, hPm⟩ := h
  exact ⟨P, fun i => (hP i).trans hn, hPm⟩

theorem hasPres_zero (n : ℕ) : HasPres n (fun _ => 0) :=
  ⟨emptyPair, fun i => i.elim0, fun m => emptyPair_moment m⟩

/-- Upper bound in Theorem C. -/
theorem hasPres_lerch_sum {n : ℕ} (E : Finset (ℚ × ℕ)) (A : ℚ × ℕ → ℂ)
    (hE : ∀ p ∈ E, 0 < p.1 ∧ p.2 ≤ n ∧ A p ∈ saSpan (n - p.2)) :
    HasPres n (fun m => ∑ p ∈ E, A p / ((m : ℂ) + ((p.1 : ℚ) : ℂ)) ^ p.2) := by
  classical
  induction E using Finset.induction_on with
  | empty => simpa using hasPres_zero n
  | insert p E hp ih =>
    obtain ⟨h1, h2, h3⟩ := hE p (Finset.mem_insert_self p E)
    have hp' := (hasPres_div_shift_pow h3 h1 p.2).mono (by omega : n - p.2 + p.2 ≤ n)
    have := hp'.add (ih fun q hq => hE q (Finset.mem_insert_of_mem hq))
    simpa [Finset.sum_insert hp] using this

end SemialgMoments.ArithVar
