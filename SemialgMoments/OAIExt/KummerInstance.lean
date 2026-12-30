module

public import SemialgMoments.OAIExt.LogPeriods
public import SemialgMoments.New.KummerLog

/-!
# An unconditional Kummer system, and `(log q)/π ∉ 𝒫` for rational `q`

`New/KummerLog.lean` proves the Kummer criterion conditionally: *if* a geometric
system of Kummer shape exists for `log α`, then `log α ∉ π·𝒫`.  At the time it was
written no such system could be built, because the OAI subset vendored in
`cube_moments` contains no explicitly constructed geometric system carrying a
logarithm.  `OAIExt` restores that construction, and this file instantiates it.

## What is built

For a positive rational `a ≠ 1` we form the single-mark data

* `marks1 a = ![a]`, a one-element family of units of `ℚ`;
* `logs1 a = ![log a]`, a choice of logarithms for it (`Choice`);

and feed it to the *general* `Choice.exists_frames`, obtaining a frame `r` on the
cell `𝔾ₘ` marked at `{1, a}` with `r.hsys.dual = system (logs1 a)`.  Because
`Option (Fin 1)` has two elements, `r.hsys` is a **rank-two** geometric system,
and its comparison matrix and Hodge cocharacter have exactly the Kummer shape:

  `(P⁻¹) (some 0) none = log a`,  `(P⁻¹) none none = 2πi`,
  `T(t,1) (some 0) (some 0) = 1`, `T(t,1) (some 0) none = c·(1-t)`,  `c = -log a/2πi`.

Note the index convention: the Kummer-shaped system is the **dual** of `system logs`
(`glDual` is an involution, `glDual_glDual` is `rfl`), with `some 0` playing the role
of index `0` and `none` that of index `1`.

`ExhibitsAt` quantifies over an arbitrary finite index type, so the profile argument
of `New/KummerLog.lean` is replayed here directly at `Option (Fin 1)`; no reindexing
to `Fin 2`, and no new lemma about `HGeometric`, is needed.

## Scope

The base field is `qbar` itself, so the marks range over **all** non-zero algebraic
numbers, not just the rationals.  Taking `k = qbar` is what makes this work: the
geometricity of the frame needs `LandsIn s qbar`, which for `s = algebraMap qbar ℂ`
is just `LandsIn.val`.  `Choice` asks only for `exp (logs i) = s (marks i)`, and every
non-zero complex number has a logarithm, so the principal branch serves.

The arithmetic side needs `α` not to be a root of unity, and that hypothesis is sharp:
if `α^n = 1` then `log α / 2πi` is rational and fixed by every automorphism of `ℂ`, so
the criterion has nothing to say (`log(-1)/2πi = 1/2`).

* `log_not_piP_alg` — `(log α)/π ∉ 𝒫` for every algebraic `α` that is not a root of unity;
* `log_not_piP_rat`, `log_two_not_piP` — the rational case in terms of `Real.log`, so
  `(log 2)/π ∉ 𝒫`, answering Question 2 for the density `1/(1+x)` on `[0,1]`.

No use is made of Hypothesis (O): the orbit input is the OAI comparison theorem.
-/

@[expose] public section
noncomputable section

namespace SemialgMoments.OAIExt

open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.KZ
open OAI.NumberTheory.Transcendence.KZ.Degree
open OAI.NumberTheory.Transcendence.MumfordTate
open OAI.NumberTheory.Transcendence.MumfordTate.Example
open Groups Matrix Cell AlgebraicGeometry
open SemialgMoments

/-! ## The single-mark data

The base field is `qbar`, the algebraic closure of `ℚ` in `ℂ`.  Taking it as the base
is what makes the general case work: `Cell.Frames.hsys_geometric` needs `LandsIn s qbar`,
and for `s = algebraMap qbar ℂ` that is `LandsIn.val`, available with no further input.
-/

/-- The one-element family of marks `{α}`. -/
def marksA (α : qbarˣ) : Fin 1 → qbarˣ := ![α]

/-- The principal branch supplies a logarithm. -/
def logsA (α : qbarˣ) : Fin 1 → ℂ := ![Complex.log ((α : qbar) : ℂ)]

lemma coe_ne_zero (α : qbarˣ) : ((α : qbar) : ℂ) ≠ 0 := by
  simp [(map_ne_zero (algebraMap qbar ℂ)).mpr α.ne_zero]

def choiceA (α : qbarˣ) : Choice (algebraMap qbar ℂ) (marksA α) where
  logs := logsA α
  exp_logs i := by
    fin_cases i
    simp only [marksA, logsA, Matrix.cons_val_fin_one]
    exact Complex.exp_log (coe_ne_zero α)

/-- **The geometric system.**  For every non-zero algebraic `α`, a rank-two geometric
system whose dual is the single-mark logarithm system. -/
theorem exists_kummerA (α : qbarˣ) :
    ∃ X : HSys (Option (Fin 1)), HGeometric X ∧ X.dual = system (logsA α) := by
  have : DlogTheory := MumfordTate.Example.DlogTheory.assembled
  have : MumfordTate.ArchTheory := MumfordTate.ArchTheory.assembled
  obtain ⟨r, hw, hr⟩ := (choiceA α).exists_frames
  exact ⟨r.hsys, r.hsys_geometric LandsIn.val, hr⟩

/-! ## Reading off the Kummer shape -/

section Entries
variable (logs : Fin 1 → ℂ)

/-- The comparison matrix of a system dual to `system logs` is the transpose. -/
lemma dualP (X : HSys (Option (Fin 1))) (h : X.dual = system logs) (i j) :
    (X.P⁻¹).val i j = shape tatePeriod logs j i := by
  have hX : X = (system logs).dual := by rw [← h, RSys.dual_dual]
  rw [hX]
  show ((glDual ((system logs).P))⁻¹).val i j = _
  rw [glDual_inv_val]
  rfl

/-- Likewise for the Hodge cocharacter. -/
lemma dualT (X : HSys (Option (Fin 1))) (h : X.dual = system logs) (t : ℂˣ) (i j) :
    (X.T (t, 1)).val i j = ((((system logs).T (t, 1))⁻¹).val) j i := by
  have hX : X = (system logs).dual := by rw [← h, RSys.dual_dual]
  rw [hX]
  show ((glDual ((system logs).T (t,1)))).val i j = _
  rw [glDual_val]
  rfl

lemma Tinv (t : ℂˣ) :
    (((system logs).T (t, 1))⁻¹)
      = element t (-((t : ℂ) • (((t : ℂ)⁻¹ - 1) • (tatePeriod⁻¹ • logs)))) := by
  rw [show ((t, 1) : HT) = (t, 1) from rfl, system_T, element_inv]
  congr 1
  · simp
  · congr 1
    simp

lemma P_some_none (X : HSys (Option (Fin 1))) (h : X.dual = system logs) :
    (X.P⁻¹).val (some 0) none = logs 0 := by
  rw [dualP logs X h]; rfl

lemma P_none_none (X : HSys (Option (Fin 1))) (h : X.dual = system logs) :
    (X.P⁻¹).val none none = tatePeriod := by
  rw [dualP logs X h]; rfl

lemma T_some_some (X : HSys (Option (Fin 1))) (h : X.dual = system logs) (t : ℂˣ) :
    (X.T (t, 1)).val (some 0) (some 0) = 1 := by
  rw [dualT logs X h, Tinv, element_val]; rfl

lemma T_some_none (X : HSys (Option (Fin 1))) (h : X.dual = system logs) (t : ℂˣ) :
    (X.T (t, 1)).val (some 0) none = (-logs 0 / tatePeriod) * (1 - (t : ℂ)) := by
  rw [dualT logs X h, Tinv, element_val]
  show (-((t : ℂ) • (((t : ℂ)⁻¹ - 1) • (tatePeriod⁻¹ • logs)))) 0 = _
  have ht : (t : ℂ) ≠ 0 := t.ne_zero
  simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
  field_simp

end Entries

/-! ## The Kummer shape is realised -/

/-- **`IsKummerShape` is inhabited.**  The rank-two geometric system of `exists_kummerA` has
Kummer shape at the indices `some 0`, `none`.  This is what `New/KummerLog.lean` carried as an
unverified hypothesis; the profile computation there now runs on a system that exists. -/
theorem isKummerShape_kummerA (α : qbarˣ) :
    ∃ X : HSys (Option (Fin 1)),
      IsKummerShape HGeometric (Complex.log ((α : qbar) : ℂ)) tatePeriod
        (-(Complex.log ((α : qbar) : ℂ)) / tatePeriod) (some 0) none X := by
  obtain ⟨X, hgeo, hdual⟩ := exists_kummerA α
  have hl : logsA α 0 = Complex.log ((α : qbar) : ℂ) := rfl
  exact ⟨X,
    { ne := by simp
      univ := by decide
      geo := hgeo
      period_01 := hl ▸ P_some_none (logsA α) X hdual
      period_11 := P_none_none (logsA α) X hdual
      act_00 := fun t => T_some_some (logsA α) X hdual t
      act_01 := fun t => hl ▸ T_some_none (logsA α) X hdual t }⟩

/-! ## The arithmetic input -/

/-- `l + σ(-l/w)·w ≠ 0` says exactly that `σ` moves `l/w`. -/
lemma hne_of_sigma {l w : ℂ} (hw : w ≠ 0) (σ : GalC) (hσ : σ (l / w) ≠ l / w) :
    l + σ (-l / w) * w ≠ 0 := by
  intro hzero
  apply hσ
  have hneg : σ (-l / w) = -σ (l / w) := by
    rw [show (-l / w : ℂ) = -(l / w) by ring, map_neg]
  rw [hneg] at hzero
  field_simp at hzero ⊢
  linear_combination -hzero

/-- If `log a / 2πi` were rational, `a` would be a root of unity. -/
lemma exists_sigmaA {a : ℂ} (ha : a ≠ 0) (hroot : ∀ n : ℕ, 0 < n → a ^ n ≠ 1) :
    ∃ σ : GalC, σ (Complex.log a / tatePeriod) ≠ Complex.log a / tatePeriod := by
  refine exists_galC_ne (fun q hq => ?_)
  have hw : tatePeriod ≠ 0 := tatePeriod_ne_zero
  have hlog : Complex.log a = (q : ℂ) * tatePeriod := by
    field_simp at hq
    linear_combination hq
  refine hroot q.den q.den_pos ?_
  have hpow : a ^ q.den = Complex.exp ((q.den : ℂ) * Complex.log a) := by
    rw [Complex.exp_nat_mul, Complex.exp_log ha]
  rw [hpow, hlog]
  have h : q * (q.den : ℚ) = (q.num : ℚ) := Rat.mul_den_eq_num q
  have h' : (q : ℂ) * (q.den : ℂ) = (q.num : ℂ) := by
    exact_mod_cast congrArg (fun x : ℚ => (x : ℂ)) h
  have hnum : (q.den : ℂ) * ((q : ℂ) * tatePeriod) = (q.num : ℂ) * tatePeriod := by
    rw [← mul_assoc, mul_comm ((q.den : ℂ)) ((q : ℂ)), h']
  rw [hnum, tatePeriod]
  exact Complex.exp_int_mul_two_pi_mul_I q.num

/-! ## The conclusion -/

/-- **`log α ∉ π·𝒫`** whenever no positive power of `α` is `1`. -/
theorem log_not_piP_of_no_root (α : qbarˣ)
    (hroot : ∀ n : ℕ, 0 < n → ((α : qbar) : ℂ) ^ n ≠ 1) :
    ¬ piP (Complex.log ((α : qbar) : ℂ)) := by
  obtain ⟨X, hX⟩ := isKummerShape_kummerA α
  obtain ⟨σ, hσ⟩ := exists_sigmaA (coe_ne_zero α) hroot
  exact hX.not_piP σ (hne_of_sigma tatePeriod_ne_zero σ hσ)

lemma not_root_of_unity {α : qbarˣ} (h : ¬ IsOfFinOrder α) (n : ℕ) (hn : 0 < n) :
    ((α : qbar) : ℂ) ^ n ≠ 1 := by
  intro he
  apply h
  rw [isOfFinOrder_iff_pow_eq_one]
  refine ⟨n, hn, ?_⟩
  have hv : ((α ^ n : qbarˣ) : qbar) = 1 := by
    apply (algebraMap qbar ℂ).injective
    push_cast
    simpa using he
  exact Units.val_eq_one.mp hv

/-- **`(log α)/π` is not a Kontsevich–Zagier period**, for every algebraic `α` that is
not a root of unity. -/
theorem log_not_piP_alg (α : qbarˣ) (hα : ¬ IsOfFinOrder α) :
    ¬ piP (Complex.log ((α : qbar) : ℂ)) :=
  log_not_piP_of_no_root α (not_root_of_unity hα)

/-! ### The rational case, in terms of the real logarithm -/

/-- A non-zero rational, as a unit of `qbar`. -/
def ratUnit (q : ℚ) (hq : q ≠ 0) : qbarˣ :=
  Units.mk0 (algebraMap ℚ qbar q) (by simpa using hq)

@[simp] lemma coe_ratUnit (q : ℚ) (hq : q ≠ 0) :
    ((ratUnit q hq : qbar) : ℂ) = (q : ℂ) := by
  simp [ratUnit]

/-- **`(log q)/π` is not a Kontsevich–Zagier period**, for every rational `q > 0`, `q ≠ 1`. -/
theorem log_not_piP_rat (q : ℚ) (hq : 0 < q) (hq1 : q ≠ 1) :
    ¬ piP ((Real.log (q : ℝ) : ℝ) : ℂ) := by
  have hq0 : q ≠ 0 := hq.ne'
  have hqr : (0 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq.le
  have hlog : ((Real.log (q : ℝ) : ℝ) : ℂ) = Complex.log ((ratUnit q hq0 : qbar) : ℂ) := by
    rw [coe_ratUnit, show ((q : ℂ)) = (((q : ℝ)) : ℂ) by push_cast; ring]
    exact Complex.ofReal_log hqr
  rw [hlog]
  refine log_not_piP_of_no_root _ (fun n hn he => ?_)
  rw [coe_ratUnit] at he
  have hqn : (q : ℚ) ^ n = 1 := by exact_mod_cast he
  rcases lt_trichotomy q 1 with hl | hl | hl
  · exact absurd hqn (by have := pow_lt_one₀ hq.le hl hn.ne'; linarith)
  · exact hq1 hl
  · exact absurd hqn (by have := one_lt_pow₀ hl hn.ne'; linarith)

/-- **The hypothesis of `log_not_piP_of_kummerShape` is satisfiable.**  For every rational
`q > 0`, `q ≠ 1` there really is a Kummer-shaped geometric system with period `log q`, Tate
period `2πi` and splitting constant `-log q/(2πi)`.  So the conditional §2 statements of
`New/KummerLog.lean` are **not vacuous**: `log_not_piP_of_kummerShape` applies. -/
theorem kummerShape_exists_rat (q : ℚ) (hq : 0 < q) (hq1 : q ≠ 1) :
    ∃ (n : Type) (_ : DecidableEq n) (_ : Fintype n) (i j : n) (X : HSys n),
      IsKummerShape HGeometric ((Real.log (q : ℝ) : ℝ) : ℂ)
        (2 * (Real.pi : ℂ) * Complex.I)
        (-((Real.log (q : ℝ) : ℝ) : ℂ) / (2 * (Real.pi : ℂ) * Complex.I)) i j X := by
  have hq0 : q ≠ 0 := hq.ne'
  have hqr : (0 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq.le
  have hlog : ((Real.log (q : ℝ) : ℝ) : ℂ) = Complex.log ((ratUnit q hq0 : qbar) : ℂ) := by
    rw [coe_ratUnit, show ((q : ℂ)) = (((q : ℝ)) : ℂ) by push_cast; ring]
    exact Complex.ofReal_log hqr
  obtain ⟨X, hX⟩ := isKummerShape_kummerA (ratUnit q hq0)
  exact ⟨Option (Fin 1), inferInstance, inferInstance, some 0, none, X, by
    rw [hlog, show (2 * (Real.pi : ℂ) * Complex.I) = tatePeriod from rfl]
    exact hX⟩

/-- The two statements agree: running the §2 criterion on the system just built gives back
`log_not_piP_rat`. -/
theorem log_not_piP_rat' (q : ℚ) (hq : 0 < q) (hq1 : q ≠ 1) :
    ¬ piP ((Real.log (q : ℝ) : ℝ) : ℂ) :=
  log_not_piP_of_kummerShape (α := (q : ℝ)) (by exact_mod_cast hq)
    (by exact_mod_cast hq1) (kummerShape_exists_rat q hq hq1)

/-- `(log 2)/π ∉ 𝒫`. -/
theorem log_two_not_piP : ¬ piP ((Real.log 2 : ℝ) : ℂ) := by
  have h := log_not_piP_rat 2 (by norm_num) (by norm_num)
  simpa using h

/-- **Mass consequence.**  A semialgebraic pair whose mass is `log q` has infinitely many
non-zero moments. -/
theorem moments_ne_zero_of_mass_log (P : SemialgPair) (q : ℚ) (hq : 0 < q) (hq1 : q ≠ 1)
    (hmass : P.mass {0}ᶜ = ((Real.log (q : ℝ) : ℝ) : ℂ)) :
    ∀ m₀, ∃ m ≥ m₀, P.moment m ≠ 0 :=
  moments_ne_zero_of_not_piP P (hmass ▸ log_not_piP_rat q hq hq1)

end SemialgMoments.OAIExt
