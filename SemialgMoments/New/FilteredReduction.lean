module

public import SemialgMoments.New.FilteredJets

/-!
# The monomial reduction, as a theorem (the filtered principal parts lemma, first step)

The proof of the filtered principal parts lemma starts from the monomial reduction: a Mellin
integral `∫ r^w g` of semialgebraic data is a finite sum of chart integrals
`∫_{(0,1)^N} y^{wa+b} u(y)^w v(y) dy` and `i` times such, with `a ∈ ℕ^N`, `b ∈ ℤ^N` and `u, v`
analytic semialgebraic units on the closed cube, `u > 0`, in the **same** number `N` of variables.

That reduction rests on rectilinearisation.  It is *not* missing from the library: the vendored
cube formalisation proves rectilinearisation (`Rect.complete`) and uses it inside
`Problem26.ThmZ` to prove the cube paper's Theorem 6.5.  There it is only available woven into
the proof that the coefficients are periods (`boxRep_of_oneChartGen`, `oneChartGen_of_monoUnit`,
`zRep_of_boxRep`, all stated for the predicate `PeriodRep`).  Here the same three steps are run
for the *free* closure `MonoSum` of the chart integrals, which gives the reduction as a
standalone statement:

* `MonoSum N w₀ I`: `I` is, for `w ≥ w₀`, a finite sum of chart integrals and `i` times chart
  integrals in `N` variables.
* `MonomialReduction N` (a `Prop`): every Mellin integral of semialgebraic data in `N` variables
  is a `MonoSum`.
* `monomialReduction : MonomialReduction N` — **proved**, from `Rect.complete`.
* `MonoUnitFilt N` (a `Prop`): the variable count for one chart.
* `zFilt_of_monomialReduction`: `MonomialReduction N → MonoUnitFilt N → ZFilt N`, the reduction
  of the filtered principal parts lemma to the count on a chart.
-/

@[expose] public section
noncomputable section

namespace SemialgMoments

open Polynomial Filter Topology Set MeasureTheory
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Geo
open OAI.NumberTheory.Transcendence.Rect
open Problem26.ThmZ

variable {N : ℕ}

/-- The chart integral `J(w) = ∫_{(0,1)^N} y^{wa+b} u(y)^w v(y) dy`, as a complex number. -/
def chartInt (a b : Fin N → ℤ) (u v : BoxSpace N → ℝ) (w : ℝ) : ℂ :=
  ((∫ y in box, mono (cexp a b w) y * Kf u v w y : ℝ) : ℂ)

/-- The data of one chart of the monomial reduction: exponents `a ≥ 0`, `b`, and units `u, v`
which are `Gate` functions (analytic on the closed cube, generated from the coordinates by simple
roots of polynomial equations over `ℚ`) and semialgebraic, with `u > 0` and `v` without zeros on
the closed cube, and with the integrand integrable at `w₀`. -/
structure IsMonoChart (w₀ : ℝ) (a b : Fin N → ℤ) (u v : BoxSpace N → ℝ) : Prop where
  a_nonneg : 0 ≤ a
  gate_u : Gate u
  gate_v : Gate v
  u_pos : ∀ y ∈ tile, 0 < u y
  v_ne : ∀ y ∈ tile, v y ≠ 0
  sa_u : ∃ U, SA ∅ U ∧ EqOn u U box
  sa_v : ∃ V, SA ∅ V ∧ EqOn v V box
  w₀_pos : 0 < w₀
  integrable : IntegrableOn (fun y => mono (cexp a b w₀) y * Kf u v w₀ y) box

/-- `I` agrees, for `w ≥ w₀`, with a finite sum of chart integrals in `N` variables and `i`
times such: the free closure of the chart integrals under `0`, `+`, multiplication by `i`, and
equality on `[w₀, ∞)`. -/
inductive MonoSum (N : ℕ) (w₀ : ℝ) : (ℝ → ℂ) → Prop
  | zero : MonoSum N w₀ (fun _ => 0)
  | chart {a b : Fin N → ℤ} {u v : BoxSpace N → ℝ} (h : IsMonoChart w₀ a b u v) :
      MonoSum N w₀ (chartInt a b u v)
  | add {I J : ℝ → ℂ} : MonoSum N w₀ I → MonoSum N w₀ J → MonoSum N w₀ (fun w => I w + J w)
  | mul_I {I : ℝ → ℂ} : MonoSum N w₀ I → MonoSum N w₀ (fun w => Complex.I * I w)
  | congr {I J : ℝ → ℂ} : MonoSum N w₀ I → (∀ w, w₀ ≤ w → I w = J w) → MonoSum N w₀ J

namespace MonoSum

variable {w₀ : ℝ}

lemma sum {ι : Type*} (s : Finset ι) {I : ι → ℝ → ℂ} (h : ∀ i ∈ s, MonoSum N w₀ (I i)) :
    MonoSum N w₀ (fun w => ∑ i ∈ s, I i w) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using MonoSum.zero
  | @insert i s hi ih =>
    simp only [Finset.forall_mem_insert] at h
    simpa only [Finset.sum_insert hi] using h.1.add (ih h.2)

end MonoSum

/-- One chart in prepared form (`Ready` data) is a `MonoSum`: either it vanishes or it is a
chart integral.  This is `Problem26.ThmZ.oneChartGen_of_monoUnit` for the free closure. -/
theorem monoSum_oneChart (T H : BoxSpace N → ℝ) (C w₀ : ℝ) (hT : Ready T) (hH : Ready H)
    (hTC : ∀ y ∈ box, 0 ≤ T y ∧ T y ≤ C)
    (hT' : ∃ T', SA ∅ T' ∧ EqOn T T' box) (hH' : ∃ H', SA ∅ H' ∧ EqOn H H' box) (hw₀ : 0 < w₀)
    (hint : IntegrableOn (fun y => T y ^ w₀ * H y) box) :
    MonoSum N w₀ (fun w => ((∫ y in box, T y ^ w * H y : ℝ) : ℂ)) := by
  obtain ⟨T', hT'sa, hT'e⟩ := hT'
  obtain ⟨H', hH'sa, hH'e⟩ := hH'
  rcases hT with hT0 | ⟨a, u, hu, hun, hTu⟩
  · refine MonoSum.zero.congr fun w hw => ?_
    rw [integral_zero_of fun y hy => by rw [hT0 y hy, Real.zero_rpow (by linarith), zero_mul]]
    simp
  rcases hH with hH0 | ⟨b, v, hv, hvn, hHv⟩
  · refine MonoSum.zero.congr fun w hw => ?_
    rw [integral_zero_of fun y hy => by rw [hH0 y hy, mul_zero]]
    simp
  have upos : ∀ y ∈ tile, 0 < u y := by
    rcases sign_or connected_tile.isPreconnected hu.cont hun with hp | hn
    · exact hp
    · exfalso
      have h1 := (hTC _ half_box).1
      rw [hTu _ half_box] at h1
      have h2 := hn _ (box_tile half_box)
      nlinarith [laur_pos a (half_box (n := N))]
  have ha : 0 ≤ a := by
    by_contra hd
    have hp := (show Order a T from ⟨u, hu, hun, hTu⟩).pole hd
    exact hp.unbdd C fun y hy => by rw [abs_of_nonneg (hTC y hy).1]; exact (hTC y hy).2
  have hid : ∀ w : ℝ, ∀ y ∈ (box : Set (BoxSpace N)),
      T y ^ w * H y = mono (cexp a b w) y * Kf u v w y := by
    intro w y hy
    rw [hTu y hy, hHv y hy]
    exact rpow_laur_identity hy (upos y (box_tile hy)).le w
  have hU : ∃ U, SA ∅ U ∧ EqOn u U box := by
    have hl := sa_laur a
    refine ⟨fun y => T' y / laur a y, by sadef, fun y hy => ?_⟩
    simp only
    rw [← hT'e hy, hTu y hy, mul_div_cancel_left₀ _ (laur_pos a hy).ne']
  have hV : ∃ V, SA ∅ V ∧ EqOn v V box := by
    have hl := sa_laur b
    refine ⟨fun y => H' y / laur b y, by sadef, fun y hy => ?_⟩
    simp only
    rw [← hH'e hy, hHv y hy, mul_div_cancel_left₀ _ (laur_pos b hy).ne']
  refine (MonoSum.chart (a := a) (b := b) (u := u) (v := v)
    ⟨ha, hu, hv, upos, hvn, hU, hV, hw₀,
      hint.congr_fun (hid w₀) open_box.measurableSet⟩).congr fun w _ => ?_
  rw [chartInt, setIntegral_congr_fun open_box.measurableSet (hid w)]

/-- The real cube case, by rectilinearisation (`Rect.complete`).  This is
`Problem26.ThmZ.boxRep_of_oneChartGen` for the free closure. -/
theorem monoSum_box (t g : BoxSpace N → ℝ) (C w₀ : ℝ) (ht : SA ∅ t) (hg : SA ∅ g)
    (htC : ∀ y ∈ box, 0 ≤ t y ∧ t y ≤ C) (hw₀ : 0 < w₀)
    (hint : IntegrableOn (fun y => t y ^ w₀ * g y) box) :
    MonoSum N w₀ (fun w => ((∫ y in box, t y ^ w * g y : ℝ) : ℂ)) := by
  obtain ⟨ι, _, τ, hcov, hP⟩ := Rect.complete N ![t, g] (by
    intro i
    fin_cases i
    · simpa using ht
    · simpa using hg)
  have := Fintype.ofFinite ι
  have key : ∀ w : ℝ, w₀ ≤ w →
      ((∫ y in box, t y ^ w * g y : ℝ) : ℂ) =
        ∑ k, ((∫ y in box, (t (τ k y)) ^ w * (|jac (τ k) y| * g (τ k y)) : ℝ) : ℂ) := by
    intro w hw
    rw [cover_integral_eq_sum hcov (integrableOn_rpow_mono open_box.measurableSet
      (sa_measurable ht) htC hw₀ hw hint), Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 2
    ext y
    ring
  refine (MonoSum.sum (Finset.univ : Finset ι)
    (I := fun k w => ((∫ y in box, (t (τ k y)) ^ w * (|jac (τ k) y| * g (τ k y)) : ℝ) : ℂ))
    fun k _ => monoSum_oneChart _ _ C w₀ ?_ ?_ ?_ ?_ ?_ hw₀ ?_).congr
      fun w hw => (key w hw).symm
  · simpa [Function.comp_def] using (hP k).2 0
  · exact (hP k).1.abs.mul (by simpa [Function.comp_def] using (hP k).2 1)
  · exact fun y hy => htC _ (hcov.maps k hy)
  · exact ⟨fun y => t (τ k y), ht.comp (hcov.chart k).sa, fun _ _ => rfl⟩
  · obtain ⟨J, hJ, hEq⟩ := jac_sa_on_box (hcov.chart k)
    have hτ := (hcov.chart k).sa
    refine ⟨fun y => |J y| * g (τ k y), by sadef, fun y hy => ?_⟩
    simp only [hEq hy]
  · refine (cover_integrableOn_chart hcov hint k).congr_fun (fun y _ => ?_)
      open_box.measurableSet
    ring

/-- **The monomial reduction** (cube paper, Lemma 7.1; the first sentence of the proof
of the filtered principal parts lemma), as a statement: for semialgebraic `t ≥ 0` bounded and
complex semialgebraic `g` on `ℝ^N` with `t^{w₀}|g|` integrable, the Mellin integral `w ↦ ∫ t^w g`
is, for `w ≥ w₀`, a finite sum of chart integrals `∫_{(0,1)^N} y^{wa+b} u^w v` and `i` times such —
in the same number `N` of variables. -/
def MonomialReduction (N : ℕ) : Prop :=
  ∀ (t : (Fin N → ℝ) → ℝ) (g : (Fin N → ℝ) → ℂ) (C w₀ : ℝ),
    SA ∅ t → SA ∅ g → (∀ u, 0 ≤ t u ∧ t u ≤ C) → 0 < w₀ →
    Integrable (fun u => t u ^ w₀ * ‖g u‖) →
    MonoSum N w₀ (fun w => ∫ u, ((t u ^ w : ℝ) : ℂ) * g u)

/-- **The monomial reduction holds.**  It is not an open input: rectilinearisation is proved in
the vendored cube library (`Rect.complete`).  This is `Problem26.ThmZ.zRep_of_boxRep` for the
free closure. -/
theorem monomialReduction (N : ℕ) : MonomialReduction N := by
  classical
  intro t g C w₀ ht hg htC hw₀ hint
  obtain ⟨J, hJ, hJe⟩ := jac_sig_sa (N := N)
  have hs := sa_sig (N := N)
  set t' : BoxSpace N → ℝ := fun y => t (sig y) with ht'_def
  set gre : BoxSpace N → ℝ := fun y => if y ∈ box then |J y| * (g (sig y)).re else 0
    with hgre_def
  set gim : BoxSpace N → ℝ := fun y => if y ∈ box then |J y| * (g (sig y)).im else 0
    with hgim_def
  have ht' : SA ∅ t' := ht.comp hs
  have hgre : SA ∅ gre := by
    simp only [hgre_def, box, mem_univ_pi, mem_Ioo]
    sadef
  have hgim : SA ∅ gim := by
    simp only [hgim_def, box, mem_univ_pi, mem_Ioo]
    sadef
  have htC' : ∀ y ∈ (box : Set (BoxSpace N)), 0 ≤ t' y ∧ t' y ≤ C := fun y _ => htC _
  have hmt := sa_measurable ht
  have hmg := sa_measurable_complex hg
  have hintC : ∀ w, w₀ ≤ w → IntegrableOn
      (fun y => |jac sig y| • (((t' y ^ w : ℝ) : ℂ) * g (sig y))) box := by
    intro w hw
    exact (integrable_sig_iff _).mp
      (integrable_rpow_mono_complex hmt hmg.aestronglyMeasurable htC hw₀ hw hint)
  have hre : ∀ w : ℝ, ∀ y ∈ (box : Set (BoxSpace N)),
      (|jac sig y| • (((t' y ^ w : ℝ) : ℂ) * g (sig y))).re = t' y ^ w * gre y := by
    intro w y hy
    simp [hgre_def, hy, hJe hy, Complex.mul_re]
    ring
  have him : ∀ w : ℝ, ∀ y ∈ (box : Set (BoxSpace N)),
      (|jac sig y| • (((t' y ^ w : ℝ) : ℂ) * g (sig y))).im = t' y ^ w * gim y := by
    intro w y hy
    simp [hgim_def, hy, hJe hy, Complex.mul_im]
    ring
  have key : ∀ w, w₀ ≤ w → ∫ u, ((t u ^ w : ℝ) : ℂ) * g u =
      ((∫ y in box, t' y ^ w * gre y : ℝ) : ℂ) +
        Complex.I * ((∫ y in box, t' y ^ w * gim y : ℝ) : ℂ) := by
    intro w hw
    rw [integral_sig]
    apply Complex.ext
    · have h := integral_re (hintC w hw)
      simp only [RCLike.re_to_complex] at h
      rw [← h, setIntegral_congr_fun open_box.measurableSet (hre w)]
      simp
    · have h := integral_im (hintC w hw)
      simp only [RCLike.im_to_complex] at h
      rw [← h, setIntegral_congr_fun open_box.measurableSet (him w)]
      simp
  have hbase : IntegrableOn (fun y => |jac sig y| * (t' y ^ w₀ * ‖g (sig y)‖)) box := by
    simpa [smul_eq_mul] using (integrable_sig_iff (fun u => t u ^ w₀ * ‖g u‖)).mp hint
  have hmt' : Measurable t' := sa_measurable ht'
  have hpart : ∀ (k : BoxSpace N → ℝ), SA ∅ k →
      (∀ y ∈ (box : Set (BoxSpace N)), |k y| ≤ |jac sig y| * ‖g (sig y)‖) →
      IntegrableOn (fun y => t' y ^ w₀ * k y) box := by
    intro k hk hkb
    refine Integrable.mono' hbase
      ((hmt'.pow_const w₀).mul (sa_measurable hk)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem open_box.measurableSet] with y hy
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg (htC _).1 _)]
    have h0 : 0 ≤ t' y ^ w₀ := Real.rpow_nonneg (htC _).1 _
    calc t' y ^ w₀ * |k y| ≤ t' y ^ w₀ * (|jac sig y| * ‖g (sig y)‖) :=
          mul_le_mul_of_nonneg_left (hkb y hy) h0
      _ = |jac sig y| * (t' y ^ w₀ * ‖g (sig y)‖) := by ring
  have hire : IntegrableOn (fun y => t' y ^ w₀ * gre y) box := hpart gre hgre fun y hy => by
    simp only [hgre_def, hy, ite_true, abs_mul, abs_abs, ← hJe hy]
    exact mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (abs_nonneg _)
  have hiim : IntegrableOn (fun y => t' y ^ w₀ * gim y) box := hpart gim hgim fun y hy => by
    simp only [hgim_def, hy, ite_true, abs_mul, abs_abs, ← hJe hy]
    exact mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm _) (abs_nonneg _)
  exact ((monoSum_box t' gre C w₀ ht' hgre htC' hw₀ hire).add
    ((monoSum_box t' gim C w₀ ht' hgim htC' hw₀ hiim).mul_I)).congr
    fun w hw => (key w hw).symm

/-! ## Reduction of the count to one chart -/

/-- **The variable count on one chart** (the body of the proof of the filtered principal parts
lemma): a chart integral in `N` variables has a continuation whose coefficient of `w^k` at `0` lies
in `𝒮_{N+k}`; in particular the coefficient of `w^{-j}` lies in `𝒮_{N-j}`. -/
def MonoUnitFilt (N : ℕ) : Prop :=
  ∀ (a b : Fin N → ℤ) (u v : BoxSpace N → ℝ) (w₀ : ℝ), IsMonoChart w₀ a b u v →
    FiltRep N w₀ (chartInt a b u v)

/-- **The filtered principal parts lemma in representation form**: the Mellin integral of
semialgebraic data in `N` variables has a continuation whose coefficient of `w^k` at `0` lies in
`𝒮_{N+k}`. -/
def ZFilt (N : ℕ) : Prop :=
  ∀ (t : (Fin N → ℝ) → ℝ) (g : (Fin N → ℝ) → ℂ) (C w₀ : ℝ),
    SA ∅ t → SA ∅ g → (∀ u, 0 ≤ t u ∧ t u ≤ C) → 0 < w₀ →
    Integrable (fun u => t u ^ w₀ * ‖g u‖) →
    FiltRep N w₀ (fun w => ∫ u, ((t u ^ w : ℝ) : ℂ) * g u)

theorem I_mem_Qbar : Complex.I ∈ Problem26.KZ.Qbar := by
  rw [mem_algebraicClosure_iff]
  exact (Complex.isIntegral_I ℚ).isAlgebraic

theorem MonoSum.filtRep {w₀ : ℝ} {I : ℝ → ℂ} (hC : MonoUnitFilt N) (h : MonoSum N w₀ I) :
    FiltRep N w₀ I := by
  induction h with
  | zero => exact FiltRep.zero
  | chart h => exact hC _ _ _ _ _ h
  | add _ _ ih₁ ih₂ => exact ih₁.add ih₂
  | mul_I _ ih => exact ih.const_mul I_mem_Qbar
  | congr _ h ih => exact ih.congr h

/-- **The filtered principal parts lemma from the monomial reduction and the count on a chart.**
The first hypothesis is a theorem (`monomialReduction`); it is kept as an argument to display the
logical structure of the proof. -/
theorem zFilt_of_monomialReduction (hR : MonomialReduction N) (hC : MonoUnitFilt N) : ZFilt N :=
  fun t g C w₀ ht hg htC hw₀ hint => (hR t g C w₀ ht hg htC hw₀ hint).filtRep hC

/-- The filtered principal parts lemma from the count on a chart alone. -/
theorem zFilt_of_monoUnitFilt (hC : MonoUnitFilt N) : ZFilt N :=
  zFilt_of_monomialReduction (monomialReduction N) hC

end SemialgMoments

end
end
