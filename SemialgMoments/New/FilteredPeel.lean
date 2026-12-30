module

public import SemialgMoments.New.FilteredTame
public import SemialgMoments.New.FilteredReduction
public import SemialgMoments.New.GatePeel

/-!
# The variable count on one chart (the filtered principal parts lemma, body of the proof)

For a chart integral `J(w) = ∫_{(0,1)^N} y^{wa+b} u^w v` the coefficient of `w^k` of the
continuation at `0` lies in `𝒮_{N+k}` (`monoUnitFilt`).  The proof is a count of variables:

* a variable `y_j` with `b_j < 0` is peeled by one Taylor step, `u^w v = u₀^w v₀ + (rest)`,
  where `u₀, v₀` are the restrictions to `y_j = 0`;
* the Taylor term integrates `y_j` out and leaves the factor `(a_j w + b_j + 1)⁻¹`: one
  variable fewer, and a pole at `0` exactly when `b_j = -1` (`FiltRep.div_X`,
  `FiltRep.div_lin`);
* the remainder in `v` is `y_j ψ_v` with `ψ_v` again an analytic semialgebraic function
  (Hadamard's lemma, `gate_peel`), so it raises `b_j` by one in the same number of variables;
* the remainder in `u^w` is `u^w - u₀^w = w (u - u₀) ∫₀¹ (u₀ + s(u - u₀))^{w-1} ds`: it costs
  one **extra** variable `s`, but carries a factor `w`, which pays for it (`FiltRep.mul_X`).
  This is the form in which "each logarithm costs one variable" enters;
* when no negative exponent is left the integral is holomorphic at `0` and its `k`-th Taylor
  coefficient is `(1/k!) ∫ (log y^a u)^k y^b v ∈ 𝒮_{N+k}` (`tameFilt`, `logCount`).
-/

@[expose] public section
noncomputable section

namespace SemialgMoments

open Polynomial Filter Topology Set MeasureTheory
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Geo
open OAI.NumberTheory.Transcendence.Rect
open Problem26.ThmZ

variable {N n : ℕ}

/-! ## The class of analytic semialgebraic functions on the closed cube -/

/-- A `Gate` function (analytic on the closed cube) which is semialgebraic on the closed cube. -/
def GateSA (v : BoxSpace N → ℝ) : Prop := Gate v ∧ ∃ V, SA ∅ V ∧ EqOn v V tile

namespace GateSA

variable {u v : BoxSpace N → ℝ}

lemma of_box (hg : Gate v) (h : ∃ V, SA ∅ V ∧ EqOn v V box) : GateSA v := by
  classical
  obtain ⟨V, hV, hEq⟩ := h
  exact ⟨hg, _, sa_tile_ext hg.cont hV hEq, fun y hy => by simp [hy]⟩

lemma box_rep (h : GateSA v) : ∃ V, SA ∅ V ∧ EqOn v V box :=
  let ⟨V, hV, hEq⟩ := h.2; ⟨V, hV, hEq.mono box_tile⟩

lemma cont (h : GateSA v) : ContinuousOn v tile := h.1.cont

lemma coord (i : Fin N) : GateSA (fun y : BoxSpace N => y i) :=
  ⟨Gate.coord i, fun y => y i, by sadef, fun _ _ => rfl⟩

lemma add (hu : GateSA u) (hv : GateSA v) : GateSA (fun y => u y + v y) := by
  obtain ⟨gu, U, hU, hEU⟩ := hu
  obtain ⟨gv, V, hV, hEV⟩ := hv
  exact ⟨gu.add gv, fun y => U y + V y, by sadef, fun y hy => by simp [hEU hy, hEV hy]⟩

lemma mul (hu : GateSA u) (hv : GateSA v) : GateSA (fun y => u y * v y) := by
  obtain ⟨gu, U, hU, hEU⟩ := hu
  obtain ⟨gv, V, hV, hEV⟩ := hv
  exact ⟨gu.mul gv, fun y => U y * V y, by sadef, fun y hy => by simp [hEU hy, hEV hy]⟩

lemma inv (hu : GateSA u) (h : ∀ y ∈ tile, u y ≠ 0) : GateSA (fun y => (u y)⁻¹) := by
  obtain ⟨gu, U, hU, hEU⟩ := hu
  exact ⟨gu.inv h, fun y => (U y)⁻¹, by sadef, fun y hy => by simp [hEU hy]⟩

/-- Composition with a map of cubes whose coordinates are `Gate` and which is semialgebraic. -/
lemma comp {m : ℕ} (hv : GateSA v) {ρ : BoxSpace m → BoxSpace N}
    (hρ : ∀ i, Gate (fun x => ρ x i)) (ht : MapsTo ρ tile tile) (hsa : SA ∅ ρ) :
    GateSA (fun x => v (ρ x)) := by
  obtain ⟨gv, V, hV, hEV⟩ := hv
  exact ⟨gv.comp hρ ht, fun x => V (ρ x), hV.comp hsa, fun x hx => hEV (ht hx)⟩

end GateSA

/-! ### The three maps of cubes -/

lemma update_eq_ite (y : BoxSpace N) (j : Fin N) :
    Function.update y j 0 = fun i => if i = j then 0 else y i := by
  funext i; simp [Function.update_apply]

lemma insertNth_eq_sum (j : Fin (n+1)) (x : BoxSpace n) :
    (Fin.insertNth j 0 x : BoxSpace (n+1)) =
      fun i => ∑ k, if j.succAbove k = i then x k else 0 := by
  funext i
  induction i using Fin.succAboveCases j with
  | x => simp [Fin.succAbove_ne]
  | p k => simp

lemma update_mem_tile {y : BoxSpace N} (hy : y ∈ tile) (j : Fin N) {s : ℝ}
    (hs : s ∈ Icc (0:ℝ) 1) : Function.update y j s ∈ tile := by
  rw [mem_tile] at hy ⊢
  intro i
  by_cases h : i = j
  · subst h; simpa using hs
  · simpa [Function.update_of_ne h] using hy i

lemma insertNth_zero_mem_tile (j : Fin (n+1)) {x : BoxSpace n} (hx : x ∈ tile) :
    (Fin.insertNth j 0 x : BoxSpace (n+1)) ∈ tile := by
  rw [mem_tile]
  intro i
  induction i using Fin.succAboveCases j with
  | x => simp
  | p k => simpa using mem_tile.mp hx k

lemma init_mem_tile {z : BoxSpace (N+1)} (hz : z ∈ tile) :
    (fun i => z (Fin.castSucc i) : BoxSpace N) ∈ tile :=
  mem_tile.mpr fun _ => mem_tile.mp hz _

namespace GateSA

variable {v : BoxSpace N → ℝ}

/-- Restriction to the face `y_j = 0`, as a function of all `N` variables. -/
lemma restr (hv : GateSA v) (j : Fin N) : GateSA (fun y => v (Function.update y j 0)) := by
  refine hv.comp (ρ := fun y => Function.update y j 0) (fun i => ?_)
    (fun y hy => update_mem_tile hy j ⟨le_rfl, zero_le_one⟩) ?_
  · by_cases h : i = j
    · subst h
      simpa using (Gate.zero (n := N))
    · simpa [Function.update_of_ne h] using Gate.coord (n := N) i
  · simp only [update_eq_ite]
    sadef

/-- Restriction to the face `y_j = 0`, as a function of the remaining variables. -/
lemma face {v : BoxSpace (n+1) → ℝ} (hv : GateSA v) (j : Fin (n+1)) :
    GateSA (fun x : BoxSpace n => v (Fin.insertNth j 0 x)) := by
  refine hv.comp (ρ := fun x => Fin.insertNth j 0 x) (fun i => ?_)
    (fun x hx => insertNth_zero_mem_tile j hx) ?_
  · induction i using Fin.succAboveCases j with
    | x => simpa using (Gate.zero (n := n))
    | p k => simpa using Gate.coord (n := n) k
  · simp only [insertNth_eq_sum]
    sadef

/-- A function of `N` variables as a function of `N + 1` variables. -/
lemma lift (hv : GateSA v) : GateSA (fun z : BoxSpace (N+1) => v (fun i => z (Fin.castSucc i))) := by
  refine hv.comp (ρ := fun z i => z (Fin.castSucc i)) (fun i => Gate.coord _)
    (fun z hz => init_mem_tile hz) ?_
  sadef

/-- **Hadamard's lemma in the class**: `v = v|_{y_j = 0} + y_j ψ` with `ψ` in the class. -/
lemma peel (hv : GateSA v) (j : Fin N) :
    ∃ ψ, GateSA ψ ∧ ∀ y ∈ tile, v y = v (Function.update y j 0) + y j * ψ y := by
  obtain ⟨ψ, hψ, hid⟩ := gate_peel hv.1 j
  obtain ⟨V, hV, hEV⟩ := hv.2
  refine ⟨ψ, GateSA.of_box hψ
    ⟨fun y => (V y - V (fun i => if i = j then 0 else y i)) / y j, by sadef, fun y hy => ?_⟩, hid⟩
  have hyj : y j ≠ 0 := (box_pos hy j).ne'
  have ht := box_tile hy
  simp only
  rw [← update_eq_ite, ← hEV ht, ← hEV (update_mem_tile ht j ⟨le_rfl, zero_le_one⟩), hid y ht]
  field_simp
  ring

end GateSA

/-! ## Integrals on the cube -/

/-- Fubini on the cube in the coordinate `j`. -/
lemma box_fubini (j : Fin (n+1)) {f : BoxSpace (n+1) → ℝ} (hf : IntegrableOn f box) :
    ∫ y in box, f y = ∫ x in box, ∫ s in Ioo (0:ℝ) 1, f (Fin.insertNth j s x) := by
  set μ : Fin (n+1) → Measure ℝ := fun _ => volume.restrict (Ioo (0:ℝ) 1) with hμ
  have hmp := measurePreserving_piFinSuccAbove μ j
  rw [IntegrableOn, volume_restrict_box] at hf
  have hg : Integrable (fun p => f ((MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) j).symm p))
      ((μ j).prod (Measure.pi fun k => μ (j.succAbove k))) := by
    have hcomp : (fun p => f ((MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) j).symm p)) ∘
        (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) j) = f := by
      funext y; simp only [Function.comp_apply, MeasurableEquiv.symm_apply_apply]
    rw [← hmp.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _), hcomp]
    exact hf
  have h1 := hmp.integral_comp' (fun p => f ((MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) j).symm p))
  simp only [MeasurableEquiv.symm_apply_apply] at h1
  have h2 : ∫ y in box, f y = ∫ x, ∫ s, f (Fin.insertNth j s x) ∂(μ j)
      ∂(Measure.pi fun k => μ (j.succAbove k)) := by
    rw [volume_restrict_box, h1, integral_prod_symm _ hg]
    rfl
  rw [h2, show (Measure.pi fun k => μ (j.succAbove k)) =
    (volume : Measure (BoxSpace n)).restrict box from volume_restrict_box.symm]

lemma mono_add_single (c : Fin N → ℝ) (j : Fin N) {y : BoxSpace N} (hy : y ∈ box) :
    mono (c + Pi.single j 1) y = mono c y * y j := by
  unfold mono
  have h1 : ∀ i, y i ^ ((c + Pi.single j 1 : Fin N → ℝ) i) =
      y i ^ c i * (if i = j then y j else 1) := by
    intro i
    rw [Pi.add_apply, Real.rpow_add (box_pos hy i)]
    by_cases h : i = j
    · subst h; simp
    · simp [h]
  simp only [h1, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, ite_true]

lemma kf_cont {u v : BoxSpace N → ℝ} (hu : ContinuousOn u tile) (hv : ContinuousOn v tile)
    (hpos : ∀ y ∈ tile, 0 < u y) (w : ℝ) : ContinuousOn (Kf u v w) tile := by
  unfold Kf
  exact (hu.rpow_const fun y hy => .inl (hpos y hy).ne').mul hv

lemma continuous_update_zero (j : Fin N) :
    Continuous (fun y : BoxSpace N => Function.update y j 0) :=
  continuous_id.update j continuous_const

/-- **A Taylor monomial integrates one variable out** and leaves the factor `(c_j + 1)⁻¹`. -/
lemma integral_face (c : Fin (n+1) → ℝ) (hc : ∀ i, -1 < c i) (j : Fin (n+1))
    {G : BoxSpace (n+1) → ℝ} (hG : ContinuousOn G tile) :
    ∫ y in box, mono c y * G (Function.update y j 0) =
      (c j + 1)⁻¹ * ∫ x in box, mono (fun k => c (j.succAbove k)) x * G (Fin.insertNth j 0 x) := by
  have hG' : ContinuousOn (fun y => G (Function.update y j 0)) tile :=
    hG.comp (continuous_update_zero j).continuousOn
      fun y hy => update_mem_tile hy j ⟨le_rfl, zero_le_one⟩
  rw [box_fubini j (integrableOn_mono_mul hc hG'), ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [mono_insertNth, Fin.update_insertNth]
  have : ∫ s in Ioo (0:ℝ) 1, s ^ c j * (∏ k, x k ^ c (j.succAbove k)) * G (Fin.insertNth j 0 x) =
      (∫ s in Ioo (0:ℝ) 1, s ^ c j) * ((∏ k, x k ^ c (j.succAbove k)) * G (Fin.insertNth j 0 x)) := by
    rw [← integral_mul_const]
    congr 1; funext s; ring
  rw [this, integral_Ioo_rpow (hc j)]
  rfl

/-- `u^w - u₀^w = w (u - u₀) ∫₀¹ (u₀ + s (u - u₀))^{w-1} ds`: the remainder of `u^w` costs one
extra variable and carries a factor `w`. -/
lemma rpow_sub_rpow_eq_integral {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (w : ℝ) :
    w * ∫ s in Ioo (0:ℝ) 1, (q - p) * (p + s * (q - p)) ^ (w - 1) = q ^ w - p ^ w := by
  have hL : ∀ s ∈ Icc (0:ℝ) 1, 0 < p + s * (q - p) := by
    intro s hs
    have : p + s * (q - p) = (1 - s) * p + s * q := by ring
    rw [this]
    rcases eq_or_lt_of_le hs.1 with h | h
    · rw [← h]; simpa using hp
    · have := mul_pos h hq
      have := mul_nonneg (sub_nonneg.mpr hs.2) hp.le
      linarith
  have hderiv : ∀ s ∈ uIcc (0:ℝ) 1, HasDerivAt (fun s : ℝ => (p + s * (q - p)) ^ w)
      (w * ((q - p) * (p + s * (q - p)) ^ (w - 1))) s := by
    intro s hs
    rw [uIcc_of_le zero_le_one] at hs
    have hb : HasDerivAt (fun s : ℝ => p + s * (q - p)) (q - p) s := by
      simpa using ((hasDerivAt_id s).mul_const (q - p)).const_add p
    have := hb.rpow_const (p := w) (Or.inl (hL s hs).ne')
    convert this using 1
    ring
  have hcont : ContinuousOn (fun s : ℝ => w * ((q - p) * (p + s * (q - p)) ^ (w - 1)))
      (uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one]
    refine continuousOn_const.mul (continuousOn_const.mul ?_)
    exact ContinuousOn.rpow_const (by fun_prop) fun s hs => .inl (hL s hs).ne'
  have hF := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
    integral_const_mul] at hF
  rw [hF]
  simp

/-! ## The Taylor step -/

/-- The interpolated unit `u₀ + s (u - u₀)` in the variables `(y, s)`, written with the
remainder `ψ` of `u` (`u - u₀ = y_j ψ`). -/
def liftU (u ψ : BoxSpace N → ℝ) (j : Fin N) (z : BoxSpace (N+1)) : ℝ :=
  u (Function.update (fun i => z (Fin.castSucc i)) j 0) +
    z (Fin.last N) * (z (Fin.castSucc j) * ψ (fun i => z (Fin.castSucc i)))

/-- The density of the extra-variable term: `v₀ ψ / (u₀ + s (u - u₀))`. -/
def liftV (u v ψ : BoxSpace N → ℝ) (j : Fin N) (z : BoxSpace (N+1)) : ℝ :=
  v (Function.update (fun i => z (Fin.castSucc i)) j 0) * ψ (fun i => z (Fin.castSucc i)) *
    (liftU u ψ j z)⁻¹

lemma insertNth_last_castSucc (s : ℝ) (y : BoxSpace N) :
    (fun i => (Fin.insertNth (Fin.last N) s y : BoxSpace (N+1)) (Fin.castSucc i)) = y := by
  funext i
  rw [← Fin.succAbove_last_apply, Fin.insertNth_apply_succAbove]

/-- **One Taylor step in the variable `y_j`**, for a fixed real `w`:
`J = (c_j + 1)⁻¹ J_face + J_{b + e_j, ψ_v} + w · J_extra`. -/
theorem peel_identity (a b : Fin (n+1) → ℤ) (j : Fin (n+1)) {u v ψu ψv : BoxSpace (n+1) → ℝ}
    (hu : ContinuousOn u tile) (hv : ContinuousOn v tile)
    (hψv : ContinuousOn ψv tile) (hpos : ∀ y ∈ tile, 0 < u y)
    (hidu : ∀ y ∈ tile, u y = u (Function.update y j 0) + y j * ψu y)
    (hidv : ∀ y ∈ tile, v y = v (Function.update y j 0) + y j * ψv y)
    (hU : ContinuousOn (liftU u ψu j) tile) (hV : ContinuousOn (liftV u v ψu j) tile)
    (hUpos : ∀ z ∈ tile, 0 < liftU u ψu j z)
    (w : ℝ) (hc : ∀ i, -1 < cexp a b w i) :
    ∫ y in box, mono (cexp a b w) y * Kf u v w y =
      (cexp a b w j + 1)⁻¹ * (∫ x in box,
          mono (cexp (fun k => a (j.succAbove k)) (fun k => b (j.succAbove k)) w) x *
            Kf (fun x => u (Fin.insertNth j 0 x)) (fun x => v (Fin.insertNth j 0 x)) w x)
      + (∫ y in box, mono (cexp a (b + Pi.single j 1) w) y * Kf u ψv w y)
      + w * ∫ z in box, mono (cexp (Fin.snoc (α := fun _ => ℤ) a 0)
            (Fin.snoc (α := fun _ => ℤ) (b + Pi.single j 1) 0) w) z *
          Kf (liftU u ψu j) (liftV u v ψu j) w z := by
  set c := cexp a b w with hc_def
  have hσt : ∀ y ∈ (tile : Set (BoxSpace (n+1))), Function.update y j 0 ∈ tile :=
    fun y hy => update_mem_tile hy j ⟨le_rfl, zero_le_one⟩
  have hσc := (continuous_update_zero j).continuousOn (s := (tile : Set (BoxSpace (n+1))))
  have hu0 : ContinuousOn (fun y => u (Function.update y j 0)) tile := hu.comp hσc hσt
  have hv0 : ContinuousOn (fun y => v (Function.update y j 0)) tile := hv.comp hσc hσt
  have hyj : ContinuousOn (fun y : BoxSpace (n+1) => y j) tile := (continuous_apply j).continuousOn
  have hsplit : ∀ y ∈ (box : Set (BoxSpace (n+1))), mono c y * Kf u v w y =
      mono c y * ((fun y => u y ^ w * v y) (Function.update y j 0)) +
        mono c y * (y j * (u y ^ w * ψv y)) +
        mono c y * (v (Function.update y j 0) * (u y ^ w - u (Function.update y j 0) ^ w)) := by
    intro y hy
    simp only [Kf]
    rw [hidv y (box_tile hy)]
    ring
  have hG : ContinuousOn (fun y => u y ^ w * v y) tile := kf_cont hu hv hpos w
  have hpw : ContinuousOn (fun y => u y ^ w) tile :=
    hu.rpow_const fun y hy => .inl (hpos y hy).ne'
  have hpw0 : ContinuousOn (fun y => u (Function.update y j 0) ^ w) tile :=
    hu0.rpow_const fun y hy => .inl (hpos _ (hσt y hy)).ne'
  have i1 : IntegrableOn (fun y => mono c y *
      ((fun y => u y ^ w * v y) (Function.update y j 0))) box :=
    integrableOn_mono_mul hc (hG.comp hσc hσt)
  have i2 : IntegrableOn (fun y => mono c y * (y j * (u y ^ w * ψv y))) box :=
    integrableOn_mono_mul hc (hyj.mul (hpw.mul hψv))
  have i3 : IntegrableOn (fun y => mono c y *
      (v (Function.update y j 0) * (u y ^ w - u (Function.update y j 0) ^ w))) box :=
    integrableOn_mono_mul hc (hv0.mul (hpw.sub hpw0))
  have i12 : IntegrableOn (fun y => mono c y *
      ((fun y => u y ^ w * v y) (Function.update y j 0)) +
        mono c y * (y j * (u y ^ w * ψv y))) box := i1.add i2
  rw [setIntegral_congr_fun open_box.measurableSet hsplit, integral_add i12 i3,
    integral_add i1 i2]
  congr 1
  · congr 1
    · -- the Taylor term
      rw [integral_face c hc j hG]
      rfl
    · -- the remainder of `v`
      refine setIntegral_congr_fun open_box.measurableSet fun y hy => ?_
      simp only [cexp_add_single, mono_add_single _ _ hy, Kf]
      ring
  · -- the remainder of `u^w`: one extra variable and a factor `w`
    set c' : Fin (n+2) → ℝ := cexp (Fin.snoc (α := fun _ => ℤ) a 0)
      (Fin.snoc (α := fun _ => ℤ) (b + Pi.single j 1) 0) w with hc'_def
    have hc'l : c' (Fin.last (n+1)) = 0 := by simp [hc'_def, cexp]
    have hc'c : ∀ k : Fin (n+1), c' (Fin.castSucc k) = (c + Pi.single j (1:ℝ) : Fin (n+1) → ℝ) k := by
      intro k
      rw [hc_def, ← cexp_add_single]
      simp [hc'_def, cexp]
    have hc'pos : ∀ i, -1 < c' i := by
      intro i
      induction i using Fin.lastCases with
      | last => rw [hc'l]; norm_num
      | cast k =>
        rw [hc'c]
        have := hc k
        by_cases h : k = j
        · subst h; simp; linarith
        · simpa [Pi.single_apply, h] using this
    have iF : IntegrableOn (fun z => mono c' z * Kf (liftU u ψu j) (liftV u v ψu j) w z) box :=
      integrableOn_mono_mul hc'pos (kf_cont hU hV hUpos w)
    rw [box_fubini (Fin.last (n+1)) iF, ← integral_const_mul]
    refine setIntegral_congr_fun open_box.measurableSet fun y hy => ?_
    have hyt := box_tile hy
    set p := u (Function.update y j 0) with hp_def
    set q := u y with hq_def
    have hp : 0 < p := hpos _ (hσt y hyt)
    have hq : 0 < q := hpos _ hyt
    have hqp : y j * ψu y = q - p := by rw [hq_def, hidu y hyt]; ring
    have hin : ∀ s ∈ Ioo (0:ℝ) 1,
        mono c' (Fin.insertNth (Fin.last (n+1)) s y) *
          Kf (liftU u ψu j) (liftV u v ψu j) w (Fin.insertNth (Fin.last (n+1)) s y) =
        (mono c y * v (Function.update y j 0)) * ((q - p) * (p + s * (q - p)) ^ (w - 1)) := by
      intro s hs
      have hzt : (Fin.insertNth (Fin.last (n+1)) s y : BoxSpace (n+2)) ∈ tile :=
        insertNth_mem_tile _ (Ioo_subset_Icc_self hs) hy
      have hLU : liftU u ψu j (Fin.insertNth (Fin.last (n+1)) s y) = p + s * (q - p) := by
        simp only [liftU, insertNth_last_castSucc, Fin.insertNth_apply_same]
        have : (Fin.insertNth (Fin.last (n+1)) s y : BoxSpace (n+2)) (Fin.castSucc j) = y j := by
          rw [← Fin.succAbove_last_apply, Fin.insertNth_apply_succAbove]
        rw [this, hqp]
      have hL : 0 < p + s * (q - p) := hLU ▸ hUpos _ hzt
      have hm : mono c' (Fin.insertNth (Fin.last (n+1)) s y) = mono c y * y j := by
        rw [mono_insertNth, hc'l, Real.rpow_zero, one_mul, ← mono_add_single c j hy]
        unfold mono
        refine Finset.prod_congr rfl fun k _ => ?_
        rw [Fin.succAbove_last_apply, hc'c]
      simp only [Kf, liftV, hLU, hm, insertNth_last_castSucc]
      rw [Real.rpow_sub_one hL.ne', ← hqp]
      field_simp
    rw [setIntegral_congr_fun measurableSet_Ioo hin, integral_const_mul,
      ← rpow_sub_rpow_eq_integral hp hq w]
    ring

/-! ## The lifted units are in the class -/

lemma GateSA.liftU {u ψ : BoxSpace N → ℝ} (hu : GateSA u) (hψ : GateSA ψ) (j : Fin N) :
    GateSA (liftU u ψ j) :=
  ((hu.restr j).lift).add
    ((GateSA.coord (Fin.last N)).mul ((GateSA.coord (Fin.castSucc j)).mul hψ.lift))

lemma liftU_pos {u ψ : BoxSpace N → ℝ} {j : Fin N} (hpos : ∀ y ∈ tile, 0 < u y)
    (hid : ∀ y ∈ tile, u y = u (Function.update y j 0) + y j * ψ y) :
    ∀ z ∈ (tile : Set (BoxSpace (N+1))), 0 < liftU u ψ j z := by
  intro z hz
  have hy := init_mem_tile hz
  have hs := mem_tile.mp hz (Fin.last N)
  have h0 := hpos _ (update_mem_tile hy j ⟨le_rfl, zero_le_one⟩)
  have h1 := hpos _ hy
  have e := hid _ hy
  have : liftU u ψ j z = (1 - z (Fin.last N)) * u (Function.update (fun i => z (Fin.castSucc i)) j 0)
      + z (Fin.last N) * u (fun i => z (Fin.castSucc i)) := by
    rw [e]; unfold liftU; ring
  rw [this]
  rcases eq_or_lt_of_le hs.1 with h | h
  · rw [← h]; simpa using h0
  · have := mul_pos h h1
    have := mul_nonneg (sub_nonneg.mpr hs.2) h0.le
    linarith

lemma GateSA.liftV {u v ψ : BoxSpace N → ℝ} (hu : GateSA u) (hv : GateSA v) (hψ : GateSA ψ)
    (j : Fin N) (hUpos : ∀ z ∈ (tile : Set (BoxSpace (N+1))), 0 < SemialgMoments.liftU u ψ j z) :
    GateSA (liftV u v ψ j) :=
  (((hv.restr j).lift).mul hψ.lift).mul ((hu.liftU hψ j).inv fun z hz => (hUpos z hz).ne')

/-! ## The count -/

lemma defect_face (b : Fin (n+1) → ℤ) {j : Fin (n+1)} (hj : b j < 0) :
    defect (fun k => b (j.succAbove k)) + 1 ≤ defect b := by
  unfold defect
  rw [Fin.sum_univ_succAbove _ j]
  have : 1 ≤ (-b j).toNat := by omega
  simp only
  omega

lemma defect_snoc (b : Fin N → ℤ) : defect (Fin.snoc (α := fun _ => ℤ) b 0) = defect b := by
  unfold defect
  rw [Fin.sum_univ_castSucc]
  simp

/-- **The variable count for a chart integral**, by induction on the total pole order
`defect b = Σ max(0, -b_i)`, simultaneously in all dimensions. -/
theorem chart_filt : ∀ (D N : ℕ) (a b : Fin N → ℤ) (u v : BoxSpace N → ℝ) (w₀ : ℝ),
    defect b ≤ D → 0 ≤ a → GateSA u → GateSA v → (∀ y ∈ tile, 0 < u y) → 0 < w₀ →
    (∀ i, -1 < w₀ * a i + b i) → FiltRep N w₀ (chartInt a b u v) := by
  intro D
  induction D with
  | zero =>
    intro N a b u v w₀ hD ha hu hv hpos hw₀ _
    exact tameFilt N a b u v w₀ ha (defect_zero (by omega)) hu.cont hv.cont hpos
      hu.box_rep hv.box_rep hw₀
  | succ D ih =>
    intro N a b u v w₀ hD ha hu hv hpos hw₀ hexp
    by_cases hb : ∃ j, b j < 0
    swap
    · push Not at hb
      exact tameFilt N a b u v w₀ ha (fun i => hb i) hu.cont hv.cont hpos
        hu.box_rep hv.box_rep hw₀
    obtain ⟨j, hj⟩ := hb
    obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by have := j.pos; omega⟩
    obtain ⟨ψu, hψu, hidu⟩ := hu.peel j
    obtain ⟨ψv, hψv, hidv⟩ := hv.peel j
    have hai : ∀ i, (0:ℝ) ≤ a i := fun i => by exact_mod_cast ha i
    have hbj : (b j : ℝ) ≤ -1 := by exact_mod_cast (show b j ≤ -1 by omega)
    have haj : (0 : ℝ) < a j := by
      by_contra h
      push Not at h
      have h1 := hexp j
      have : (a j : ℝ) = 0 := le_antisymm h (hai j)
      rw [this] at h1
      linarith
    have hD' : defect (b + Pi.single j 1) ≤ D := by have := defect_step hj; omega
    have hexp' : ∀ i, -1 < w₀ * a i + ((b + Pi.single j 1 : Fin (n+1) → ℤ) i : ℝ) := by
      intro i
      have := hexp i
      by_cases h : i = j
      · subst h; simp; linarith
      · simp [h, this]
    have hUpos := liftU_pos hpos hidu
    -- the three smaller integrals
    have R1 := ih n (fun k => a (j.succAbove k)) (fun k => b (j.succAbove k))
      (fun x => u (Fin.insertNth j 0 x)) (fun x => v (Fin.insertNth j 0 x)) w₀
      (by have := defect_face b hj; omega) (fun k => ha _) (hu.face j) (hv.face j)
      (fun x hx => hpos _ (insertNth_zero_mem_tile j hx)) hw₀ (fun k => hexp _)
    have R2 := ih (n+1) a (b + Pi.single j 1) u ψv w₀ hD' ha hu hψv hpos hw₀ hexp'
    have R3 := ih (n+2) (Fin.snoc (α := fun _ => ℤ) a 0)
      (Fin.snoc (α := fun _ => ℤ) (b + Pi.single j 1) 0) (liftU u ψu j) (liftV u v ψu j) w₀
      (by rw [defect_snoc]; exact hD')
      (by
        intro i
        induction i using Fin.lastCases with
        | last => simp
        | cast k => simpa using ha k)
      (hu.liftU hψu j) (hu.liftV hv hψu j hUpos) hUpos hw₀
      (by
        intro i
        induction i using Fin.lastCases with
        | last => simp
        | cast k => simpa using hexp' k)
    have hden : ∀ w : ℝ, w₀ ≤ w → 0 < w * a j + b j + 1 := by
      intro w hw
      have := hexp j
      nlinarith
    have key : ∀ w, w₀ ≤ w → chartInt a b u v w =
        chartInt (fun k => a (j.succAbove k)) (fun k => b (j.succAbove k))
            (fun x => u (Fin.insertNth j 0 x)) (fun x => v (Fin.insertNth j 0 x)) w /
          ((w * a j + b j + 1 : ℝ) : ℂ)
        + chartInt a (b + Pi.single j 1) u ψv w
        + (w : ℂ) * chartInt (Fin.snoc (α := fun _ => ℤ) a 0)
            (Fin.snoc (α := fun _ => ℤ) (b + Pi.single j 1) 0) (liftU u ψu j)
            (liftV u v ψu j) w := by
      intro w hw
      have hc : ∀ i, -1 < cexp a b w i := by
        intro i
        have h1 := hexp i
        have h2 := hai i
        simp only [cexp]
        nlinarith
      have h := peel_identity a b j hu.cont hv.cont hψv.cont hpos hidu hidv
        (hu.liftU hψu j).cont (hu.liftV hv hψu j hUpos).cont hUpos w hc
      simp only [chartInt]
      rw [h]
      have hne : ((w * a j + b j + 1 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (hden w hw).ne'
      push_cast
      simp only [cexp]
      push_cast at hne ⊢
      field_simp
    have R1' : FiltRep (n+1) w₀ (fun w =>
        chartInt (fun k => a (j.succAbove k)) (fun k => b (j.succAbove k))
            (fun x => u (Fin.insertNth j 0 x)) (fun x => v (Fin.insertNth j 0 x)) w /
          ((w * a j + b j + 1 : ℝ) : ℂ)) := by
      by_cases hb1 : b j = -1
      · -- a pole factor: one variable has disappeared, and the level goes up by one
        refine (R1.div_X (a j : ℚ) (by exact_mod_cast haj.ne')).congr fun w _ => ?_
        simp only [hb1]
        push_cast
        congr 2
        ring
      · -- no pole at `0`
        refine ((R1.div_lin (a j : ℚ) ((b j + 1 : ℤ) : ℚ)
          (by exact_mod_cast (show b j + 1 ≠ 0 by omega)) (fun w hw => ?_)).succ).congr
          fun w _ => ?_
        · have := hden w hw
          push_cast
          intro h0
          linarith
        · push_cast
          congr 1
          ring
    exact ((R1'.add R2).add R3.mul_X).congr fun w hw => (key w hw).symm

/-- **The variable count on one chart holds.** -/
theorem monoUnitFilt (N : ℕ) : MonoUnitFilt N := by
  intro a b u v w₀ h
  have hu := GateSA.of_box h.gate_u h.sa_u
  have hv := GateSA.of_box h.gate_v h.sa_v
  obtain ⟨p, hp, hmin⟩ := (compact_tile (n := N)).exists_isMinOn
    ⟨fun _ => 0, by simp [mem_tile]⟩ (kf_cont hu.cont hv.cont h.u_pos w₀).abs
  have hκ : 0 < |Kf u v w₀ p| :=
    abs_pos.mpr (mul_ne_zero (Real.rpow_pos_of_pos (h.u_pos _ hp) _).ne' (h.v_ne _ hp))
  have hexp : ∀ i, -1 < w₀ * a i + b i := fun i =>
    neg_one_lt_of_integrableOn hκ (fun y hy => hmin (box_tile hy)) h.integrable i
  exact chart_filt (defect b) N a b u v w₀ le_rfl h.a_nonneg hu hv h.u_pos h.w₀_pos hexp

/-- **The filtered principal parts lemma, in representation form**: for semialgebraic `t ≥ 0`
bounded and semialgebraic complex `g` in `N` variables with `t^{w₀}|g|` integrable, the Mellin
integral `w ↦ ∫ t^w g` has a continuation whose coefficient of `w^k` at `0` lies in `𝒮_{N+k}`. -/
theorem zFilt (N : ℕ) : ZFilt N := zFilt_of_monoUnitFilt (monoUnitFilt N)

end SemialgMoments

end
end
