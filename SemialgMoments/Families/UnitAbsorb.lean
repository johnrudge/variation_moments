module

public import SemialgMoments.Families.AnaInverse
public import SemialgMoments.Families.CoordSubst

/-!
# Absorbing the dependence of the unit on one monomial coordinate

For `u = x^d g(x)` with `g > 0` analytic near the closed cube and
`|x_j ∂_j g| ≤ g/2` on the cube (`d_j ≥ 1`), the substitution
`z_j = ψ(x) = x_j (g(x)/g(x|_{x_j=1}))^{1/d_j}` turns `u` into `z^d g(z|_{z_j=1})`, a unit which no
longer depends on `z_j`, and turns a locally analytic weight into a locally analytic weight.
-/

@[expose] public section
noncomputable section

open Complex Filter Topology Set MeasureTheory Function
open OAI.NumberTheory.Transcendence Geo Rect Problem26
open SemialgMoments.Ana
open scoped ContDiff

namespace SemialgMoments.ArithVar

variable {N : ℕ}

theorem analyticAt_update (j : Fin N) (c : ℝ) (x : BoxSpace N) :
    AnalyticAt ℝ (fun y : BoxSpace N => update y j c) x := by
  refine AnalyticAt.pi fun i => ?_
  by_cases h : i = j
  · subst h; simp only [update_self]; exact analyticAt_const
  · simp only [update_of_ne h]
    exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => ℝ) i).analyticAt x

theorem update_mem_tile {x : BoxSpace N} (hx : x ∈ tile) (j : Fin N) {c : ℝ}
    (hc : c ∈ Icc (0 : ℝ) 1) : update x j c ∈ tile := by
  refine mem_tile.2 fun i => ?_
  rcases eq_or_ne i j with rfl | h
  · rwa [update_self]
  · rw [update_of_ne h]; exact mem_tile.1 hx i

theorem insertNth_mem_tile {n : ℕ} (j : Fin (n + 1)) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    {y : BoxSpace n} (hy : y ∈ box) : j.insertNth t y ∈ tile := by
  refine mem_tile.2 fun i => ?_
  refine Fin.succAboveCases j ?_ (fun k => ?_) i
  · rwa [Fin.insertNth_apply_same]
  · rw [Fin.insertNth_apply_succAbove]; exact Ioo_subset_Icc_self ((mem_box.1 hy) k)

section Absorb

variable (j : Fin N) (dj : ℝ) (g : BoxSpace N → ℝ)

/-- The log-ratio. -/
def lr (x : BoxSpace N) : ℝ := (Real.log (g x) - Real.log (g (update x j 1))) / dj

/-- The new coordinate. -/
def psi (x : BoxSpace N) : ℝ := x j * Real.exp (lr j dj g x)

/-- The substitution. -/
def Psi (x : BoxSpace N) : BoxSpace N := update x j (psi j dj g x)

/-- The partial derivative of `g`. -/
def pd (x : BoxSpace N) : ℝ := fderiv ℝ g x (Pi.single j 1)

/-- The Jacobian `∂_j ψ`. -/
def Dj (x : BoxSpace N) : ℝ := Real.exp (lr j dj g x) * (1 + x j * pd j g x / (dj * g x))

/-- The domain where everything is analytic. -/
def Odom (O : Set (BoxSpace N)) : Set (BoxSpace N) := O ∩ (fun x => update x j 1) ⁻¹' O

/-- Hypotheses on the unit. -/
structure AbsHyp (O : Set (BoxSpace N)) : Prop where
  isOpen : IsOpen O
  sub : tile ⊆ O
  ana : AnalyticOnNhd ℝ g O
  pos : ∀ x ∈ O, 0 < g x
  dj1 : 1 ≤ dj
  small : ∀ x ∈ tile, |x j * pd j g x| ≤ g x / 2

variable {j dj g} {O : Set (BoxSpace N)} (H : AbsHyp j dj g O)
include H

theorem AbsHyp.isOpen_Odom : IsOpen (Odom j O) :=
  H.isOpen.inter (H.isOpen.preimage (continuous_id.update j continuous_const))

theorem AbsHyp.sub_Odom : tile ⊆ Odom j O := fun x hx =>
  ⟨H.sub hx, H.sub (update_mem_tile hx j (right_mem_Icc.2 zero_le_one))⟩

theorem AbsHyp.dj_pos : 0 < dj := lt_of_lt_of_le one_pos H.dj1

theorem AbsHyp.ana_lr {x : BoxSpace N} (hx : x ∈ Odom j O) : AnalyticAt ℝ (lr j dj g) x := by
  have h1 : AnalyticAt ℝ (fun y => Real.log (g y)) x :=
    (Real.contDiffAt_log (n := ω).2 (H.pos x hx.1).ne').analyticAt.comp (H.ana x hx.1)
  have h3 : AnalyticAt ℝ (fun y => g (update y j 1)) x :=
    AnalyticAt.comp (f := fun y => update y j 1) (H.ana _ hx.2) (analyticAt_update j 1 x)
  have hlog : AnalyticAt ℝ Real.log (g (update x j 1)) :=
    (Real.contDiffAt_log (n := ω).2 (H.pos _ hx.2).ne').analyticAt
  have h2 : AnalyticAt ℝ (fun y => Real.log (g (update y j 1))) x :=
    AnalyticAt.comp (g := Real.log) (f := fun y => g (update y j 1)) hlog h3
  exact (h1.sub h2).div_const

theorem AbsHyp.ana_psi {x : BoxSpace N} (hx : x ∈ Odom j O) : AnalyticAt ℝ (psi j dj g) x :=
  ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => ℝ) j).analyticAt x).mul
    (analyticAt_rexp.comp (H.ana_lr hx))

theorem AbsHyp.ana_Psi {x : BoxSpace N} (hx : x ∈ Odom j O) : AnalyticAt ℝ (Psi j dj g) x := by
  refine AnalyticAt.pi fun i => ?_
  by_cases h : i = j
  · subst h; simp only [Psi, update_self]; exact H.ana_psi hx
  · simp only [Psi, update_of_ne h]
    exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => ℝ) i).analyticAt x

theorem AbsHyp.ana_Dj {x : BoxSpace N} (hx : x ∈ Odom j O) : AnalyticAt ℝ (Dj j dj g) x := by
  have hpd : AnalyticAt ℝ (pd j g) x :=
    ((ContinuousLinearMap.apply ℝ ℝ (Pi.single j (1 : ℝ) : BoxSpace N)).analyticAt _).comp
      (H.ana.fderiv x hx.1)
  have hden : AnalyticAt ℝ (fun y => dj * g y) x := analyticAt_const.mul (H.ana x hx.1)
  refine (analyticAt_rexp.comp (H.ana_lr hx)).mul (analyticAt_const.add ?_)
  exact (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => ℝ) j).analyticAt x).mul
    hpd).div hden (mul_pos H.dj_pos (H.pos x hx.1)).ne'

theorem AbsHyp.hasDerivAt_g {x : BoxSpace N} (hx : x ∈ Odom j O) :
    HasDerivAt (fun t => g (update x j t)) (pd j g x) (x j) := by
  have h2 : HasFDerivAt g (fderiv ℝ g x) (update x j (x j)) := by
    rw [update_eq_self]; exact (H.ana x hx.1).differentiableAt.hasFDerivAt
  exact h2.comp_hasDerivAt (x j) (hasDerivAt_update x j (x j))

theorem AbsHyp.hasDerivAt_psi {x : BoxSpace N} (hx : x ∈ Odom j O) :
    HasDerivAt (fun t => psi j dj g (update x j t)) (Dj j dj g x) (x j) := by
  have hfun : (fun t => psi j dj g (update x j t)) = fun t =>
      t * Real.exp ((Real.log (g (update x j t)) - Real.log (g (update x j 1))) / dj) := by
    funext t; simp only [psi, lr, update_idem, update_self]
  rw [hfun]
  have hne : g (update x j (x j)) ≠ 0 := by rw [update_eq_self]; exact (H.pos x hx.1).ne'
  have := (hasDerivAt_id (x j)).mul
    ((((H.hasDerivAt_g hx).log hne).sub_const (Real.log (g (update x j 1)))).div_const dj).exp
  refine HasDerivAt.congr_deriv this ?_
  rw [update_eq_self]
  simp only [id, Dj, lr]
  have h1 := (H.pos x hx.1).ne'
  have h2 := H.dj_pos.ne'
  field_simp

theorem AbsHyp.hasDerivAt_psi' {x : BoxSpace N} {t : ℝ} (hx : update x j t ∈ Odom j O) :
    HasDerivAt (fun s => psi j dj g (update x j s)) (Dj j dj g (update x j t)) t := by
  have := H.hasDerivAt_psi hx
  simp only [update_idem, update_self] at this
  exact this

theorem AbsHyp.Dj_pos {x : BoxSpace N} (hx : x ∈ tile) : 0 < Dj j dj g x := by
  have hg := H.pos x (H.sub hx)
  have hs := H.small x hx
  have hb : |x j * pd j g x / (dj * g x)| ≤ 1 / 2 := by
    rw [abs_div, abs_of_pos (mul_pos H.dj_pos hg), div_le_iff₀ (mul_pos H.dj_pos hg)]
    calc |x j * pd j g x| ≤ g x / 2 := hs
      _ ≤ 1 / 2 * (dj * g x) := by nlinarith [H.dj1]
  have := (abs_le.1 hb).1
  exact mul_pos (Real.exp_pos _) (by linarith)

theorem AbsHyp.psi_zero {x : BoxSpace N} (hx : x j = 0) : psi j dj g x = 0 := by
  simp [psi, hx]

theorem AbsHyp.psi_one {x : BoxSpace N} (hx : x j = 1) : psi j dj g x = 1 := by
  have : update x j 1 = x := by rw [← hx, update_eq_self]
  simp [psi, lr, hx, this]

theorem AbsHyp.mono {x : BoxSpace N} (hx : x ∈ tile) :
    StrictMonoOn (fun t => psi j dj g (update x j t)) (Icc 0 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 1) ?_ fun t ht => ?_
  · intro t ht
    exact (H.hasDerivAt_psi' (H.sub_Odom (update_mem_tile hx j ht))).continuousAt.continuousWithinAt
  · rw [interior_Icc] at ht
    have hm := update_mem_tile hx j (Ioo_subset_Icc_self ht)
    rw [(H.hasDerivAt_psi' (H.sub_Odom hm)).deriv]
    exact H.Dj_pos hm

theorem AbsHyp.psi_mem {x : BoxSpace N} (hx : x ∈ tile) : psi j dj g x ∈ Icc 0 1 := by
  have hm := H.mono hx
  have hxj := mem_tile.1 hx j
  have h0 := H.psi_zero (x := update x j 0) (by simp)
  have h1 := H.psi_one (x := update x j 1) (by simp)
  have e : psi j dj g x = psi j dj g (update x j (x j)) := by rw [update_eq_self]
  rw [e]
  refine ⟨?_, ?_⟩
  · rw [← h0]; exact hm.monotoneOn (left_mem_Icc.2 zero_le_one) hxj hxj.1
  · rw [← h1]; exact hm.monotoneOn hxj (right_mem_Icc.2 zero_le_one) hxj.2

theorem AbsHyp.Psi_mapsTo : MapsTo (Psi j dj g) tile tile := fun x hx =>
  update_mem_tile hx j (H.psi_mem hx)

theorem AbsHyp.exists_theta {z : BoxSpace N} (hz : z ∈ tile) :
    ∃ t ∈ Icc (0 : ℝ) 1, psi j dj g (update z j t) = z j := by
  have hc : ContinuousOn (fun t => psi j dj g (update z j t)) (Icc 0 1) := fun t ht =>
    (H.hasDerivAt_psi' (H.sub_Odom (update_mem_tile hz j ht))).continuousAt.continuousWithinAt
  have := intermediate_value_Icc (zero_le_one' ℝ) hc
  simp only [H.psi_zero (x := update z j 0) (by simp), H.psi_one (x := update z j 1) (by simp)]
    at this
  exact this (mem_tile.1 hz j)

end Absorb

open Classical in
/-- The inverse coordinate. -/
def theta (j : Fin N) (dj : ℝ) (g : BoxSpace N → ℝ) (z : BoxSpace N) : ℝ :=
  if h : ∃ t ∈ Icc (0 : ℝ) 1, psi j dj g (update z j t) = z j then h.choose else 0

/-- The inverse substitution. -/
def Theta (j : Fin N) (dj : ℝ) (g : BoxSpace N → ℝ) (z : BoxSpace N) : BoxSpace N :=
  update z j (theta j dj g z)

section Inverse

variable {j : Fin N} {dj : ℝ} {g : BoxSpace N → ℝ} {O : Set (BoxSpace N)} (H : AbsHyp j dj g O)
include H

theorem AbsHyp.theta_spec {z : BoxSpace N} (hz : z ∈ tile) :
    theta j dj g z ∈ Icc (0 : ℝ) 1 ∧ psi j dj g (update z j (theta j dj g z)) = z j := by
  have h := H.exists_theta hz
  simp only [theta, dite_eq_left h]
  exact h.choose_spec

theorem AbsHyp.Theta_mapsTo : MapsTo (Theta j dj g) tile tile := fun z hz =>
  update_mem_tile hz j (H.theta_spec hz).1

theorem AbsHyp.Psi_Theta {z : BoxSpace N} (hz : z ∈ tile) : Psi j dj g (Theta j dj g z) = z := by
  simp only [Psi, Theta, update_idem, (H.theta_spec hz).2, update_eq_self]

theorem AbsHyp.Theta_Psi {x : BoxSpace N} (hx : x ∈ tile) : Theta j dj g (Psi j dj g x) = x := by
  have hP := H.Psi_mapsTo hx
  obtain ⟨h1, h2⟩ := H.theta_spec hP
  show update (Psi j dj g x) j (theta j dj g (Psi j dj g x)) = x
  generalize theta j dj g (Psi j dj g x) = T at h1 h2 ⊢
  have e : update (Psi j dj g x) j T = update x j T := by simp only [Psi, update_idem]
  have e2 : Psi j dj g x j = psi j dj g x := by simp only [Psi, update_self]
  rw [e, e2] at h2
  have hxj := mem_tile.1 hx j
  have : T = x j := by
    refine (H.mono hx).injOn h1 hxj ?_
    simp only [h2, update_eq_self]
  rw [e, this, update_eq_self]

theorem AbsHyp.continuousOn_Psi : ContinuousOn (Psi j dj g) tile := fun x hx =>
  (H.ana_Psi (H.sub_Odom hx)).continuousAt.continuousWithinAt

theorem AbsHyp.continuousOn_Theta : ContinuousOn (Theta j dj g) tile :=
  continuousOn_inverse H.continuousOn_Psi H.Psi_mapsTo H.Theta_mapsTo (fun _ hz => H.Psi_Theta hz)
    fun _ hx => H.Theta_Psi hx

theorem AbsHyp.fderiv_inv {x : BoxSpace N} (hx : x ∈ tile) :
    ∃ f' : BoxSpace N ≃L[ℝ] BoxSpace N, HasFDerivAt (Psi j dj g) (f' : BoxSpace N →L[ℝ] BoxSpace N) x := by
  have hxO := H.sub_Odom hx
  have hF := (H.ana_Psi hxO).differentiableAt.hasFDerivAt
  set L := fderiv ℝ (Psi j dj g) x
  have hoff : ∀ i, i ≠ j → ∀ v, L v i = v i := by
    intro i hi v
    have h1 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => ℝ) i).hasFDerivAt.comp x hF
    have e : (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => ℝ) i) ∘ Psi j dj g =
        fun y => y i := by funext y; simp [Psi, update_of_ne hi]
    rw [e] at h1
    have h2 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => ℝ) i).hasFDerivAt (x := x)
    have := h1.unique h2
    exact congrArg (fun T : BoxSpace N →L[ℝ] ℝ => T v) this
  have hdiag : L (Pi.single j 1) j = Dj j dj g x := by
    have h1 : HasFDerivAt (Psi j dj g) L (update x j (x j)) := by rw [update_eq_self]; exact hF
    have h2 := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => ℝ) j).hasFDerivAt.comp
      _ h1).comp_hasDerivAt (x j) (hasDerivAt_update x j (x j))
    have e : ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => ℝ) j) ∘ Psi j dj g) ∘
        update x j = fun t => psi j dj g (update x j t) := by
      funext t; simp [Psi]
    rw [e] at h2
    exact h2.unique (H.hasDerivAt_psi hxO)
  have hinj : Injective L := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have hvi : ∀ i, i ≠ j → v i = 0 := fun i hi => by
      rw [← hoff i hi v, hv]; rfl
    have hvs : v = v j • (Pi.single j 1 : BoxSpace N) := by
      funext i
      rcases eq_or_ne i j with rfl | hi
      · simp
      · simp [hvi i hi, hi]
    have h3 : L v j = v j * Dj j dj g x := by
      rw [hvs, map_smul, Pi.smul_apply, hdiag, smul_eq_mul]
      simp
    rw [hv] at h3
    have h4 : v j = 0 := by
      have := H.Dj_pos hx
      simp only [Pi.zero_apply] at h3
      rcases mul_eq_zero.1 h3.symm with h | h
      · exact h
      · exact absurd h this.ne'
    rw [hvs, h4, zero_smul]
  refine ⟨(LinearEquiv.ofInjectiveEndo L.toLinearMap hinj).toContinuousLinearEquiv, ?_⟩
  convert hF using 1
  ext v; rfl

theorem AbsHyp.anaL_Theta (i : Fin N) : AnaL (fun z => Theta j dj g z i) :=
  anaL_inverse H.sub_Odom (fun x hx => H.ana_Psi hx) (fun x hx => H.fderiv_inv hx)
    H.Theta_mapsTo (fun _ hz => H.Psi_Theta hz) H.continuousOn_Theta i

end Inverse

end SemialgMoments.ArithVar
