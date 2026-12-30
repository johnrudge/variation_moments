module

public import SemialgMoments.Monodromy.PuiseuxConvergent
public import SemialgMoments.Monodromy.Continuation
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Local monodromy at a puncture

At a puncture (a finite point `c`, in the parameter `z = c + t ^ e`, or infinity, `z = t ^ (-e)`)
the branches of an algebraic function are the sums of its convergent Puiseux series
(`PuiseuxData`).  Going once around the puncture in the `z`-plane is `t ↦ ζ t` with
`ζ = exp (2πi / e)`, and so acts on the Puiseux series by `s(X) ↦ s(ζ X)`, i.e. by
multiplying the coefficient of `X ^ n` by `ζ ^ n`.

* `PuiseuxData`: the output of `exists_puiseux_factorization`, bundled.
* `rescale_mem_puiseuxRoots`: `s(X) ↦ s(ζ X)` permutes the Puiseux roots when `ζ ^ e = 1`;
  `rescale_iterate`: this permutation has order dividing `e`, so it is a product of cycles
  whose lengths divide `e`.
* `PuiseuxData.liftPath_w`: the lift to the curve of a path `z = γ (τ ^ e)` starting on the
  branch `s` stays on the branch `s`: its value is `s.sumAt τ`.
* `PuiseuxData.local_monodromy`: **the local monodromy is the rotation of the Puiseux series**:
  the lift of the small loop around the puncture starting at `s.sumAt t₀` ends at
  `(s(ζ X)).sumAt t₀`.
-/

@[expose] public section
noncomputable section

open LaurentSeries Polynomial Filter Topology Set unitInterval

namespace SemialgMoments.Monodromy

variable {p : ℂ[X][X]} {ι : ℂ[X] →+* ℂ⸨X⸩} {γ : ℂ → ℂ}

/-! ### The formal action -/

/-- If `ζ ^ e = 1`, then `s(X) ↦ s(ζ X)` maps Puiseux roots to Puiseux roots. -/
theorem rescale_mem_puiseuxRoots {e : ℕ+} {ζ : ℂˣ} (hζ : ζ ^ (e : ℕ) = 1) {s : ℂ⸨X⸩}
    (hs : s ∈ puiseuxRoots p ι e) : LaurentSeries.rescale ζ s ∈ puiseuxRoots p ι e := by
  unfold puiseuxRoots at hs ⊢
  have hne := ne_zero_of_mem_roots hs
  have hroot := (mem_roots hne).mp hs
  rw [mem_roots hne]
  have hmap : ((p.map ι).map (LaurentSeries.expand e).toRingHom).map
      (LaurentSeries.rescale ζ).toRingHom = (p.map ι).map (LaurentSeries.expand e).toRingHom := by
    rw [Polynomial.map_map, Polynomial.map_map, Polynomial.map_map]
    congr 1
    refine RingHom.ext fun q => ?_
    change LaurentSeries.rescale ζ (LaurentSeries.expand e (ι q)) = LaurentSeries.expand e (ι q)
    rw [rescale_expand, hζ, rescale_one]
  rw [IsRoot.def] at hroot ⊢
  have := congrArg (LaurentSeries.rescale ζ) hroot
  rw [map_zero] at this
  rw [← this]
  conv_lhs => rw [← hmap]
  rw [eval_map]
  exact eval₂_hom (LaurentSeries.rescale ζ).toRingHom s

/-- The rotation `s(X) ↦ s(ζ X)` has order dividing `e`. -/
theorem rescale_iterate {e : ℕ} {ζ : ℂˣ} (hζ : ζ ^ e = 1) (s : ℂ⸨X⸩) :
    (LaurentSeries.rescale ζ)^[e] s = s := by
  have h : ∀ n : ℕ, (LaurentSeries.rescale ζ)^[n] s = LaurentSeries.rescale (ζ ^ n) s := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [Function.iterate_succ_apply', ih, pow_succ', rescale_mul]
  rw [h, hζ, rescale_one]

/-! ### Convergent Puiseux data -/

variable (p ι γ) in
/-- Convergent Puiseux data for `p` at a puncture with local parameter `(ι, γ)`: a ramification
index `e` and a radius `r` such that every formal Puiseux root converges on `0 < ‖t‖ < r` and
`p(γ (t ^ e), w) = lead · ∏ (w - s(t))` there. -/
structure PuiseuxData where
  /-- the ramification index -/
  e : ℕ+
  /-- the radius of convergence -/
  r : ℝ
  pos : 0 < r
  card : (puiseuxRoots p ι e).card = p.natDegree
  represents : ∀ s ∈ puiseuxRoots p ι e, Represents s r s.sumAt
  factor : ∀ t : ℂ, t ≠ 0 → ‖t‖ < r →
    p.map (evalRingHom (γ (t ^ (e : ℕ)))) =
      C (p.leadingCoeff.eval (γ (t ^ (e : ℕ)))) *
        ((puiseuxRoots p ι e).map fun s => X - C (s.sumAt t)).prod

/-- Puiseux data exist at every puncture. -/
theorem nonempty_puiseuxData (p : ℂ[X][X]) (hι : Function.Injective ι) {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hγ : ∀ q : ℂ[X], Represents (ι q) r₀ (fun t => q.eval (γ t))) :
    Nonempty (PuiseuxData p ι γ) := by
  obtain ⟨e, r, hr, hcard, hrep, hfac⟩ := exists_puiseux_factorization p ι hι γ hr₀ hγ
  exact ⟨⟨e, r, hr, hcard, hrep, hfac⟩⟩

/-- Puiseux data at a finite point `c`, `z = c + t ^ e`. -/
theorem nonempty_puiseuxData_at (p : ℂ[X][X]) (c : ℂ) :
    Nonempty (PuiseuxData p (taylorHom c) (fun t => c + t)) :=
  nonempty_puiseuxData p (taylorHom_injective c) one_pos (represents_taylorHom c 1)

/-- Puiseux data at infinity, `z = t ^ (-e)`. -/
theorem nonempty_puiseuxData_infty (p : ℂ[X][X]) :
    Nonempty (PuiseuxData p inftyHom (fun t => t⁻¹)) :=
  nonempty_puiseuxData p inftyHom_injective one_pos (represents_inftyHom 1)

namespace PuiseuxData

variable (D : PuiseuxData p ι γ)

/-- The sum of a Puiseux root is a root of the specialised polynomial. -/
lemma root {s : ℂ⸨X⸩} (hs : s ∈ puiseuxRoots p ι D.e) {t : ℂ} (ht : t ≠ 0) (htr : ‖t‖ < D.r) :
    (spec p (γ (t ^ (D.e : ℕ)))).eval (s.sumAt t) = 0 := by
  rw [spec, D.factor t ht htr, eval_mul, eval_multiset_prod, Multiset.map_map]
  exact mul_eq_zero_of_right _
    (Multiset.prod_eq_zero (Multiset.mem_map.mpr ⟨s, hs, by simp⟩))

/-- The roots of the specialised polynomial are exactly the sums of the Puiseux roots. -/
lemma roots_spec {t : ℂ} (ht : t ≠ 0) (htr : ‖t‖ < D.r)
    (hlead : p.leadingCoeff.eval (γ (t ^ (D.e : ℕ))) ≠ 0) :
    (spec p (γ (t ^ (D.e : ℕ)))).roots = (puiseuxRoots p ι D.e).map fun s => s.sumAt t := by
  have := roots_of_puiseux_factorization hlead
    (T := (puiseuxRoots p ι D.e).map fun s => s.sumAt t)
    (q := spec p (γ (t ^ (D.e : ℕ)))) (by rw [spec, D.factor t ht htr, Multiset.map_map]; rfl)
  exact this

/-- Every root is the sum of a Puiseux root: the Puiseux expansions exhaust the branches. -/
lemma exists_eq_sumAt {t : ℂ} (ht : t ≠ 0) (htr : ‖t‖ < D.r)
    (hlead : p.leadingCoeff.eval (γ (t ^ (D.e : ℕ))) ≠ 0) {w : ℂ}
    (hw : (spec p (γ (t ^ (D.e : ℕ)))).eval w = 0) :
    ∃ s ∈ puiseuxRoots p ι D.e, w = s.sumAt t := by
  have : w ∈ (spec p (γ (t ^ (D.e : ℕ)))).roots := (mem_roots (spec_ne_zero hlead)).mpr hw
  rw [D.roots_spec ht htr hlead] at this
  obtain ⟨s, hs, rfl⟩ := Multiset.mem_map.mp this
  exact ⟨s, hs, rfl⟩

/-- Over the regular locus the Puiseux roots are pairwise distinct. -/
lemma nodup {t : ℂ} (ht : t ≠ 0) (htr : ‖t‖ < D.r) (hreg : γ (t ^ (D.e : ℕ)) ∈ Regular p) :
    (puiseuxRoots p ι D.e).Nodup := by
  have := nodup_roots hreg.2
  rw [D.roots_spec ht htr hreg.1] at this
  exact Multiset.Nodup.of_map _ this

/-- Rotation of the argument is rotation of the series. -/
lemma sumAt_rescale {s : ℂ⸨X⸩} (hs : s ∈ puiseuxRoots p ι D.e) {ζ : ℂˣ} (hζ : ‖(ζ : ℂ)‖ = 1)
    {t : ℂ} (ht : t ≠ 0) (htr : ‖t‖ < D.r) :
    (LaurentSeries.rescale ζ s).sumAt t = s.sumAt (ζ * t) := by
  have h := D.represents s hs (z := ζ * t) (mul_ne_zero ζ.ne_zero ht)
    (by rw [norm_mul, hζ, one_mul]; exact htr)
  exact ((hasSumAt_rescale ζ).mpr h).sumAt

/-- The path on the curve lying over `z = γ (τ ^ e)` along the branch `s`. -/
def curvePath (hγc : ∀ t : ℂ, t ≠ 0 → ContinuousAt γ t)
    (hreg : ∀ t : ℂ, t ≠ 0 → ‖t‖ < D.r → γ (t ^ (D.e : ℕ)) ∈ Regular p)
    (τ : C(I, ℂ)) (hτ : ∀ θ, τ θ ≠ 0 ∧ ‖τ θ‖ < D.r) {s : ℂ⸨X⸩}
    (hs : s ∈ puiseuxRoots p ι D.e) : C(I, Curve p) where
  toFun θ := ⟨(γ (τ θ ^ (D.e : ℕ)), s.sumAt (τ θ)), hreg _ (hτ θ).1 (hτ θ).2,
    D.root hs (hτ θ).1 (hτ θ).2⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _
    · exact continuous_iff_continuousAt.mpr fun θ =>
        ContinuousAt.comp (hγc _ (pow_ne_zero _ (hτ θ).1)) (τ.continuous.pow _).continuousAt
    · exact (D.represents s hs).analyticOnNhd.continuousOn.comp_continuous τ.continuous
        fun θ => hτ θ

/-- **Lifts stay on their Puiseux branch.**  Let `β` be a path in the regular locus of the form
`z = γ (τ ^ e)` with `τ` in the punctured disc.  If its lift to the curve starts at the value
`s.sumAt (τ 0)` of the Puiseux root `s`, then at every time its value is `s.sumAt (τ θ)`. -/
theorem liftPath_w (hγc : ∀ t : ℂ, t ≠ 0 → ContinuousAt γ t)
    (hreg : ∀ t : ℂ, t ≠ 0 → ‖t‖ < D.r → γ (t ^ (D.e : ℕ)) ∈ Regular p)
    (τ : C(I, ℂ)) (hτ : ∀ θ, τ θ ≠ 0 ∧ ‖τ θ‖ < D.r) {s : ℂ⸨X⸩}
    (hs : s ∈ puiseuxRoots p ι D.e) (β : C(I, Regular p))
    (hβ : ∀ θ, (β θ : ℂ) = γ (τ θ ^ (D.e : ℕ))) (e₀ : Curve p) (h : β 0 = e₀.proj)
    (hw : e₀.w = s.sumAt (τ 0)) (θ : I) :
    (liftPath β e₀ h θ).w = s.sumAt (τ θ) := by
  have : D.curvePath hγc hreg τ hτ hs = liftPath β e₀ h := by
    refine ((isCoveringMap_proj p).eq_liftPath_iff' (γ := β) (e := e₀) h).mpr ⟨?_, ?_⟩
    · funext θ
      exact Subtype.ext (hβ θ).symm
    · refine Curve.ext ?_ hw.symm
      exact (hβ 0).symm.trans (congrArg Subtype.val h)
  rw [← this]
  rfl

end PuiseuxData

/-! ### The loop around the puncture -/

/-- `ζ_e = exp (2πi / e)`, as a unit. -/
def rootUnit (e : ℕ+) : ℂˣ :=
  Units.mk0 (Complex.exp ((2 * Real.pi / (e : ℕ) : ℝ) * Complex.I)) (Complex.exp_ne_zero _)

lemma norm_rootUnit (e : ℕ+) : ‖(rootUnit e : ℂ)‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

lemma rootUnit_pow (e : ℕ+) : rootUnit e ^ (e : ℕ) = 1 := by
  apply Units.ext
  have he : ((e : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr e.pos.ne'
  rw [Units.val_pow_eq_pow_val, rootUnit, Units.val_mk0, ← Complex.exp_nat_mul, Units.val_one]
  have : ((e : ℕ) : ℂ) * (((2 * Real.pi / (e : ℕ) : ℝ) : ℂ) * Complex.I) =
      2 * Real.pi * Complex.I := by
    push_cast
    field_simp
  rw [this, Complex.exp_two_pi_mul_I]

/-- The circle `θ ↦ t₀ · exp (2πi θ / e)` in the `t`-plane; its `e`-th power is a loop. -/
def arc (e : ℕ+) (t₀ : ℂ) : C(I, ℂ) where
  toFun θ := t₀ * Complex.exp ((2 * Real.pi * (θ : ℝ) / (e : ℕ) : ℝ) * Complex.I)
  continuous_toFun := by fun_prop

@[simp] lemma arc_zero (e : ℕ+) (t₀ : ℂ) : arc e t₀ 0 = t₀ := by simp [arc]

@[simp] lemma arc_one (e : ℕ+) (t₀ : ℂ) : arc e t₀ 1 = rootUnit e * t₀ := by
  simp [arc, rootUnit, mul_comm]

lemma norm_arc (e : ℕ+) (t₀ : ℂ) (θ : I) : ‖arc e t₀ θ‖ = ‖t₀‖ := by
  simp only [arc, ContinuousMap.coe_mk, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]

lemma arc_ne_zero (e : ℕ+) {t₀ : ℂ} (ht₀ : t₀ ≠ 0) (θ : I) : arc e t₀ θ ≠ 0 :=
  norm_pos_iff.mp (by rw [norm_arc]; exact norm_pos_iff.mpr ht₀)

/-- The `z`-coordinate closes up after one turn. -/
lemma arc_one_pow (e : ℕ+) (t₀ : ℂ) : arc e t₀ 1 ^ (e : ℕ) = arc e t₀ 0 ^ (e : ℕ) := by
  rw [arc_one, arc_zero, mul_pow, ← Units.val_pow_eq_pow_val, rootUnit_pow, Units.val_one, one_mul]

namespace PuiseuxData

variable (D : PuiseuxData p ι γ)

/-- **Local monodromy is the rotation of the Puiseux series.**

Let `β` be the small loop `z = γ ((t₀ e^{2πiθ/e}) ^ e)` around the puncture (for a finite point
`c` this is `z = c + t₀ ^ e · e^{2πiθ}`), lying in the regular locus.  Continue the branch with
Puiseux series `s` along `β`, starting from its value `s.sumAt t₀`.  The continuation ends at
the value at `t₀` of the Puiseux series `s(ζ X)`, `ζ = e^{2πi/e}`, which is again a Puiseux root
of `p`.  So the local monodromy permutes the branches by `aₙ ↦ ζⁿ aₙ` on Puiseux coefficients,
a permutation whose `e`-th power is the identity. -/
theorem local_monodromy (hγc : ∀ t : ℂ, t ≠ 0 → ContinuousAt γ t)
    (hreg : ∀ t : ℂ, t ≠ 0 → ‖t‖ < D.r → γ (t ^ (D.e : ℕ)) ∈ Regular p)
    {t₀ : ℂ} (ht₀ : t₀ ≠ 0) (htr : ‖t₀‖ < D.r) {s : ℂ⸨X⸩} (hs : s ∈ puiseuxRoots p ι D.e)
    (β : C(I, Regular p)) (hβ : ∀ θ, (β θ : ℂ) = γ (arc D.e t₀ θ ^ (D.e : ℕ)))
    (e₀ : Curve p) (h : β 0 = e₀.proj) (hw : e₀.w = s.sumAt t₀) :
    β 1 = β 0 ∧
    LaurentSeries.rescale (rootUnit D.e) s ∈ puiseuxRoots p ι D.e ∧
    (liftPath β e₀ h 1).w = (LaurentSeries.rescale (rootUnit D.e) s).sumAt t₀ := by
  refine ⟨Subtype.ext ?_, rescale_mem_puiseuxRoots (rootUnit_pow D.e) hs, ?_⟩
  · rw [hβ, hβ, arc_one_pow]
  · have hτ : ∀ θ, arc D.e t₀ θ ≠ 0 ∧ ‖arc D.e t₀ θ‖ < D.r := fun θ =>
      ⟨arc_ne_zero _ ht₀ θ, by rw [norm_arc]; exact htr⟩
    rw [D.liftPath_w hγc hreg (arc D.e t₀) hτ hs β hβ e₀ h (by rw [arc_zero]; exact hw) 1,
      arc_one, D.sumAt_rescale hs (norm_rootUnit D.e) ht₀ htr]

/-- The point of the curve on the Puiseux branch `s` over `z = γ (t ^ e)`. -/
def point (hreg : ∀ t : ℂ, t ≠ 0 → ‖t‖ < D.r → γ (t ^ (D.e : ℕ)) ∈ Regular p) {s : ℂ⸨X⸩}
    (hs : s ∈ puiseuxRoots p ι D.e) {t : ℂ} (ht : t ≠ 0) (htr : ‖t‖ < D.r) : Curve p :=
  ⟨(γ (t ^ (D.e : ℕ)), s.sumAt t), hreg t ht htr, D.root hs ht htr⟩

/-- The small loop `z = γ ((t₀ e^{2πiθ/e}) ^ e)` around the puncture, in the regular locus. -/
def loop (hγc : ∀ t : ℂ, t ≠ 0 → ContinuousAt γ t)
    (hreg : ∀ t : ℂ, t ≠ 0 → ‖t‖ < D.r → γ (t ^ (D.e : ℕ)) ∈ Regular p)
    {t₀ : ℂ} (ht₀ : t₀ ≠ 0) (htr : ‖t₀‖ < D.r) : C(I, Regular p) where
  toFun θ := ⟨γ (arc D.e t₀ θ ^ (D.e : ℕ)),
    hreg _ (arc_ne_zero _ ht₀ θ) (by rw [norm_arc]; exact htr)⟩
  continuous_toFun := Continuous.subtype_mk (continuous_iff_continuousAt.mpr fun θ =>
    ContinuousAt.comp (hγc _ (pow_ne_zero _ (arc_ne_zero _ ht₀ θ)))
      ((arc D.e t₀).continuous.pow _).continuousAt) _

/-- **Local monodromy, closed form.**  The lift of the small loop around the puncture that
starts at the point of the branch `s` over `t₀` ends at the point of the branch `s(ζ X)` over
`t₀`. -/
theorem liftPath_loop (hγc : ∀ t : ℂ, t ≠ 0 → ContinuousAt γ t)
    (hreg : ∀ t : ℂ, t ≠ 0 → ‖t‖ < D.r → γ (t ^ (D.e : ℕ)) ∈ Regular p)
    {t₀ : ℂ} (ht₀ : t₀ ≠ 0) (htr : ‖t₀‖ < D.r) {s : ℂ⸨X⸩} (hs : s ∈ puiseuxRoots p ι D.e)
    (h : D.loop hγc hreg ht₀ htr 0 = (D.point hreg hs ht₀ htr).proj) :
    liftPath (D.loop hγc hreg ht₀ htr) (D.point hreg hs ht₀ htr) h 1 =
      D.point hreg (rescale_mem_puiseuxRoots (rootUnit_pow D.e) hs) ht₀ htr := by
  obtain ⟨h1, -, h3⟩ := D.local_monodromy hγc hreg ht₀ htr hs (D.loop hγc hreg ht₀ htr)
    (fun _ => rfl) (D.point hreg hs ht₀ htr) h rfl
  refine Curve.ext ?_ h3
  rw [liftPath_z, h1, h]
  rfl

/-- The base point of the loop is the base point of the branch. -/
lemma loop_zero (hγc : ∀ t : ℂ, t ≠ 0 → ContinuousAt γ t)
    (hreg : ∀ t : ℂ, t ≠ 0 → ‖t‖ < D.r → γ (t ^ (D.e : ℕ)) ∈ Regular p)
    {t₀ : ℂ} (ht₀ : t₀ ≠ 0) (htr : ‖t₀‖ < D.r) {s : ℂ⸨X⸩} (hs : s ∈ puiseuxRoots p ι D.e) :
    D.loop hγc hreg ht₀ htr 0 = (D.point hreg hs ht₀ htr).proj :=
  Subtype.ext (by change γ (arc D.e t₀ 0 ^ (D.e : ℕ)) = γ (t₀ ^ (D.e : ℕ)); rw [arc_zero])

end PuiseuxData

end SemialgMoments.Monodromy
