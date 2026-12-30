module

public import SemialgMoments.Families.ZSet
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Algebra.Polynomial.Div

/-!
# Polynomial shears preserving the level

Hardt over `(0, ε)`, stage H9: preliminaries for good coordinates near `r = 0`.

* **`drop_level_power`**: a nonzero polynomial `G(r, v)` agrees off `r = 0`, in its zero set,
  with a polynomial `H` whose restriction to `r = 0` is a nonzero polynomial `q₀(v)`.
* `weightedR` (after `Cut.Shear.weighted` of the OpenAI library, restated for real
  coefficients): along the curves `t ↦ (t^{b^i} + c_i)` a nonzero polynomial of degree `< b`
  has a fixed degree in `t`.
* `Om b x t`: the polynomial change of coordinates `(r, c, t) ↦ (r, t, c_i + t^{b^i})`, which
  fixes the level `r`.
* **`good_eps`**: after this change, `H` has finitely many zeros on each vertical line over a
  compact set of base points with `|r| ≤ ε`, for some `ε > 0`.
-/

@[expose] public section
noncomputable section

open Set Topology Polynomial

namespace SemialgMoments.Families.OMin

/-- **Dropping the power of the level variable.** -/
theorem drop_level_power {n : ℕ} {G : MvPolynomial (Fin (n + 1)) ℝ} (hG : G ≠ 0) :
    ∃ H : MvPolynomial (Fin (n + 1)) ℝ,
      (∀ w : Fin (n + 1) → ℝ, w 0 ≠ 0 → MvPolynomial.eval w G = 0 →
        MvPolynomial.eval w H = 0) ∧
      ∃ q₀ : MvPolynomial (Fin n) ℝ, q₀ ≠ 0 ∧
        ∀ v, MvPolynomial.eval (Fin.cons 0 v : Fin (n + 1) → ℝ) H = MvPolynomial.eval v q₀ := by
  set P := MvPolynomial.finSuccEquiv ℝ n G
  have hP : P ≠ 0 := fun h => hG ((MvPolynomial.finSuccEquiv ℝ n).injective (by rw [map_zero]; exact h))
  obtain ⟨q, hq, hndvd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd P hP 0
  simp only [map_zero, sub_zero] at hq hndvd
  set H := (MvPolynomial.finSuccEquiv ℝ n).symm q
  have hH : ∀ r v, MvPolynomial.eval (Fin.cons r v : Fin (n + 1) → ℝ) H =
      (q.map (MvPolynomial.eval v)).eval r := by
    intro r v
    rw [MvPolynomial.eval_eq_eval_mv_eval', AlgEquiv.apply_symm_apply]
  refine ⟨H, fun w hw hGw => ?_, q.coeff 0, ?_, fun v => ?_⟩
  · rw [← Fin.cons_self_tail w] at hGw ⊢
    rw [MvPolynomial.eval_eq_eval_mv_eval'] at hGw
    rw [hH]
    change (P.map (MvPolynomial.eval (Fin.tail w))).eval (w 0) = 0 at hGw
    rw [hq, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X, eval_mul, eval_pow, eval_X,
      mul_eq_zero] at hGw
    rcases hGw with h | h
    · exact absurd (pow_eq_zero_iff'.1 h).1 hw
    · exact h
  · intro h0
    exact hndvd (Polynomial.X_dvd_iff.2 h0)
  · rw [hH, ← coeff_zero_eq_eval_zero, Polynomial.coeff_map]

/-! ## Weighted degrees (after `OAI...Cut.Shear.weighted`) -/

/-- Base-`b` weight of an exponent vector. -/
def wtB {m : ℕ} (b : ℕ) (v : Fin m → ℕ) : ℕ := ∑ i, v i * b ^ i.val

theorem wtB_succ {m : ℕ} (b : ℕ) (v : Fin (m + 1) → ℕ) :
    wtB b v = v 0 + wtB b (fun i => v i.succ) * b := by
  unfold wtB
  rw [Fin.sum_univ_succ]
  simp [pow_succ, ← mul_assoc, Finset.sum_mul]

theorem digitB {m : ℕ} {b : ℕ} {v w : Fin m → ℕ} (hv : ∀ i, v i < b) (hw : ∀ i, w i < b)
    (h : wtB b v = wtB b w) : v = w := by
  induction m with
  | zero => exact Subsingleton.elim ..
  | succ m ih =>
    rw [wtB_succ, wtB_succ] at h
    have e := congrArg (· % b) h
    rw [Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right,
      Nat.mod_eq_of_lt (hv 0), Nat.mod_eq_of_lt (hw 0)] at e
    rw [e] at h
    have he := Nat.eq_of_mul_eq_mul_right ((Nat.zero_le _).trans_lt (hv 0)) (Nat.add_left_cancel h)
    funext i
    cases i using Fin.cases with
    | zero => exact e
    | succ i => exact congrFun (ih (v := fun i => v i.succ) (w := fun i => w i.succ)
        (fun _ => hv _) (fun _ => hw _) he) i

theorem weightedR {m : ℕ} {p : MvPolynomial (Fin m) ℝ} (hp : p ≠ 0) {b : ℕ}
    (hb : p.totalDegree < b) :
    ∃ d : ℕ, ∀ z : Fin m → ℝ[X], (∀ i, (z i).degree = ↑(b ^ i.val)) →
      (p.eval₂ C z).degree = ↑d := by
  classical
  have bound (v) (hv : v ∈ p.support) (i) : v i < b :=
    (MvPolynomial.monomial_le_degreeOf i hv).trans_lt
      ((MvPolynomial.degreeOf_le_totalDegree p i).trans_lt hb)
  obtain ⟨u, _, hu⟩ := Finset.exists_mem_eq_sup p.support (MvPolynomial.support_nonempty.mpr hp)
    (fun v => (wtB b v : WithBot ℕ))
  refine ⟨wtB b u, fun z hz => ?_⟩
  let t := fun v : Fin m →₀ ℕ => C (p.coeff v) * v.prod fun i j => z i ^ j
  have deg v (hv : v ∈ p.support) : (t v).degree = ↑(wtB b v) := by
    unfold t wtB
    have hc : p.coeff v ≠ 0 := MvPolynomial.mem_support_iff.mp hv
    rw [degree_mul, degree_C hc, zero_add,
      Finsupp.prod_fintype _ _ (fun _ => pow_zero _), degree_prod, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [degree_pow, hz]
    exact (WithBot.coe_nsmul _ _).symm
  rw [MvPolynomial.eval₂_eq]
  change (p.support.sum t).degree = _
  rw [degree_sum_eq_of_disjoint]
  · exact (Finset.sup_congr rfl deg).trans hu
  · intro v hv w hw h e
    change (t v).degree = (t w).degree at e
    rw [deg v hv.1, deg w hw.1] at e
    exact h (DFunLike.coe_injective (digitB (bound v hv.1) (bound w hw.1) (WithBot.coe_eq_coe.mp e)))

/-- The point of the curve with offsets `c` at parameter `t`. -/
def cp {m : ℕ} (b : ℕ) (c : Fin m → ℝ) (t : ℝ) : Fin m → ℝ := fun i => t ^ (b ^ i.val) + c i

/-- A nonzero polynomial of degree `< b` does not vanish identically on any curve. -/
theorem curve_exists {m : ℕ} {q : MvPolynomial (Fin m) ℝ} (hq : q ≠ 0) {b : ℕ}
    (hb : q.totalDegree < b) (c : Fin m → ℝ) : ∃ t, MvPolynomial.eval (cp b c t) q ≠ 0 := by
  obtain ⟨d, hd⟩ := weightedR hq hb
  set z : Fin m → ℝ[X] := fun i => X ^ (b ^ i.val) + C (c i)
  have hz : ∀ i, (z i).degree = ↑(b ^ i.val) := fun i =>
    degree_X_pow_add_C (pow_pos (by omega) _) _
  set Q := q.eval₂ C z
  have hQ : Q ≠ 0 := fun h => by
    have := hd z hz
    change Q.degree = _ at this
    rw [h, degree_zero] at this; exact WithBot.bot_ne_coe this
  have hev : ∀ t, Q.eval t = MvPolynomial.eval (cp b c t) q := by
    intro t
    change evalRingHom t (q.eval₂ C z) = _
    rw [MvPolynomial.eval₂_comp_left]
    simp only [MvPolynomial.eval, MvPolynomial.coe_eval₂Hom]
    congr 1
    · ext; simp
    · funext i; simp [z, cp]
  by_contra h
  push Not at h
  refine hQ (eq_zero_of_infinite_isRoot Q ?_)
  have : {x | IsRoot Q x} = univ := Set.eq_univ_of_forall fun t => by
    simp only [Set.mem_ofPred_eq, IsRoot.def, hev, h]
  rw [this]; exact Set.infinite_univ

/-- The level-preserving polynomial change of coordinates: base `x = (r, c)`, height `t`. -/
def Om {k : ℕ} (b : ℕ) (x : Fin (k + 1) → ℝ) (t : ℝ) : Fin (k + 2) → ℝ :=
  Fin.cons (x 0) (cp b (Fin.cons 0 (Fin.tail x)) t)

theorem continuous_Om {k : ℕ} (b : ℕ) : Continuous fun z : (Fin (k + 1) → ℝ) × ℝ => Om b z.1 z.2 := by
  refine continuous_pi fun j => ?_
  cases j using Fin.cases with
  | zero => simp only [Om, Fin.cons_zero]; fun_prop
  | succ i =>
    simp only [Om, Fin.cons_succ, cp]
    cases i using Fin.cases with
    | zero => simp only [Fin.cons_zero]; fun_prop
    | succ i => simp only [Fin.cons_succ, Fin.tail]; fun_prop

theorem finite_zeros_of_exists {k : ℕ} (H : MvPolynomial (Fin (k + 2)) ℝ) (b : ℕ)
    (x : Fin (k + 1) → ℝ) (h : ∃ t, MvPolynomial.eval (Om b x t) H ≠ 0) :
    {t | MvPolynomial.eval (Om b x t) H = 0}.Finite := by
  set z : Fin (k + 2) → ℝ[X] := Fin.cons (C (x 0))
    (fun i : Fin (k + 1) => X ^ (b ^ i.val) + C ((Fin.cons 0 (Fin.tail x) : Fin (k + 1) → ℝ) i))
  set R := H.eval₂ C z
  have hev : ∀ t, R.eval t = MvPolynomial.eval (Om b x t) H := by
    intro t
    change evalRingHom t (H.eval₂ C z) = _
    rw [MvPolynomial.eval₂_comp_left]
    simp only [MvPolynomial.eval, MvPolynomial.coe_eval₂Hom]
    congr 1
    · ext; simp
    · funext j
      cases j using Fin.cases with
      | zero => simp [z, Om]
      | succ i => simp [z, Om, cp]
  have hR : R ≠ 0 := by
    obtain ⟨t, ht⟩ := h
    intro h0; rw [← hev, h0, eval_zero] at ht; exact ht rfl
  refine (finite_setOfPred_isRoot hR).subset fun t ht => ?_
  simp only [Set.mem_ofPred_eq, IsRoot.def, hev]; exact ht

/-- **Good coordinates near `r = 0`.** -/
theorem good_eps {k : ℕ} {H : MvPolynomial (Fin (k + 2)) ℝ} {q₀ : MvPolynomial (Fin (k + 1)) ℝ}
    (hq₀ : q₀ ≠ 0) (hH0 : ∀ v, MvPolynomial.eval (Fin.cons 0 v : Fin (k + 2) → ℝ) H =
      MvPolynomial.eval v q₀) {b : ℕ} (hb : q₀.totalDegree < b) {C : Set (Fin (k + 1) → ℝ)}
    (hC : IsCompact C) :
    ∃ ε > 0, ∀ x ∈ C, |x 0| ≤ ε → {t | MvPolynomial.eval (Om b x t) H = 0}.Finite := by
  set U : Set (Fin (k + 1) → ℝ) := {x | ∃ t, MvPolynomial.eval (Om b x t) H ≠ 0}
  have hU : IsOpen U := by
    have : U = ⋃ t : ℝ, {x | MvPolynomial.eval (Om b x t) H ≠ 0} := by ext; simp [U]
    rw [this]
    refine isOpen_iUnion fun t => isOpen_ne_fun ?_ continuous_const
    exact (MvPolynomial.continuous_eval H).comp
      ((continuous_Om b).comp (continuous_id.prodMk continuous_const))
  have hC0 : ∀ x, x 0 = 0 → x ∈ U := by
    intro x hx
    obtain ⟨t, ht⟩ := curve_exists hq₀ hb (Fin.cons 0 (Fin.tail x))
    refine ⟨t, ?_⟩
    have : Om b x t = Fin.cons 0 (cp b (Fin.cons 0 (Fin.tail x)) t) := by
      simp only [Om, hx]
    rw [this, hH0]; exact ht
  set D := C \ U
  have hD : IsCompact D := hC.diff hU
  suffices h : ∃ ε > 0, ∀ x ∈ C, |x 0| ≤ ε → x ∈ U by
    obtain ⟨ε, hε, h⟩ := h
    exact ⟨ε, hε, fun x hx hx0 => finite_zeros_of_exists H b x (h x hx hx0)⟩
  rcases D.eq_empty_or_nonempty with hDe | hDn
  · refine ⟨1, one_pos, fun x hx _ => ?_⟩
    by_contra hxU
    have : x ∈ D := ⟨hx, hxU⟩
    rw [hDe] at this; exact this
  · obtain ⟨x₀, hx₀, hmin⟩ := hD.exists_isMinOn hDn
      ((continuous_abs.comp (continuous_apply 0)).continuousOn)
    have hpos : 0 < |x₀ 0| := abs_pos.2 fun h => hx₀.2 (hC0 x₀ h)
    refine ⟨|x₀ 0| / 2, half_pos hpos, fun x hx hx0 => ?_⟩
    by_contra hxU
    have := hmin ⟨hx, hxU⟩
    simp only [Function.comp, Set.mem_ofPred_eq] at this
    linarith

end SemialgMoments.Families.OMin
