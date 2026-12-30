module

public import SemialgMoments.New.Prop73

/-!
# Conformal images of the disc: holomorphic witnesses

Quadrature manuscript, Theorem `thm:conformal`.  For a polynomial `P` injective on the disc and
`Ω = P(𝔻)`, `δ_hol(Ω)` is the least degree of a witness that is a polynomial in `z` alone.

* `deltaHol`, `delta_le_deltaHol` : `δ(Ω) ≤ δ_hol(Ω)`;
* `deltaHol_image_le_ceil_two_sqrt` : `δ_hol(P𝔻) ≤ ⌈2√n⌉ - 1`, `n = deg P`
  (the witness built in `Prop73.lean` is already a polynomial in `z`);
* `moment_img` : the area moments of `P(𝔻)` as a finite sum,
  `∫_{P𝔻} z^j = π ∑_u (P^j P')_u · conj(P_{u+1})` (equation (eq:real) of the manuscript with
  `F = z^j`; obtained by the change of variables `z = P(t)` instead of Green's formula).
-/

@[expose] public section
noncomputable section

namespace SemialgMoments
namespace Conformal

open MeasureTheory Metric Polynomial

/-- A *holomorphic witness* on `Ω`: a nonconstant `q ∈ ℂ[z]` all of whose positive moments
`∫_Ω q(z)^m dA` vanish. -/
def IsHolWitness (Ω : Set ℂ) (q : ℂ[X]) : Prop :=
  0 < q.natDegree ∧ ∀ m : ℕ, 1 ≤ m → ∫ z in Ω, q.eval z ^ m = 0

/-- `δ_hol(Ω)`, the least degree of a holomorphic witness (`⊤` if there is none). -/
def deltaHol (Ω : Set ℂ) : ℕ∞ :=
  sInf ((fun q : ℂ[X] => (q.natDegree : ℕ∞)) '' {q | IsHolWitness Ω q})

theorem deltaHol_le_of_isHolWitness {Ω : Set ℂ} {q : ℂ[X]} (h : IsHolWitness Ω q) :
    deltaHol Ω ≤ (q.natDegree : ℕ∞) :=
  sInf_le ⟨q, h, rfl⟩

theorem le_deltaHol {Ω : Set ℂ} {d : ℕ∞}
    (h : ∀ q : ℂ[X], IsHolWitness Ω q → d ≤ (q.natDegree : ℕ∞)) : d ≤ deltaHol Ω :=
  le_sInf (by rintro _ ⟨q, hq, rfl⟩; exact h q hq)

/-- The plane polynomial `q(x + iy)`. -/
def toPlane (q : ℂ[X]) : MvPolynomial (Fin 2) ℂ := Polynomial.aeval Zpoly q

theorem evC_toPlane (q : ℂ[X]) (z : ℂ) : evC (toPlane q) z = q.eval z := by
  set pt : Fin 2 → ℂ := fun i => if i = 0 then (z.re : ℂ) else (z.im : ℂ)
  have e1 : ∀ f, evC f z = MvPolynomial.aeval pt f := fun f => rfl
  rw [toPlane, e1, ← Polynomial.aeval_algHom_apply, ← e1, evC_Zpoly, Polynomial.coe_aeval_eq_eval]

theorem totalDegree_toPlane_le (q : ℂ[X]) : (toPlane q).totalDegree ≤ q.natDegree := by
  rw [toPlane, Polynomial.aeval_eq_sum_range]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun i hi => ?_)
  refine (MvPolynomial.totalDegree_smul_le _ _).trans ?_
  refine (MvPolynomial.totalDegree_pow _ _).trans ?_
  have h1 := totalDegree_Zpoly_le
  have hi' := Finset.mem_range.mp hi
  calc i * Zpoly.totalDegree ≤ i * 1 := Nat.mul_le_mul_left _ h1
    _ ≤ q.natDegree := by omega

/-- A nonconstant polynomial is not a constant function. -/
theorem exists_eval_ne {q : ℂ[X]} (hq : 0 < q.natDegree) : ∃ z, q.eval z ≠ q.eval 0 := by
  by_contra h
  push Not at h
  have : q = C (q.eval 0) := Polynomial.funext fun z => by simp [h z]
  rw [this, natDegree_C] at hq
  exact lt_irrefl _ hq

theorem isWitness_toPlane {Ω : Set ℂ} {q : ℂ[X]} (h : IsHolWitness Ω q) :
    IsWitness Ω (toPlane q) := by
  obtain ⟨z, hz⟩ := exists_eval_ne h.1
  refine ⟨totalDegree_pos_of_evC_ne (z := z) (w := 0) (by simpa [evC_toPlane] using hz),
    fun m hm => ?_⟩
  simp_rw [evC_toPlane]
  exact h.2 m hm

/-- **`δ ≤ δ_hol`.** -/
theorem delta_le_deltaHol (Ω : Set ℂ) : delta Ω ≤ deltaHol Ω :=
  le_deltaHol fun q hq =>
    (delta_le_of_isWitness (isWitness_toPlane hq)).trans (by exact_mod_cast totalDegree_toPlane_le q)

/-- The image of the unit disc. -/
abbrev img (P : ℂ[X]) : Set ℂ := (fun w => P.eval w) '' ball (0 : ℂ) 1

/-- **`δ_hol(P𝔻) ≤ k + l - 1` whenever `deg P ≤ kl`.**  The witness of `Prop73.lean`,
`z^k (b₀ + b₁ z + ⋯ + b_{l-1} z^{l-1})`, is a polynomial in `z`. -/
theorem deltaHol_image_le_balanced {P : ℂ[X]}
    (hP : P.natDegree ≠ 0) (h0 : P.eval 0 = 0)
    (hinj : Set.InjOn (fun w => P.eval w) (ball 0 1))
    {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l) (hkl : P.natDegree ≤ k * l) :
    deltaHol (img P) ≤ ((k + l - 1 : ℕ) : ℕ∞) := by
  classical
  have hvan : ∀ i : Fin (l - 1),
      MvPolynomial.eval (0 : Fin l → ℂ) (condPoly (img P) l k ((i : ℕ) + 1)) = 0 := by
    intro i
    rw [eval_condPoly hl, specPoly_zero]
    simp
  obtain ⟨b, hb0, hball⟩ := exists_ne_zero_common_zero l (q := l - 1) (by omega)
    (fun i => condPoly (img P) l k ((i : ℕ) + 1)) hvan
  have hsp : specPoly b ≠ 0 := specPoly_ne_zero hb0
  set q : ℂ[X] := X ^ k * specPoly b with hqdef
  have hqne : q ≠ 0 := mul_ne_zero (pow_ne_zero _ X_ne_zero) hsp
  have hdeg : q.natDegree ≤ k + l - 1 := by
    have h1 := natDegree_specPoly_lt hl b
    calc q.natDegree ≤ (X ^ k : ℂ[X]).natDegree + (specPoly b).natDegree := natDegree_mul_le
      _ ≤ k + l - 1 := by rw [natDegree_X_pow]; omega
  have hq0 : q.eval 0 = 0 := by simp [hqdef, zero_pow (by omega : k ≠ 0)]
  have hpos : 0 < q.natDegree := by
    rcases Nat.eq_zero_or_pos q.natDegree with h | h
    · exfalso
      rw [natDegree_eq_zero] at h
      obtain ⟨c, hc⟩ := h
      rw [← hc, eval_C] at hq0
      exact hqne (by rw [← hc, hq0, C_0])
    · exact h
  refine le_trans (deltaHol_le_of_isHolWitness (q := q) ⟨hpos, fun m hm => ?_⟩)
    (by exact_mod_cast hdeg)
  have hev : ∀ z : ℂ, q.eval z ^ m = (z ^ k * (specPoly b).eval z) ^ m := fun z => by
    simp [hqdef]
  simp_rw [hev]
  rcases Nat.lt_or_ge m l with hml | hml
  · have hb := hball ⟨m - 1, by omega⟩
    rw [eval_condPoly hl] at hb
    simpa [Nat.sub_add_cancel hm] using hb
  · exact integral_image_pow_mul _ hP h0 hinj (le_trans hkl (Nat.mul_le_mul_left k hml))

/-- **Theorem `thm:conformal`(1), upper bound: `δ_hol(P𝔻) ≤ ⌈2√n⌉ - 1`.** -/
theorem deltaHol_image_le_ceil_two_sqrt {P : ℂ[X]}
    (hP : P.natDegree ≠ 0) (h0 : P.eval 0 = 0)
    (hinj : Set.InjOn (fun w => P.eval w) (ball 0 1)) :
    deltaHol (img P) ≤ ((ceilTwoSqrt P.natDegree - 1 : ℕ) : ℕ∞) := by
  obtain ⟨k, l, hk, hl, hkl, hn⟩ :=
    exists_balanced (two_le_ceilTwoSqrt hP) (four_mul_le_ceilTwoSqrt_sq P.natDegree)
  have h := deltaHol_image_le_balanced hP h0 hinj hk hl hn
  rwa [hkl] at h

/-! ### Moments as finite sums -/

/-- Integrating a polynomial over `P(𝔻)` is the corresponding combination of moments. -/
theorem integral_img_eval (P r : ℂ[X]) {N : ℕ} (hN : r.natDegree < N) :
    ∫ z in img P, r.eval z = ∑ j ∈ Finset.range N, r.coeff j * ∫ z in img P, z ^ j := by
  have hrw : ∀ z : ℂ, r.eval z = ∑ j ∈ Finset.range N, r.coeff j * z ^ j :=
    fun z => eval_eq_sum_range' hN z
  simp_rw [hrw]
  rw [integral_finsetSum _ (fun j _ => (integrableOn_image_pow P j).const_mul _)]
  exact Finset.sum_congr rfl fun j _ => integral_const_mul _ _

/-- `∫_𝔻 F(t) conj(G(t)) dA = π ∑_u F_u conj(G_u) / (u+1)`. -/
theorem integral_disc_eval_conj (F G : ℂ[X]) {N : ℕ} (hF : F.natDegree < N)
    (hG : G.natDegree < N) :
    ∫ z : ℂ, F.eval z * starRingEnd ℂ (G.eval z) * disc z
      = ∑ u ∈ Finset.range N,
          F.coeff u * starRingEnd ℂ (G.coeff u) * ((Real.pi / (u + 1) : ℝ) : ℂ) := by
  have hrw : ∀ z : ℂ, F.eval z * starRingEnd ℂ (G.eval z) * disc z
      = ∑ u ∈ Finset.range N, ∑ v ∈ Finset.range N,
          F.coeff u * starRingEnd ℂ (G.coeff v) * (z ^ u * (starRingEnd ℂ z) ^ v * disc z) := by
    intro z
    rw [eval_eq_sum_range' hF, eval_eq_sum_range' hG, map_sum, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun v _ => ?_
    simp only [map_mul, map_pow]
    ring
  simp_rw [hrw]
  have hint : ∀ u v : ℕ, Integrable (fun z : ℂ => z ^ u * (starRingEnd ℂ z) ^ v * disc z) :=
    fun u v => integrable_disc_mul ((continuous_pow u).mul (Complex.continuous_conj.pow v))
  rw [integral_finsetSum _ (fun u _ => integrable_finsetSum _ fun v _ => (hint u v).const_mul _)]
  refine Finset.sum_congr rfl fun u hu => ?_
  rw [integral_finsetSum _ (fun v _ => (hint u v).const_mul _)]
  simp_rw [integral_const_mul, integral_disc_pow_conj_eq]
  rw [Finset.sum_eq_single u]
  · simp
  · intro v _ hv
    rw [ite_eq_right_iff.mpr (fun h => absurd h (Ne.symm hv)), mul_zero]
  · intro h; exact absurd hu h

/-- **The moments of `P(𝔻)`.**  `∫_{P𝔻} z^j dA = π ∑_u (P^j P')_u · conj(P_{u+1})`. -/
theorem moment_img (P : ℂ[X]) (hinj : Set.InjOn (fun w => P.eval w) (ball 0 1)) (j : ℕ)
    {N : ℕ} (hN1 : (P ^ j * derivative P).natDegree < N) (hN2 : (derivative P).natDegree < N) :
    ∫ z in img P, z ^ j
      = Real.pi * ∑ u ∈ Finset.range N,
          (P ^ j * derivative P).coeff u * starRingEnd ℂ (P.coeff (u + 1)) := by
  rw [integral_image_ball hinj, integral_ball_eq_disc]
  have h1 : ∀ w : ℂ, ‖(derivative P).eval w‖ ^ 2 • (P.eval w) ^ j * disc w
      = (P ^ j * derivative P).eval w * starRingEnd ℂ ((derivative P).eval w) * disc w := by
    intro w
    have h2 : ((‖(derivative P).eval w‖ ^ 2 : ℝ) : ℂ)
        = (derivative P).eval w * starRingEnd ℂ ((derivative P).eval w) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [eval_mul, eval_pow, Complex.real_smul, h2]
    ring
  simp_rw [h1]
  rw [integral_disc_eval_conj _ _ hN1 hN2, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [coeff_derivative, map_mul]
  have hu : ((u : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero u
  have hc : starRingEnd ℂ ((u : ℂ) + 1) = (u : ℂ) + 1 := by simp
  rw [hc]
  push_cast
  field_simp

end Conformal
end SemialgMoments
