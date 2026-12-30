module

public import SemialgMoments.New.HolomorphicWitness

/-!
# Witnesses and the degree invariant `δ` (survey, §7)

A *witness* on a bounded open planar set `Ω` is a nonconstant `f ∈ ℂ[x,y]` all of whose positive
area moments vanish, and `δ Ω` is the least degree of a witness (`⊤` if there is none).
-/

@[expose] public section
noncomputable section

namespace SemialgMoments

open MeasureTheory Metric Complex MvPolynomial

/-- A plane polynomial evaluated at a complex point, `x = re`, `y = im`. -/
def evC (f : MvPolynomial (Fin 2) ℂ) (z : ℂ) : ℂ :=
  MvPolynomial.eval (fun i => if i = 0 then (z.re : ℂ) else (z.im : ℂ)) f

@[simp] theorem evC_C (c : ℂ) (z : ℂ) : evC (MvPolynomial.C c) z = c := by simp [evC]

/-- The coordinate `z = x + iy` as a plane polynomial. -/
def Zpoly : MvPolynomial (Fin 2) ℂ := MvPolynomial.X 0 + MvPolynomial.C Complex.I * MvPolynomial.X 1

@[simp] theorem evC_Zpoly (z : ℂ) : evC Zpoly z = z := by
  have h1 : ((1 : Fin 2) = 0) = False := by simp
  simp only [evC, Zpoly, map_add, map_mul, eval_X, eval_C, ite_eq_left rfl, h1, ite_false]
  rw [mul_comm]
  exact Complex.re_add_im z

@[simp] theorem evC_pow (f : MvPolynomial (Fin 2) ℂ) (n : ℕ) (z : ℂ) :
    evC (f ^ n) z = evC f z ^ n := by simp [evC]

/-- A nonconstant polynomial all of whose positive area moments on `Ω` vanish. -/
def IsWitness (Ω : Set ℂ) (f : MvPolynomial (Fin 2) ℂ) : Prop :=
  0 < f.totalDegree ∧ ∀ m : ℕ, 1 ≤ m → ∫ z in Ω, evC f z ^ m = 0

/-- `δ Ω`, the least degree of a witness on `Ω`; `⊤` when there is none. -/
def delta (Ω : Set ℂ) : ℕ∞ :=
  sInf ((fun f : MvPolynomial (Fin 2) ℂ => (f.totalDegree : ℕ∞)) '' {f | IsWitness Ω f})

theorem delta_le_of_isWitness {Ω : Set ℂ} {f : MvPolynomial (Fin 2) ℂ}
    (h : IsWitness Ω f) : delta Ω ≤ (f.totalDegree : ℕ∞) :=
  sInf_le ⟨f, h, rfl⟩

/-- A polynomial taking two different values is nonconstant. -/
theorem totalDegree_pos_of_evC_ne {f : MvPolynomial (Fin 2) ℂ} {z w : ℂ}
    (h : evC f z ≠ evC f w) : 0 < f.totalDegree := by
  rcases Nat.eq_zero_or_pos f.totalDegree with h0 | h0
  · exact absurd (by rw [(totalDegree_eq_zero_iff_eq_C.mp h0)]; simp) h
  · exact h0

theorem totalDegree_Zpoly_le : Zpoly.totalDegree ≤ 1 := by
  refine le_trans (totalDegree_add _ _) (max_le (by simp) ?_)
  exact le_trans (totalDegree_mul _ _) (by simp)

/-- **The survey's reduction**: a nonconstant polynomial whose moments vanish from `m₀` on
yields a witness, namely its `m₀`-th power.  (§7: "take a power higher than the last nonzero
index"; the degree may grow considerably.) -/
theorem isWitness_pow_of_eventually {Ω : Set ℂ} {f : MvPolynomial (Fin 2) ℂ} {m₀ : ℕ}
    (hf : 0 < f.totalDegree) (hm₀ : 1 ≤ m₀)
    (hvan : ∀ m : ℕ, m₀ ≤ m → ∫ z in Ω, evC f z ^ m = 0)
    (hpos : 0 < (f ^ m₀).totalDegree) :
    IsWitness Ω (f ^ m₀) := by
  refine ⟨hpos, fun m hm => ?_⟩
  have : ∀ z : ℂ, evC (f ^ m₀) z ^ m = evC f z ^ (m₀ * m) := by
    intro z; rw [evC_pow, ← pow_mul]
  simp_rw [this]
  exact hvan (m₀ * m) (Nat.le_mul_of_pos_right _ hm)

/-- **`δ(P(𝔻)) ≤ deg P`.**  The image of the disc under a nonconstant injective polynomial
admits a witness of degree at most `deg P`, namely `z^{deg P}`.  This is the bound stated in
the survey's "Bending a disc" paragraph; survey Proposition 7.3 sharpens it to `⌈2√n⌉−1`. -/
theorem delta_image_le {P : Polynomial ℂ}
    (hP : P.natDegree ≠ 0) (h0 : P.eval 0 = 0)
    (hinj : Set.InjOn (fun w => P.eval w) (ball 0 1)) :
    delta ((fun w => P.eval w) '' (ball (0 : ℂ) 1)) ≤ (P.natDegree : ℕ∞) := by
  set n := P.natDegree with hn
  have hwit : IsWitness ((fun w => P.eval w) '' (ball (0 : ℂ) 1)) (Zpoly ^ n) := by
    refine ⟨totalDegree_pos_of_evC_ne (z := 0) (w := 1) ?_, fun m hm => ?_⟩
    · simp only [evC_pow, evC_Zpoly]
      simp [zero_pow (by omega : n ≠ 0)]
    · have hz : ∀ z : ℂ, evC (Zpoly ^ n) z ^ m = z ^ (n * m) := by
        intro z; rw [evC_pow, evC_Zpoly, ← pow_mul]
      simp_rw [hz]
      exact moment_image_eq_zero hP h0 hinj (Nat.le_mul_of_pos_right _ hm)
  refine le_trans (delta_le_of_isWitness hwit) ?_
  exact_mod_cast le_trans (totalDegree_pow _ _) (by simpa using Nat.mul_le_mul_left n totalDegree_Zpoly_le)

/-- The two-term combination `b z^k + c z^{k+1}` as a plane polynomial. -/
def twoTerm (b c : ℂ) (k : ℕ) : MvPolynomial (Fin 2) ℂ :=
  MvPolynomial.C b * Zpoly ^ k + MvPolynomial.C c * Zpoly ^ (k + 1)

@[simp] theorem evC_twoTerm (b c : ℂ) (k : ℕ) (z : ℂ) :
    evC (twoTerm b c k) z = b * z ^ k + c * z ^ (k + 1) := by
  simp only [twoTerm, evC, map_add, map_mul, MvPolynomial.eval_C, map_pow]
  rw [show (MvPolynomial.eval fun i => if i = 0 then (z.re : ℂ) else (z.im : ℂ)) Zpoly = z from
    evC_Zpoly z]

theorem totalDegree_twoTerm_le (b c : ℂ) (k : ℕ) :
    (twoTerm b c k).totalDegree ≤ k + 1 := by
  have hpow : ∀ e : ℕ, (Zpoly ^ e).totalDegree ≤ e := fun e =>
    le_trans (MvPolynomial.totalDegree_pow _ _)
      (by simpa using Nat.mul_le_mul_left e totalDegree_Zpoly_le)
  refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ ?_)
  · have h2 := hpow k
    have h3 := MvPolynomial.totalDegree_mul (MvPolynomial.C b) (Zpoly ^ k)
    rw [MvPolynomial.totalDegree_C] at h3
    omega
  · have h2 := hpow (k + 1)
    have h3 := MvPolynomial.totalDegree_mul (MvPolynomial.C c) (Zpoly ^ (k + 1))
    rw [MvPolynomial.totalDegree_C] at h3
    omega

/-- **`δ(P(𝔻)) ≤ ⌈n/2⌉ + 1`** for `n = deg P`.  A sharpening of `delta_image_le`: taking a
*two-term* combination `b z^k + c z^{k+1}` with `2k ≥ n` leaves exactly one condition, and that
condition is linear, so it has a nonzero solution without any appeal to the projective dimension
theorem.  Survey Proposition 7.3 asserts the stronger `⌈2√n⌉ − 1`, whose proof needs `l` terms
and hence `l − 1` homogeneous conditions of degrees `1, …, l − 1`. -/
theorem delta_image_le_half {P : Polynomial ℂ}
    (hP : P.natDegree ≠ 0) (h0 : P.eval 0 = 0)
    (hinj : Set.InjOn (fun w => P.eval w) (ball 0 1)) :
    delta ((fun w => P.eval w) '' (ball (0 : ℂ) 1))
      ≤ (((P.natDegree + 1) / 2 + 1 : ℕ) : ℕ∞) := by
  classical
  set n := P.natDegree with hn
  set Ω := (fun w => P.eval w) '' (ball (0 : ℂ) 1) with hΩ
  set k := (n + 1) / 2 with hk
  have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hP
  have hk1 : 1 ≤ k := by omega
  have hkn : n ≤ k * 2 := by omega
  obtain ⟨b, c, hbc, hlin⟩ : ∃ b c : ℂ, (b ≠ 0 ∨ c ≠ 0) ∧
      b * (∫ z in Ω, z ^ k) + c * (∫ z in Ω, z ^ (k + 1)) = 0 := by
    by_cases h : (∫ z in Ω, z ^ k) = 0
    · exact ⟨1, 0, Or.inl one_ne_zero, by simp [h]⟩
    · exact ⟨(∫ z in Ω, z ^ (k + 1)), -(∫ z in Ω, z ^ k), Or.inr (neg_ne_zero.mpr h), by ring⟩
  obtain ⟨z₀, hz₀⟩ : ∃ z : ℂ, b * z ^ k + c * z ^ (k + 1) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have hpoly : (Polynomial.C b * Polynomial.X ^ k
        + Polynomial.C c * Polynomial.X ^ (k + 1) : Polynomial ℂ) = 0 :=
      Polynomial.funext fun z => by simpa using hcon z
    have hb := congrArg (fun q : Polynomial ℂ => q.coeff k) hpoly
    have hc := congrArg (fun q : Polynomial ℂ => q.coeff (k + 1)) hpoly
    simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] at hb hc
    rcases hbc with h | h
    · exact h hb
    · exact h hc
  have hwit : IsWitness Ω (twoTerm b c k) := by
    refine ⟨totalDegree_pos_of_evC_ne (z := z₀) (w := 0) ?_, fun m hm => ?_⟩
    · simpa [zero_pow (by omega : k ≠ 0), zero_pow (by omega : k + 1 ≠ 0)] using hz₀
    · simp only [evC_twoTerm]
      rcases Nat.lt_or_ge m 2 with hm2 | hm2
      · have hm1 : m = 1 := by omega
        subst hm1
        simp only [pow_one]
        rw [MeasureTheory.integral_add ((integrableOn_image_pow P k).const_mul _)
          ((integrableOn_image_pow P (k + 1)).const_mul _),
          MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
        exact hlin
      · exact integral_image_two_term b c hP h0 hinj
          (le_trans hkn (Nat.mul_le_mul_left k hm2))
  exact le_trans (delta_le_of_isWitness hwit) (by exact_mod_cast totalDegree_twoTerm_le b c k)

end SemialgMoments

end
end
