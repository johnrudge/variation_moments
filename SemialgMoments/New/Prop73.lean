module

public import SemialgMoments.New.Witness
public import SemialgMoments.New.HolomorphicWitness
public import SemialgMoments.New.ProjDim

/-!
# The holomorphic witness bound, the existence half

`δ(P𝔻) ≤ ⌈2√n⌉ - 1` for `n = deg P`.  The three ingredients are now all available:

* `integral_image_pow_mul` — for `m` with `km ≥ n` the `m`-th moment of `z^k g(z)` vanishes for
  every `g`, so only finitely many conditions survive;
* `exists_ne_zero_common_zero` — the projective dimension theorem, which solves them: there are
  `l - 1` conditions in `l` unknown coefficients, and each vanishes at the origin;
* `exists_balanced` — the optimisation `min (k + l - 1)` subject to `kl ≥ n`.
-/

@[expose] public section
noncomputable section

namespace SemialgMoments

open MeasureTheory Metric MvPolynomial

/-- The generic polynomial of degree `< l`, with its coefficients as indeterminates. -/
def genCoeffPoly (l : ℕ) : Polynomial (MvPolynomial (Fin l) ℂ) :=
  ∑ i : Fin l, Polynomial.C (MvPolynomial.X i) * Polynomial.X ^ (i : ℕ)

/-- Its specialisation at a coefficient vector. -/
def specPoly {l : ℕ} (b : Fin l → ℂ) : Polynomial ℂ :=
  ∑ i : Fin l, Polynomial.C (b i) * Polynomial.X ^ (i : ℕ)

theorem map_genPoly {l : ℕ} (b : Fin l → ℂ) :
    (genCoeffPoly l).map (MvPolynomial.eval b) = specPoly b := by
  simp [genCoeffPoly, specPoly, Polynomial.map_sum]

theorem specPoly_zero (l : ℕ) : specPoly (0 : Fin l → ℂ) = 0 := by
  simp [specPoly]

theorem natDegree_specPoly_lt {l : ℕ} (hl : 1 ≤ l) (b : Fin l → ℂ) :
    (specPoly b).natDegree < l := by
  have h : (specPoly b).natDegree ≤ l - 1 := by
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ => ?_
    have hi : (i : ℕ) < l := i.isLt
    calc (Polynomial.C (b i) * Polynomial.X ^ (i : ℕ)).natDegree
        ≤ (i : ℕ) := by
          simpa using Polynomial.natDegree_C_mul_le (b i) (Polynomial.X ^ (i : ℕ))
      _ ≤ l - 1 := by omega
  omega

theorem natDegree_specPoly_pow_lt {l : ℕ} (hl : 1 ≤ l) (b : Fin l → ℂ) (m : ℕ) :
    ((specPoly b) ^ m).natDegree < (l - 1) * m + 1 := by
  have h := natDegree_specPoly_lt hl b
  calc ((specPoly b) ^ m).natDegree ≤ m * (specPoly b).natDegree := Polynomial.natDegree_pow_le
    _ ≤ m * (l - 1) := Nat.mul_le_mul_left m (by omega)
    _ < (l - 1) * m + 1 := by rw [Nat.mul_comm]; omega

/-- The `m`-th surviving moment condition, as a polynomial in the unknown coefficients. -/
def condPoly (Ω : Set ℂ) (l k m : ℕ) : MvPolynomial (Fin l) ℂ :=
  ∑ j ∈ Finset.range ((l - 1) * m + 1),
    ((genCoeffPoly l) ^ m).coeff j * MvPolynomial.C (∫ z in Ω, z ^ (k * m + j))

theorem eval_condPoly {P : Polynomial ℂ} {l : ℕ} (hl : 1 ≤ l) (k m : ℕ) (b : Fin l → ℂ) :
    MvPolynomial.eval b (condPoly ((fun w => P.eval w) '' (ball (0 : ℂ) 1)) l k m)
      = ∫ z in (fun w => P.eval w) '' (ball (0 : ℂ) 1),
          (z ^ k * (specPoly b).eval z) ^ m := by
  rw [integral_image_pow_mul_eq k m ((l - 1) * m + 1) (specPoly b)
    (natDegree_specPoly_pow_lt hl b m)]
  rw [condPoly, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, MvPolynomial.eval_C]
  congr 1
  rw [← Polynomial.coeff_map, Polynomial.map_pow, map_genPoly]

theorem coeff_specPoly {l : ℕ} (b : Fin l → ℂ) (i : Fin l) :
    (specPoly b).coeff (i : ℕ) = b i := by
  classical
  rw [specPoly, Polynomial.finsetSum_coeff]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ite_eq_right (by
      intro h; exact hj (Fin.ext h.symm)), mul_zero]
  · intro h; exact absurd (Finset.mem_univ i) h

theorem specPoly_ne_zero {l : ℕ} {b : Fin l → ℂ} (hb : b ≠ 0) : specPoly b ≠ 0 := by
  intro hcon
  apply hb
  funext i
  have := coeff_specPoly b i
  rw [hcon] at this
  simpa using this.symm

/-- The witness built from a coefficient vector: `∑ bᵢ z^{k+i}`. -/
def genWitness {l : ℕ} (b : Fin l → ℂ) (k : ℕ) : MvPolynomial (Fin 2) ℂ :=
  ∑ i : Fin l, MvPolynomial.C (b i) * Zpoly ^ (k + (i : ℕ))

@[simp] theorem evC_genWitness {l : ℕ} (b : Fin l → ℂ) (k : ℕ) (z : ℂ) :
    evC (genWitness b k) z = z ^ k * (specPoly b).eval z := by
  have hz : evC Zpoly z = z := evC_Zpoly z
  rw [genWitness, evC, map_sum, specPoly, Polynomial.eval_finsetSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, MvPolynomial.eval_C, map_pow]
  rw [show MvPolynomial.eval (fun i => if i = 0 then (z.re : ℂ) else (z.im : ℂ)) Zpoly = z from hz]
  rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, pow_add]
  ring

theorem totalDegree_genWitness_le {l : ℕ} (b : Fin l → ℂ) (k : ℕ) (hl : 1 ≤ l) :
    (genWitness b k).totalDegree ≤ k + l - 1 := by
  refine le_trans (MvPolynomial.totalDegree_finsetSum _ _) ?_
  refine Finset.sup_le fun i _ => ?_
  have hi : (i : ℕ) < l := i.isLt
  refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  refine le_trans (MvPolynomial.totalDegree_pow _ _) ?_
  have := totalDegree_Zpoly_le
  calc (k + (i : ℕ)) * Zpoly.totalDegree ≤ (k + (i : ℕ)) * 1 :=
        Nat.mul_le_mul_left _ totalDegree_Zpoly_le
    _ = k + (i : ℕ) := by ring
    _ ≤ k + l - 1 := by omega

/-- **The holomorphic witness bound, the existence half, in balanced form.**  If `k, l ≥ 1` and
`deg P ≤ k·l`, then `P 𝔻` carries a witness of degree at most `k + l - 1`.

The `l - 1` moment conditions that are not automatic are polynomials in the `l` unknown
coefficients vanishing at the origin, so the projective dimension theorem solves them. -/
theorem delta_image_le_balanced {P : Polynomial ℂ}
    (hP : P.natDegree ≠ 0) (h0 : P.eval 0 = 0)
    (hinj : Set.InjOn (fun w => P.eval w) (ball 0 1))
    {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l) (hkl : P.natDegree ≤ k * l) :
    delta ((fun w => P.eval w) '' (ball (0 : ℂ) 1)) ≤ ((k + l - 1 : ℕ) : ℕ∞) := by
  classical
  have hvan : ∀ i : Fin (l - 1),
      MvPolynomial.eval (0 : Fin l → ℂ)
        (condPoly ((fun w => P.eval w) '' (ball (0 : ℂ) 1)) l k ((i : ℕ) + 1)) = 0 := by
    intro i
    rw [eval_condPoly hl, specPoly_zero]
    simp
  obtain ⟨b, hb0, hball⟩ := exists_ne_zero_common_zero l (q := l - 1) (by omega)
    (fun i => condPoly ((fun w => P.eval w) '' (ball (0 : ℂ) 1)) l k ((i : ℕ) + 1)) hvan
  have hsp : specPoly b ≠ 0 := specPoly_ne_zero hb0
  have hqne : (Polynomial.X ^ k * specPoly b : Polynomial ℂ) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero) hsp
  obtain ⟨z₀, hz₀⟩ : ∃ z : ℂ, z ^ k * (specPoly b).eval z ≠ 0 := by
    by_contra hcon
    push Not at hcon
    refine hqne (Polynomial.funext fun z => ?_)
    simpa using hcon z
  refine le_trans (delta_le_of_isWitness (f := genWitness b k) ⟨?_, ?_⟩) ?_
  · refine totalDegree_pos_of_evC_ne (z := z₀) (w := 0) ?_
    rw [evC_genWitness, evC_genWitness]
    simpa [zero_pow (by omega : k ≠ 0)] using hz₀
  · intro m hm
    have hev : ∀ z : ℂ, evC (genWitness b k) z ^ m = (z ^ k * (specPoly b).eval z) ^ m :=
      fun z => by rw [evC_genWitness]
    simp_rw [hev]
    rcases Nat.lt_or_ge m l with hml | hml
    · have hidx : m - 1 < l - 1 := by omega
      have hb := hball ⟨m - 1, hidx⟩
      rw [eval_condPoly hl] at hb
      simpa [Nat.sub_add_cancel hm] using hb
    · exact integral_image_pow_mul _ hP h0 hinj (le_trans hkl (Nat.mul_le_mul_left k hml))
  · exact_mod_cast totalDegree_genWitness_le b k hl

/-- **The holomorphic witness bound, the existence half.**  For every `s` with `4·deg P ≤ s²`,

  `δ(P 𝔻) ≤ s - 1`.

Taking `s` least, that is `s = ⌈2√n⌉` for `n = deg P`, this is the bound
`δ(P𝔻) ≤ ⌈2√n⌉ - 1`.

The three ingredients: `exists_balanced` chooses `k + l = s` with `kl ≥ n`,
`integral_image_pow_mul` disposes of every moment condition with `m ≥ l`, and
`exists_ne_zero_common_zero` — the projective dimension theorem — solves the `l - 1` that
remain. -/
theorem delta_image_le_sqrt {P : Polynomial ℂ}
    (hP : P.natDegree ≠ 0) (h0 : P.eval 0 = 0)
    (hinj : Set.InjOn (fun w => P.eval w) (ball 0 1))
    {s : ℕ} (hs : 2 ≤ s) (hns : 4 * P.natDegree ≤ s ^ 2) :
    delta ((fun w => P.eval w) '' (ball (0 : ℂ) 1)) ≤ ((s - 1 : ℕ) : ℕ∞) := by
  obtain ⟨k, l, hk, hl, hkl, hn⟩ := exists_balanced hs hns
  have h := delta_image_le_balanced hP h0 hinj hk hl hn
  rwa [hkl] at h

/-- `⌈2√n⌉`, written as the least `s` with `4n ≤ s²`. -/
def ceilTwoSqrt (n : ℕ) : ℕ :=
  if (Nat.sqrt (4 * n)) ^ 2 = 4 * n then Nat.sqrt (4 * n) else Nat.sqrt (4 * n) + 1

theorem four_mul_le_ceilTwoSqrt_sq (n : ℕ) : 4 * n ≤ (ceilTwoSqrt n) ^ 2 := by
  unfold ceilTwoSqrt
  split
  · next h => exact le_of_eq h.symm
  · exact Nat.le_of_lt (Nat.lt_succ_sqrt' (4 * n))

theorem two_le_ceilTwoSqrt {n : ℕ} (hn : n ≠ 0) : 2 ≤ ceilTwoSqrt n := by
  by_contra hcon
  push Not at hcon
  have h := four_mul_le_ceilTwoSqrt_sq n
  have hle : ceilTwoSqrt n ≤ 1 := by omega
  have h2 : (ceilTwoSqrt n) ^ 2 ≤ 1 := by
    calc (ceilTwoSqrt n) ^ 2 ≤ 1 ^ 2 := Nat.pow_le_pow_left hle 2
      _ = 1 := by norm_num
  omega

/-- **The holomorphic witness bound, the existence half, in terms of `⌈2√n⌉`.**

  `δ(P 𝔻) ≤ ⌈2√n⌉ - 1`,  `n = deg P`. -/
theorem delta_image_le_ceil_two_sqrt {P : Polynomial ℂ}
    (hP : P.natDegree ≠ 0) (h0 : P.eval 0 = 0)
    (hinj : Set.InjOn (fun w => P.eval w) (ball 0 1)) :
    delta ((fun w => P.eval w) '' (ball (0 : ℂ) 1))
      ≤ ((ceilTwoSqrt P.natDegree - 1 : ℕ) : ℕ∞) :=
  delta_image_le_sqrt hP h0 hinj (two_le_ceilTwoSqrt hP) (four_mul_le_ceilTwoSqrt_sq _)

end SemialgMoments

end
end
