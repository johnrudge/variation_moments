module

public import SemialgMoments.New.Witness

/-!
# What agreement through a fixed degree does and does not decide (the matching claim)

The matching claim produces, for each `N`, two strictly convex analytic domains of area `π` that
agree on every `∫ xⁱyʲ dA` with `i + j ≤ N`, one with `δ_alg = ∞` and the other carrying a witness
`zᵏ` for some `k > N`.  The construction deforms boundaries and is not formalised.

What *is* proved here is the accompanying remark, which is what makes the claim sharp:
agreement through total degree `N` **does** determine `∫ fᵐ` for every polynomial `f` of degree
`d` with `dm ≤ N` — so the two domains of the claim agree on the first `⌊N/d⌋` moments of every
degree-`d` observable, and yet this still fails to decide whether a witness exists.
-/

@[expose] public section
noncomputable section

namespace SemialgMoments

open MeasureTheory

/-- The mixed monomial `z ↦ (Re z)ⁱ (Im z)ʲ`, as a function `ℂ → ℂ`. -/
def mixedMonomial (i j : ℕ) (z : ℂ) : ℂ := (z.re : ℂ) ^ i * (z.im : ℂ) ^ j

/-- **Agreement through degree `N` is agreement on every polynomial of degree at most `N`.**
If two domains have the same mixed moments up to total degree `N`, then they give the same
integral to every polynomial observable of total degree at most `N`. -/
theorem integral_agree_of_mixed_agree {Ω₁ Ω₂ : Set ℂ} {N : ℕ}
    (hint₁ : ∀ i j : ℕ, IntegrableOn (mixedMonomial i j) Ω₁ volume)
    (hint₂ : ∀ i j : ℕ, IntegrableOn (mixedMonomial i j) Ω₂ volume)
    (h : ∀ i j : ℕ, i + j ≤ N →
      ∫ z in Ω₁, mixedMonomial i j z = ∫ z in Ω₂, mixedMonomial i j z)
    {g : MvPolynomial (Fin 2) ℂ} (hdeg : g.totalDegree ≤ N) :
    ∫ z in Ω₁, evC g z = ∫ z in Ω₂, evC g z := by
  have hev : ∀ z : ℂ, evC g z
      = ∑ s ∈ g.support, g.coeff s * mixedMonomial (s 0) (s 1) z := by
    intro z
    rw [evC, MvPolynomial.eval_eq']
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Fin.prod_univ_two]
    simp [mixedMonomial]
  have hdegs : ∀ s ∈ g.support, s 0 + s 1 ≤ N := by
    intro s hs
    have h1 : s.sum (fun _ e => e) ≤ g.totalDegree := MvPolynomial.le_totalDegree hs
    have h2 : s.sum (fun _ e => e) = s 0 + s 1 := by
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]
    omega
  simp_rw [hev]
  rw [MeasureTheory.integral_finsetSum _ (fun s _ => ((hint₁ (s 0) (s 1)).const_mul _)),
    MeasureTheory.integral_finsetSum _ (fun s _ => ((hint₂ (s 0) (s 1)).const_mul _))]
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
    h (s 0) (s 1) (hdegs s hs)]

/-- **The sharpness remark for the matching claim.**  Agreement through total degree `N`
determines the first `⌊N/d⌋` moments of every observable of degree `d`: if `deg f ≤ d` and
`d * m ≤ N`, the two domains give the same `∫ fᵐ`.  The claim's force is that this is still not
enough to decide whether a witness exists. -/
theorem integral_pow_agree_of_mixed_agree {Ω₁ Ω₂ : Set ℂ} {N : ℕ}
    (hint₁ : ∀ i j : ℕ, IntegrableOn (mixedMonomial i j) Ω₁ volume)
    (hint₂ : ∀ i j : ℕ, IntegrableOn (mixedMonomial i j) Ω₂ volume)
    (h : ∀ i j : ℕ, i + j ≤ N →
      ∫ z in Ω₁, mixedMonomial i j z = ∫ z in Ω₂, mixedMonomial i j z)
    {f : MvPolynomial (Fin 2) ℂ} {d m : ℕ} (hdeg : f.totalDegree ≤ d) (hm : d * m ≤ N) :
    ∫ z in Ω₁, evC f z ^ m = ∫ z in Ω₂, evC f z ^ m := by
  have hpow : ∀ z : ℂ, evC f z ^ m = evC (f ^ m) z := by
    intro z; rw [evC, evC, map_pow]
  simp_rw [hpow]
  refine integral_agree_of_mixed_agree hint₁ hint₂ h ?_
  calc (f ^ m).totalDegree ≤ m * f.totalDegree := MvPolynomial.totalDegree_pow f m
    _ ≤ m * d := Nat.mul_le_mul_left m hdeg
    _ = d * m := Nat.mul_comm m d
    _ ≤ N := hm

end SemialgMoments

end
end
