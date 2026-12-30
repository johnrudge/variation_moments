module

public import SemialgMoments.New.SASpan

/-!
# The variable count in a Mellin integral (the filtered principal parts lemma)

The filtered principal parts lemma asserts `[w^{-j}] ∫ r^w g ∈ 𝒮_{N-j}` for `j ≥ 1`.  Its proof is a
count of how many variables each ingredient of the Mellin expansion costs.  Two of those ingredients
are elementary identities, and they are proved here.

* `integral_monomial_unit` — a Taylor monomial integrates one variable out of the cube and
  contributes the factor `(κw + λ + l + 1)⁻¹`.  This is where the poles in `w` come from, and
  where a variable disappears.
* `log_eq_integral` — **a logarithm costs exactly one variable**:
  `log u = ∫₀¹ (u-1)/(1 + v(u-1)) dv`.  The integrand is semialgebraic in `(u, v)`, so each
  logarithm produced by the expansion is realised by a single extra integration, which is the
  step that keeps the count at `N - j` rather than letting it grow.

The reduction that produces these integrands (the monomial reduction of the cube paper, by
rectilinearisation) is `monomialReduction` in `New/FilteredReduction.lean`, and the lemma itself
is proved in `New/FilteredPrincipalParts.lean` (`filtered_principal_parts`).
-/

@[expose] public section
noncomputable section

namespace SemialgMoments

open MeasureTheory intervalIntegral

/-- **A monomial integrates one variable out of the unit cube**, leaving the factor
`(a + 1)⁻¹`.  In the Mellin expansion `a = κ_i w + λ_i + l`, so this is the source both of the
poles in `w` and of the drop in the number of variables. -/
theorem integral_monomial_unit {a : ℝ} (ha : -1 < a) :
    ∫ y in (0:ℝ)..1, y ^ a = (a + 1)⁻¹ := by
  have h1 : (0:ℝ) < a + 1 := by linarith
  rw [integral_rpow (Or.inl ha), Real.one_rpow, Real.zero_rpow (ne_of_gt h1), sub_zero, one_div]

/-- **A logarithm costs one variable.**  For `u > 0`,
`log u = ∫₀¹ (u-1)/(1 + v(u-1)) dv`, an integral of a semialgebraic function of `(u, v)` over a
single extra variable.  This is the identity which keeps the variable count in
the filtered principal parts lemma from growing when the Mellin expansion produces logarithms. -/
theorem log_eq_integral {u : ℝ} (hu : 0 < u) :
    Real.log u = ∫ v in (0:ℝ)..1, (u - 1) / (1 + v * (u - 1)) := by
  have hpos : ∀ v ∈ Set.uIcc (0:ℝ) 1, 0 < 1 + v * (u - 1) := by
    intro v hv
    rw [Set.uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)] at hv
    have h0 : 0 ≤ v := hv.1
    have h1 : v ≤ 1 := hv.2
    rcases eq_or_lt_of_le h1 with rfl | hlt
    · nlinarith
    · nlinarith [mul_nonneg h0 hu.le]
  have hderiv : ∀ v ∈ Set.uIcc (0:ℝ) 1,
      HasDerivAt (fun y : ℝ => Real.log (1 + y * (u - 1)))
        ((u - 1) / (1 + v * (u - 1))) v := by
    intro v hv
    have hb : HasDerivAt (fun y : ℝ => 1 + y * (u - 1)) (u - 1) v := by
      simpa using ((hasDerivAt_id v).mul_const (u - 1)).const_add 1
    simpa using hb.log (ne_of_gt (hpos v hv))
  have hcont : ContinuousOn (fun v : ℝ => (u - 1) / (1 + v * (u - 1))) (Set.uIcc 0 1) := by
    apply ContinuousOn.div continuousOn_const
    · fun_prop
    · exact fun v hv => ne_of_gt (hpos v hv)
  rw [integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable)]
  simp

end SemialgMoments

end
end
