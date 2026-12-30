module

public import SemialgMoments.Families.Reducible
public import SemialgMoments.PairThms

/-!
# The augmentation input of Lemma lattice

`lattice_aug`: if the moments are not all zero, then a rational combination `∑ a_g G_g` of
continuations of `G` vanishes only when `∑ a_g = 0`. This is proved from Theorem B and
(invpi), without fibre homology: otherwise `G` would be a rational combination of branch
differences, so its Taylor coefficients would lie in `πP`.

Consequences:
* `thmD_fd`: Theorem D with only the finite dimensionality input of Lemma lattice.
* `cor_algebraic_uncond`: Corollary reducible, algebraic case, with no extra hypothesis.
-/

@[expose] public section
noncomputable section

open Filter Topology Set Metric Complex Polynomial Finset
open scoped Classical

namespace SemialgMoments.ThmE.Analytic

open SemialgMoments.Monodromy SemialgMoments.DiffWr SemialgMoments.ArithVar Problem26

variable {S : Set ℂ} (hS : S.Finite) {τ : ℝ}

local notation "FNτ" => FN (t₀ := (τ : ℂ)) hS
local notation "NRτ" => NR (τ : ℂ) hS
local notation "ιN" => algebraMap NRτ FNτ

theorem piP_neg' {c : ℂ} (h : piP (-c)) : piP c := by
  obtain ⟨p, hp, hc⟩ := h
  exact ⟨-p, neg_mem hp, by rw [mul_neg, ← hc, neg_neg]⟩

/-- **The augmentation input of Lemma lattice.** -/
theorem lattice_aug (h0S : (0 : ℂ) ∈ S) (hτ0 : 0 < τ) (hray : RayFree S τ) {q : ℕ}
    {M : ℕ → ℂ} (hM : HasPres (q + 1) M) (halg : ∀ m, M m ∈ KZ.Qbar) {ρ : ℝ} (hτρ : τ < ρ)
    (hg : PSEval.AbsConv (PowerSeries.mk M) ρ) (x : NRτ)
    (hx : rep (x : O S (τ : ℂ)) =ᶠ[𝓝 (τ : ℂ)] PSEval.eval (PowerSeries.mk M))
    (hM0 : ∃ m, M m ≠ 0) :
    ∀ a : MonoidAlgebra ℚ (Γ S (τ : ℂ)), act FNτ (Γ S (τ : ℂ)) a (ιN x) = 0 →
      aug (Γ S (τ : ℂ)) a = 0 := by
  have ht₀ : (τ : ℂ) ∉ S := hray τ hτ0 le_rfl
  intro a ha
  by_contra hs
  obtain ⟨y, ℓ, hℓ, hy, hact, haug⟩ := act_mem_NR hS ht₀ x a
  set s0 := aug (Γ S (τ : ℂ)) a with hs0
  set sp := a.coeff.support
  -- the vanishing combination
  have hZ' : (∑ g ∈ sp, polyN hS (Polynomial.C ((a.coeff g : ℚ) : ℂ)) * y g : NRτ) = 0 := by
    apply IsFractionRing.injective NRτ FNτ
    rw [← hact, ha, map_zero]
  set c : Γ S (τ : ℂ) → ℚ := fun g => a.coeff g / s0 with hc
  have hc1 : ∑ g ∈ sp, c g = 1 := by
    simp only [hc, ← Finset.sum_div, ← haug]; exact div_self hs
  have hZ : (∑ g ∈ sp, polyN hS (Polynomial.C ((c g : ℚ) : ℂ)) * y g : NRτ) = 0 := by
    have : (∑ g ∈ sp, polyN hS (Polynomial.C ((c g : ℚ) : ℂ)) * y g : NRτ) =
        polyN hS (Polynomial.C ((s0⁻¹ : ℚ) : ℂ)) *
          ∑ g ∈ sp, polyN hS (Polynomial.C ((a.coeff g : ℚ) : ℂ)) * y g := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [← mul_assoc, ← polyN_mul, ← Polynomial.C_mul]
      congr 3
      simp only [hc]; push_cast; ring
    rw [this, hZ', mul_zero]
  have hrel : polyN hS 1 * ∑ k ∈ range (0 + 1), polyN hS ((fun _ => (1 : ℂ[X])) k) *
      dN hS k (∑ g ∈ sp, polyN hS (Polynomial.C ((c g : ℚ) : ℂ)) * y g) = polyN hS 0 := by
    rw [hZ, polyN_zero' hS]
    simp [dN_zero']
  obtain ⟨m0, Q2', -, hQ2eq, hcong⟩ := core_cong hS h0S hτ0 hray hM halg hτρ hg x hx sp c hc1
    y ℓ hℓ hy 0 (fun _ => 1) (fun _ => QPoly.one) 1 0 one_ne_zero hrel
  have hm0 : m0 = 0 := by
    by_contra h
    have := congrArg (Polynomial.eval 0) hQ2eq
    rw [eval_one, eval_mul, eval_pow, eval_X, zero_pow h, zero_mul] at this
    exact one_ne_zero this
  subst hm0
  set Gf : ℂ → ℂ := PSEval.eval (PowerSeries.mk M) with hGfdef
  have hρ0 : 0 < ρ := lt_trans hτ0 hτρ
  have hGsum : ∀ t : ℂ, ‖t‖ < ρ → HasSum (fun m => M m * t ^ m) (Gf t) := fun t ht => by
    simpa using PSEval.hasSum_eval hg ht.le
  have hT := opsT_of_hasSum (f := Gf) (b := M)
    (by filter_upwards [ball_mem_nhds (0 : ℂ) hρ0] with z hz
        exact hGsum z (mem_ball_zero_iff.1 hz))
  obtain ⟨m, hm⟩ := hM0
  apply hm
  have h := hcong m
  have e1 : (fun w => (0 : ℂ[X]).eval w / Q2'.eval w) = fun w => (0 : ℂ[X]).eval w := by
    funext w; simp
  have e2 : (fun w => w ^ 0 * ∑ k ∈ range (0 + 1), ((fun _ => (1 : ℂ[X])) k).eval w *
      iteratedDeriv k (PSEval.eval (PowerSeries.mk M)) w) = Gf := by
    funext w; simp [hGfdef]
  rw [e1, e2, opsT_poly, coeff_zero, zero_sub, hT.2 m] at h
  exact eq_zero_of_piP (halg m) (piP_neg' h)

/-- `G ≠ 0` when the moments are not all zero. -/
theorem x_ne_zero_of (h0S : (0 : ℂ) ∈ S) (hτ0 : 0 < τ) (hray : RayFree S τ) {q : ℕ}
    {M : ℕ → ℂ} (hM : HasPres (q + 1) M) (halg : ∀ m, M m ∈ KZ.Qbar) {ρ : ℝ} (hτρ : τ < ρ)
    (hg : PSEval.AbsConv (PowerSeries.mk M) ρ) (x : NRτ)
    (hx : rep (x : O S (τ : ℂ)) =ᶠ[𝓝 (τ : ℂ)] PSEval.eval (PowerSeries.mk M))
    (hM0 : ∃ m, M m ≠ 0) : x ≠ 0 := by
  intro hx0
  have := lattice_aug hS h0S hτ0 hray hM halg hτρ hg x hx hM0 (MonoidAlgebra.single 1 1)
    (by rw [hx0, map_zero, map_zero])
  rw [aug_single] at this
  exact one_ne_zero this

/-- A rational structure of finite dimension gives finite complex dimension. -/
theorem fd_of_fdQ {E : Type*} [AddCommGroup E] [Module ℂ E] [Module ℚ E] [IsScalarTower ℚ ℂ E]
    (O : Set E) (hfd : FiniteDimensional ℚ (Submodule.span ℚ O)) :
    FiniteDimensional ℂ (Submodule.span ℂ O) := by
  set N := Submodule.span ℚ O
  obtain ⟨T, hT⟩ := (Module.Finite.fg_top : (⊤ : Submodule ℚ N).FG)
  set T' : Set E := (fun t : N => (t : E)) '' (T : Set N)
  have hT' : T'.Finite := (T.finite_toSet).image _
  have hle : Submodule.span ℂ O ≤ Submodule.span ℂ T' := by
    rw [Submodule.span_le]
    intro o ho
    have h1 : (⟨o, Submodule.subset_span ho⟩ : N) ∈ Submodule.span ℚ (T : Set N) := by
      rw [hT]; exact Submodule.mem_top
    have h2 : o ∈ Submodule.span ℚ T' := by
      have := Submodule.mem_map_of_mem (f := N.subtype) h1
      rwa [Submodule.map_span] at this
    exact Submodule.span_le_restrictScalars ℚ ℂ T' h2
  have : FiniteDimensional ℂ (Submodule.span ℂ T') := FiniteDimensional.span_of_finite ℂ hT'
  exact Submodule.finiteDimensional_of_le hle

/-- **Theorem D**, with only the finite dimensionality input of Lemma lattice. -/
theorem thmD_fd (h0S : (0 : ℂ) ∈ S) (hτ0 : 0 < τ) (hray : RayFree S τ) {q : ℕ} {M : ℕ → ℂ}
    (hM : HasPres (q + 1) M) (halg : ∀ m, M m ∈ KZ.Qbar) (hM0 : ∃ m, M m ≠ 0) {ρ : ℝ}
    (hτρ : τ < ρ) (hg : PSEval.AbsConv (PowerSeries.mk M) ρ) (x : NRτ)
    (hx : rep (x : O S (τ : ℂ)) =ᶠ[𝓝 (τ : ℂ)] PSEval.eval (PowerSeries.mk M))
    (V : Submodule ℂ FNτ)
    (hspan : V = Submodule.span ℂ (Set.range fun γ : Γ S (τ : ℂ) => γ • ιN x))
    (hfd : FiniteDimensional ℚ (Submodule.span ℚ (Set.range fun γ : Γ S (τ : ℂ) => γ • ιN x))) :
    Submodule.span ℂ (Set.range fun γ : Γ S (τ : ℂ) => γ • ιN x - ιN x) ≠ V ∧
      ∀ U : Submodule ℂ FNτ, Inv (Γ := Γ S (τ : ℂ)) V U → U ≠ V →
        U ≤ Submodule.span ℂ (Set.range fun γ : Γ S (τ : ℂ) => γ • ιN x - ιN x) :=
  have : FiniteDimensional ℂ V := hspan ▸ fd_of_fdQ _ hfd
  thmD hS h0S hτ0 hray hM halg hτρ hg x hx
    (x_ne_zero_of hS h0S hτ0 hray hM halg hτρ hg x hx hM0) V hspan
    ⟨hfd, lattice_aug hS h0S hτ0 hray hM halg hτρ hg x hx hM0⟩

theorem eval_mk_zero : PSEval.eval (PowerSeries.mk fun _ => (0 : ℂ)) = 0 := by
  funext t; simp [PSEval.eval]

/-- **Corollary reducible, algebraic case**, with no further hypothesis: if `G` is algebraic over
`ℂ(t)` then it is a rational function. -/
theorem cor_algebraic_uncond (h0S : (0 : ℂ) ∈ S) (hτ0 : 0 < τ) (hray : RayFree S τ) {q : ℕ}
    {M : ℕ → ℂ} (hM : HasPres (q + 1) M) (halg : ∀ m, M m ∈ KZ.Qbar) {ρ : ℝ} (hτρ : τ < ρ)
    (hg : PSEval.AbsConv (PowerSeries.mk M) ρ) (x : NRτ)
    (hx : rep (x : O S (τ : ℂ)) =ᶠ[𝓝 (τ : ℂ)] PSEval.eval (PowerSeries.mk M))
    (p : Polynomial FNτ) (hp : p ≠ 0) (hpK : ∀ i, p.coeff i ∈ Set.range (ψ hS (τ := τ)))
    (hroot : p.eval (ιN x) = 0) :
    ιN x ∈ Set.range (ψ hS (τ := τ)) := by
  by_cases hM0 : ∃ m, M m ≠ 0
  · exact cor_algebraic hS h0S hτ0 hray hM halg hτρ hg x hx p hp hpK hroot
      (lattice_aug hS h0S hτ0 hray hM halg hτρ hg x hx hM0)
  · push Not at hM0
    have hM' : M = fun _ => 0 := funext hM0
    have hx0 : x = 0 := by
      apply NR_ext
      refine hx.trans ?_
      refine EventuallyEq.trans ?_ (rep_zero_NR hS).symm
      rw [hM', eval_mk_zero]
    exact ⟨0, by rw [hx0, map_zero, map_zero]⟩

/-- **Corollary reducible**, with only the finite dimensionality input of Lemma lattice. -/
theorem cor_reducible_fd (h0S : (0 : ℂ) ∈ S) (hτ0 : 0 < τ) (hray : RayFree S τ) {q : ℕ}
    {M : ℕ → ℂ} (hM : HasPres (q + 1) M) (halg : ∀ m, M m ∈ KZ.Qbar) {ρ : ℝ} (hτρ : τ < ρ)
    (hg : PSEval.AbsConv (PowerSeries.mk M) ρ) (x : NRτ)
    (hx : rep (x : O S (τ : ℂ)) =ᶠ[𝓝 (τ : ℂ)] PSEval.eval (PowerSeries.mk M))
    (V : Submodule ℂ FNτ)
    (hspan : V = Submodule.span ℂ (Set.range fun γ : Γ S (τ : ℂ) => γ • ιN x))
    (hfd : FiniteDimensional ℚ (Submodule.span ℚ (Set.range fun γ : Γ S (τ : ℂ) => γ • ιN x)))
    (hcr : ∀ U : Submodule ℂ FNτ, Inv (Γ := Γ S (τ : ℂ)) V U →
      ∃ C : Submodule ℂ FNτ, Inv (Γ := Γ S (τ : ℂ)) V C ∧ U ⊓ C = ⊥ ∧ U ⊔ C = V) :
    ιN x ∈ Set.range (ψ hS (τ := τ)) := by
  by_cases hM0 : ∃ m, M m ≠ 0
  · have : FiniteDimensional ℂ V := hspan ▸ fd_of_fdQ _ hfd
    exact cor_reducible hS h0S hτ0 hray hM halg hτρ hg x hx V hspan
      ⟨hfd, lattice_aug hS h0S hτ0 hray hM halg hτρ hg x hx hM0⟩ hcr
  · push Not at hM0
    have hM' : M = fun _ => 0 := funext hM0
    have hx0 : x = 0 := by
      apply NR_ext
      refine hx.trans ?_
      refine EventuallyEq.trans ?_ (rep_zero_NR hS).symm
      rw [hM', eval_mk_zero]
    exact ⟨0, by rw [hx0, map_zero, map_zero]⟩

end SemialgMoments.ThmE.Analytic
