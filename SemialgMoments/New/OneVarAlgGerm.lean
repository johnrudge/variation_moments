module

public import SemialgMoments.New.OneVarClaimWronsk
public import Mathlib.RingTheory.Algebraic.Integral
public import Mathlib.Algebra.Polynomial.Reverse

/-!
# Germs algebraic over `ℚ̄[t]`

`AlgAt z₀ f`: the germ of `f` on the punctured neighbourhood of `z₀` is algebraic over `ℚ̄[t]`,
i.e. `P(z, f z) = 0` for `z ≠ z₀` near `z₀`, for some non-zero `P ∈ ℚ̄[t][w]` (`algAt_iff`).

The algebraic germs form a ring (Mathlib: `Subalgebra.algebraicClosure`, applied to the ring of
germs on the punctured neighbourhood, an algebra over `ℚ̄[t]`), closed under inverses
(`AlgAt.inv`) and, for holomorphic germs, under differentiation (`AlgAt.deriv`, implicit
differentiation of a relation of minimal degree).
-/

@[expose] public section
noncomputable section

open Filter Topology Polynomial Problem26

namespace SemialgMoments.OneVar

/-- Evaluation of `P ∈ ℚ̄[t][w]` at `(z, w)`. -/
def bev (P : KZ.Qbar[X][X]) (z w : ℂ) : ℂ :=
  P.eval₂ (eval₂RingHom (algebraMap KZ.Qbar ℂ) z) w

/-- `ℚ̄[t]` as functions. -/
def polyFun : KZ.Qbar[X] →+* (ℂ → ℂ) :=
  RingHom.pi fun z => eval₂RingHom (algebraMap KZ.Qbar ℂ) z

@[simp] theorem polyFun_apply (c : KZ.Qbar[X]) (z : ℂ) :
    polyFun c z = c.eval₂ (algebraMap KZ.Qbar ℂ) z := rfl

/-- Germs on the punctured neighbourhood of `z₀`. -/
abbrev PGerm (z₀ : ℂ) : Type := Germ (𝓝[≠] z₀) ℂ

/-- The germ of a function, as a ring homomorphism. -/
abbrev pg (z₀ : ℂ) : (ℂ → ℂ) →+* PGerm z₀ := Germ.coeRingHom (𝓝[≠] z₀)

theorem pg_eq_iff {z₀ : ℂ} {f g : ℂ → ℂ} : pg z₀ f = pg z₀ g ↔ f =ᶠ[𝓝[≠] z₀] g :=
  Germ.coe_eq

theorem pg_eq_zero_iff {z₀ : ℂ} {f : ℂ → ℂ} : pg z₀ f = 0 ↔ ∀ᶠ z in 𝓝[≠] z₀, f z = 0 := by
  rw [← map_zero (pg z₀), pg_eq_iff]
  rfl

/-- The `ℚ̄[t]`-algebra structure on the germs. -/
@[instance_reducible]
def germAlgebra (z₀ : ℂ) : Algebra KZ.Qbar[X] (PGerm z₀) := ((pg z₀).comp polyFun).toAlgebra

attribute [local instance] germAlgebra

theorem algebraMap_pgerm (z₀ : ℂ) (c : KZ.Qbar[X]) :
    algebraMap KZ.Qbar[X] (PGerm z₀) c = pg z₀ (polyFun c) := rfl

/-- The germ of `f` at `z₀` (punctured) is algebraic over `ℚ̄[t]`. -/
def AlgAt (z₀ : ℂ) (f : ℂ → ℂ) : Prop := IsAlgebraic KZ.Qbar[X] (pg z₀ f)

theorem aeval_pg (z₀ : ℂ) (f : ℂ → ℂ) (P : KZ.Qbar[X][X]) :
    aeval (pg z₀ f) P = pg z₀ (fun z => bev P z (f z)) := by
  rw [aeval_def]
  have h1 : algebraMap KZ.Qbar[X] (PGerm z₀) = (pg z₀).comp polyFun := rfl
  rw [h1, ← hom_eval₂]
  congr 1
  funext z
  have h2 := hom_eval₂ P polyFun (Pi.evalRingHom (fun _ : ℂ => ℂ) z) f
  exact h2

theorem algAt_iff {z₀ : ℂ} {f : ℂ → ℂ} :
    AlgAt z₀ f ↔ ∃ P : KZ.Qbar[X][X], P ≠ 0 ∧ ∀ᶠ z in 𝓝[≠] z₀, bev P z (f z) = 0 := by
  unfold AlgAt IsAlgebraic
  simp only [aeval_pg, pg_eq_zero_iff]

theorem bev_eq_sum (P : KZ.Qbar[X][X]) (z w : ℂ) :
    bev P z w = ∑ i ∈ Finset.range (P.natDegree + 1),
      (P.coeff i).eval₂ (algebraMap KZ.Qbar ℂ) z * w ^ i := by
  rw [bev, eval₂_eq_sum_range]
  rfl

namespace AlgAt

variable {z₀ : ℂ} {f g : ℂ → ℂ}

theorem congr (hf : AlgAt z₀ f) (h : f =ᶠ[𝓝[≠] z₀] g) : AlgAt z₀ g := by
  unfold AlgAt at *
  rwa [← pg_eq_iff.2 h]

theorem add (hf : AlgAt z₀ f) (hg : AlgAt z₀ g) : AlgAt z₀ (f + g) := by
  unfold AlgAt at *
  rw [map_add]
  exact (Subalgebra.algebraicClosure KZ.Qbar[X] (PGerm z₀)).add_mem hf hg

theorem mul (hf : AlgAt z₀ f) (hg : AlgAt z₀ g) : AlgAt z₀ (f * g) := by
  unfold AlgAt at *
  rw [map_mul]
  exact (Subalgebra.algebraicClosure KZ.Qbar[X] (PGerm z₀)).mul_mem hf hg

theorem neg (hf : AlgAt z₀ f) : AlgAt z₀ (-f) := by
  unfold AlgAt at *
  rw [map_neg]
  exact (Subalgebra.algebraicClosure KZ.Qbar[X] (PGerm z₀)).neg_mem hf

theorem sub (hf : AlgAt z₀ f) (hg : AlgAt z₀ g) : AlgAt z₀ (f - g) := by
  unfold AlgAt at *
  rw [map_sub]
  exact (Subalgebra.algebraicClosure KZ.Qbar[X] (PGerm z₀)).sub_mem hf hg

theorem pow (hf : AlgAt z₀ f) (n : ℕ) : AlgAt z₀ (f ^ n) := by
  unfold AlgAt at *
  rw [map_pow]
  exact (Subalgebra.algebraicClosure KZ.Qbar[X] (PGerm z₀)).pow_mem hf n

theorem sum {ι : Type*} (s : Finset ι) {F : ι → ℂ → ℂ} (h : ∀ i ∈ s, AlgAt z₀ (F i)) :
    AlgAt z₀ (∑ i ∈ s, F i) := by
  unfold AlgAt at *
  rw [map_sum]
  exact (Subalgebra.algebraicClosure KZ.Qbar[X] (PGerm z₀)).sum_mem h

theorem prod {ι : Type*} (s : Finset ι) {F : ι → ℂ → ℂ} (h : ∀ i ∈ s, AlgAt z₀ (F i)) :
    AlgAt z₀ (∏ i ∈ s, F i) := by
  unfold AlgAt at *
  rw [map_prod]
  exact (Subalgebra.algebraicClosure KZ.Qbar[X] (PGerm z₀)).prod_mem h

theorem fun_sum {ι : Type*} (s : Finset ι) {F : ι → ℂ → ℂ} (h : ∀ i ∈ s, AlgAt z₀ (F i)) :
    AlgAt z₀ (fun z => ∑ i ∈ s, F i z) := by
  have := sum s h
  have e : (∑ i ∈ s, F i) = fun z => ∑ i ∈ s, F i z := by
    funext z; simp
  rwa [e] at this

theorem fun_prod {ι : Type*} (s : Finset ι) {F : ι → ℂ → ℂ} (h : ∀ i ∈ s, AlgAt z₀ (F i)) :
    AlgAt z₀ (fun z => ∏ i ∈ s, F i z) := by
  have := prod s h
  have e : (∏ i ∈ s, F i) = fun z => ∏ i ∈ s, F i z := by
    funext z; simp
  rwa [e] at this

theorem fun_add (hf : AlgAt z₀ f) (hg : AlgAt z₀ g) : AlgAt z₀ (fun z => f z + g z) := hf.add hg

theorem fun_mul (hf : AlgAt z₀ f) (hg : AlgAt z₀ g) : AlgAt z₀ (fun z => f z * g z) := hf.mul hg

theorem fun_neg (hf : AlgAt z₀ f) : AlgAt z₀ (fun z => -f z) := hf.neg

theorem fun_sub (hf : AlgAt z₀ f) (hg : AlgAt z₀ g) : AlgAt z₀ (fun z => f z - g z) := hf.sub hg

theorem fun_pow (hf : AlgAt z₀ f) (n : ℕ) : AlgAt z₀ (fun z => f z ^ n) := hf.pow n

end AlgAt

theorem algAt_polyFun (z₀ : ℂ) (c : KZ.Qbar[X]) : AlgAt z₀ (polyFun c) :=
  (Subalgebra.algebraicClosure KZ.Qbar[X] (PGerm z₀)).algebraMap_mem c

/-- A polynomial with algebraic coefficients. -/
theorem algAt_eval (z₀ : ℂ) {p : ℂ[X]} (hp : ∀ i, p.coeff i ∈ KZ.Qbar) :
    AlgAt z₀ (fun z => p.eval z) := by
  obtain ⟨p₀, rfl⟩ := QPoly.mem_range hp
  have e : (fun z => (p₀.map (algebraMap KZ.Qbar ℂ)).eval z) = polyFun p₀ := by
    funext z
    rw [eval_map]
    rfl
  rw [e]
  exact algAt_polyFun z₀ p₀

theorem algAt_const (z₀ : ℂ) {c : ℂ} (hc : c ∈ KZ.Qbar) : AlgAt z₀ (fun _ => c) := by
  have := algAt_eval z₀ (p := C c) (fun i => by
    rw [coeff_C]; split_ifs
    · exact hc
    · exact zero_mem _)
  simpa using this

theorem algAt_id (z₀ : ℂ) : AlgAt z₀ (fun z => z) := by
  have := algAt_eval z₀ (p := X) (fun i => by
    rw [coeff_X]; split_ifs
    · exact one_mem _
    · exact zero_mem _)
  simpa using this

theorem ratCast_mem_qbar (q : ℚ) : ((q : ℚ) : ℂ) ∈ KZ.Qbar := by
  have := KZ.Qbar.algebraMap_mem q
  rwa [eq_ratCast] at this

/-- The algebra map `ℚ̄[t] → germs` is injective. -/
theorem polyFun_germ_ne_zero (z₀ : ℂ) {c : KZ.Qbar[X]} (hc : c ≠ 0) : pg z₀ (polyFun c) ≠ 0 := by
  intro h
  rw [pg_eq_zero_iff] at h
  set q : ℂ[X] := c.map (algebraMap KZ.Qbar ℂ) with hq
  have hq0 : q ≠ 0 := by
    rw [hq, Ne, Polynomial.map_eq_zero_iff (algebraMap KZ.Qbar ℂ).injective]
    exact hc
  have han : AnalyticAt ℂ (fun z => q.eval z) z₀ := q.differentiable.analyticAt z₀
  have h1 : ∀ᶠ z in 𝓝[≠] z₀, q.eval z = 0 := by
    filter_upwards [h] with z hz
    rw [hq, eval_map]
    exact hz
  have h2 := han.frequently_zero_iff_eventually_zero.1 h1.frequently
  have hinf : {z : ℂ | q.eval z = 0}.Infinite := infinite_of_mem_nhds z₀ h2
  exact hq0 (Polynomial.eq_zero_of_infinite_isRoot q hinf)

namespace AlgAt

variable {z₀ : ℂ} {f g : ℂ → ℂ}

/-- The inverse of an algebraic germ without zeros near `z₀`. -/
theorem inv (hf : AlgAt z₀ f) (hne : ∀ᶠ z in 𝓝[≠] z₀, f z ≠ 0) : AlgAt z₀ (fun z => (f z)⁻¹) := by
  unfold AlgAt at *
  have h1 : pg z₀ (fun z => (f z)⁻¹) * pg z₀ f = 1 := by
    rw [← map_mul, ← map_one (pg z₀), pg_eq_iff]
    filter_upwards [hne] with z hz
    simp [hz]
  let _ : Invertible (pg z₀ f) := ⟨pg z₀ (fun z => (f z)⁻¹), h1, by rw [mul_comm]; exact h1⟩
  exact IsAlgebraic.invOf hf

theorem div (hf : AlgAt z₀ f) (hg : AlgAt z₀ g) (hne : ∀ᶠ z in 𝓝[≠] z₀, g z ≠ 0) :
    AlgAt z₀ (fun z => f z / g z) := by
  simp only [div_eq_mul_inv]
  exact hf.fun_mul (hg.inv hne)

/-- **Implicit differentiation.**  The derivative of a holomorphic algebraic germ is algebraic. -/
theorem deriv (hf : AlgAt z₀ f) (han : AnalyticAt ℂ f z₀) : AlgAt z₀ (deriv f) := by
  classical
  -- a relation of minimal degree
  have hex : ∃ n, ∃ P : KZ.Qbar[X][X], P ≠ 0 ∧ aeval (pg z₀ f) P = 0 ∧ P.natDegree = n := by
    obtain ⟨P, hP0, hP⟩ := hf
    exact ⟨_, P, hP0, hP, rfl⟩
  obtain ⟨P, hP0, hP, hdeg⟩ := Nat.find_spec hex
  have hmin : ∀ Q : KZ.Qbar[X][X], Q ≠ 0 → Q.natDegree < P.natDegree →
      aeval (pg z₀ f) Q ≠ 0 := by
    intro Q hQ0 hlt hQ
    rw [hdeg] at hlt
    exact Nat.find_min hex hlt ⟨Q, hQ0, hQ, rfl⟩
  -- `P` is not constant
  have hd : P.natDegree ≠ 0 := by
    intro h0
    rw [eq_C_of_natDegree_eq_zero h0, aeval_C] at hP
    exact polyFun_germ_ne_zero z₀ (fun h => hP0 (by rw [eq_C_of_natDegree_eq_zero h0, h, C_0])) hP
  set d := P.natDegree with hd'
  -- the two functions of the implicit differentiation
  let cF : ℂ → ℂ := fun z => ∑ i ∈ Finset.range (d + 1),
    polyFun (derivative (P.coeff i)) z * f z ^ i
  let bF : ℂ → ℂ := fun z => ∑ i ∈ Finset.range (d + 1),
    polyFun (P.coeff i) z * ((i : ℂ) * f z ^ (i - 1))
  have hcF : AlgAt z₀ cF := AlgAt.fun_sum _ fun i _ =>
    (algAt_polyFun z₀ _).fun_mul (hf.fun_pow i)
  have hbF : AlgAt z₀ bF := AlgAt.fun_sum _ fun i _ =>
    (algAt_polyFun z₀ _).fun_mul ((algAt_const z₀ (by
      have := ratCast_mem_qbar (i : ℚ)
      rwa [Rat.cast_natCast] at this)).fun_mul (hf.fun_pow (i - 1)))
  -- `bF` is the value of the derivative of `P`
  have hbval : aeval (pg z₀ f) (derivative P) = pg z₀ bF := by
    rw [aeval_pg, pg_eq_iff]
    refine Eventually.of_forall fun z => ?_
    simp only [bF]
    conv_lhs => rw [P.as_sum_range_C_mul_X_pow]
    rw [derivative_sum, bev, eval₂_finsetSum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [derivative_C_mul_X_pow, eval₂_mul, eval₂_C, eval₂_pow, eval₂_X, map_mul]
    simp only [polyFun_apply, coe_eval₂RingHom, map_natCast]
    ring
  have hder0 : derivative P ≠ 0 := by
    intro h
    exact hd (Polynomial.derivative_eq_zero.1 h)
  have hb0 : pg z₀ bF ≠ 0 := by
    rw [← hbval]
    exact hmin _ hder0 (natDegree_derivative_lt hd)
  have hban : AnalyticAt ℂ bF z₀ := by
    refine Finset.analyticAt_fun_sum _ fun i _ => ?_
    have h1 : AnalyticAt ℂ (fun z => polyFun (P.coeff i) z) z₀ := by
      have e : (fun z => polyFun (P.coeff i) z) =
          fun z => ((P.coeff i).map (algebraMap KZ.Qbar ℂ)).eval z := by
        funext z; rw [eval_map]; rfl
      rw [e]
      exact (Polynomial.differentiable _).analyticAt z₀
    exact h1.mul (analyticAt_const.mul (han.pow (i - 1)))
  have hbne : ∀ᶠ z in 𝓝[≠] z₀, bF z ≠ 0 := by
    rcases hban.eventually_eq_zero_or_eventually_ne_zero with h | h
    · exact absurd (pg_eq_zero_iff.2 (h.filter_mono nhdsWithin_le_nhds)) hb0
    · exact h
  -- the relation holds near every point of the punctured neighbourhood
  have hrel : ∀ᶠ z in 𝓝[≠] z₀, bev P z (f z) = 0 := by
    rw [aeval_pg, pg_eq_zero_iff] at hP
    exact hP
  have hrel' : ∀ᶠ z in 𝓝[≠] z₀, ∀ᶠ y in 𝓝 z, bev P y (f y) = 0 := by
    have := eventually_eventually_nhdsWithin.2 hrel
    filter_upwards [this, self_mem_nhdsWithin] with z hz hzne
    rwa [IsOpen.nhdsWithin_eq isOpen_compl_singleton hzne] at hz
  have hkey : ∀ᶠ z in 𝓝[≠] z₀, cF z + bF z * _root_.deriv f z = 0 := by
    filter_upwards [hrel', han.eventually_analyticAt.filter_mono nhdsWithin_le_nhds]
      with z hz hfz
    have hfd : HasDerivAt f (_root_.deriv f z) z := hfz.differentiableAt.hasDerivAt
    have h1 : HasDerivAt (fun y => ∑ i ∈ Finset.range (d + 1),
        ((P.coeff i).map (algebraMap KZ.Qbar ℂ)).eval y * f y ^ i)
        (∑ i ∈ Finset.range (d + 1),
          ((derivative ((P.coeff i).map (algebraMap KZ.Qbar ℂ))).eval z * f z ^ i +
            ((P.coeff i).map (algebraMap KZ.Qbar ℂ)).eval z *
              ((i : ℂ) * f z ^ (i - 1) * _root_.deriv f z))) z :=
      HasDerivAt.fun_sum fun i _ => (Polynomial.hasDerivAt _ z).mul (hfd.fun_pow i)
    have h2 : (fun y => ∑ i ∈ Finset.range (d + 1),
        ((P.coeff i).map (algebraMap KZ.Qbar ℂ)).eval y * f y ^ i) =ᶠ[𝓝 z] fun _ => 0 := by
      filter_upwards [hz] with y hy
      rw [bev_eq_sum] at hy
      rw [← hy]
      exact Finset.sum_congr rfl fun i _ => by rw [eval_map]
    have h3 := (h1.congr_of_eventuallyEq h2.symm).unique (hasDerivAt_const z (0 : ℂ))
    rw [← h3]
    simp only [cF, bF, polyFun_apply, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [derivative_map, eval_map, eval_map]
    ring
  have hfin : (fun z => -cF z / bF z) =ᶠ[𝓝[≠] z₀] _root_.deriv f := by
    filter_upwards [hkey, hbne] with z hz hb
    field_simp
    linear_combination -hz
  exact (hcF.fun_neg.div hbF hbne).congr hfin

theorem iteratedDeriv (hf : AlgAt z₀ f) (han : AnalyticAt ℂ f z₀) (k : ℕ) :
    AlgAt z₀ (iteratedDeriv k f) := by
  induction k with
  | zero => simpa using hf
  | succ k ih =>
    rw [iteratedDeriv_succ]
    refine ih.deriv ?_
    rw [iteratedDeriv_eq_iterate]
    exact han.iterated_deriv k

end AlgAt

/-- **Substitution `t ↦ 1/t`.**  If `P(1/z, ψ z) = 0` near `z₀ ≠ 0`, then `ψ` is algebraic. -/
theorem algAt_of_bev_inv {z₀ : ℂ} (hz₀ : z₀ ≠ 0) {ψ : ℂ → ℂ} {P : KZ.Qbar[X][X]} (hP : P ≠ 0)
    (h : ∀ᶠ z in 𝓝[≠] z₀, bev P z⁻¹ (ψ z) = 0) : AlgAt z₀ ψ := by
  classical
  set N := P.support.sup fun i => (P.coeff i).natDegree with hN
  have hle : ∀ i, (P.coeff i).natDegree ≤ N := by
    intro i
    by_cases hi : i ∈ P.support
    · exact Finset.le_sup (f := fun i => (P.coeff i).natDegree) hi
    · rw [notMem_support_iff.1 hi]; simp
  let Q : KZ.Qbar[X][X] := ∑ i ∈ Finset.range (P.natDegree + 1),
    C (reflect N (P.coeff i)) * X ^ i
  have hQc : Q.coeff P.natDegree = reflect N (P.coeff P.natDegree) := by
    simp only [Q, finsetSum_coeff, coeff_C_mul, coeff_X_pow]
    rw [Finset.sum_eq_single P.natDegree]
    · simp
    · intro i _ hi
      simp [hi.symm]
    · intro h; simp at h
  have hQ0 : Q ≠ 0 := by
    intro hQ
    have h1 : reflect N (P.coeff P.natDegree) = 0 := by rw [← hQc, hQ, coeff_zero]
    rw [reflect_eq_zero_iff] at h1
    exact hP (leadingCoeff_eq_zero.1 h1)
  refine algAt_iff.2 ⟨Q, hQ0, ?_⟩
  have hne : ∀ᶠ z in 𝓝[≠] z₀, z ≠ 0 :=
    (continuousAt_id.eventually_ne hz₀).filter_mono nhdsWithin_le_nhds
  filter_upwards [h, hne] with z hz hz0
  have key : bev Q z (ψ z) * (z⁻¹) ^ N = bev P z⁻¹ (ψ z) := by
    rw [bev_eq_sum P]
    simp only [Q, bev, eval₂_finsetSum, eval₂_mul, eval₂_C, eval₂_pow, eval₂_X, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    let _ : Invertible (z⁻¹) := invertibleOfNonzero (inv_ne_zero hz0)
    have h1 := eval₂_reflect_mul_pow (algebraMap KZ.Qbar ℂ) (z⁻¹) N (P.coeff i) (hle i)
    rw [invOf_eq_inv, inv_inv] at h1
    simp only [coe_eval₂RingHom]
    rw [← h1]
    ring
  have h2 : bev Q z (ψ z) * (z⁻¹) ^ N = 0 := by rw [key, hz]
  rcases mul_eq_zero.1 h2 with h3 | h3
  · exact h3
  · exact absurd h3 (pow_ne_zero _ (inv_ne_zero hz0))

/-- A bivariate polynomial over `ℂ` with algebraic coefficients comes from `ℚ̄[t][w]`. -/
theorem exists_lift_qbar {p : ℂ[X][X]} (hp : ∀ i j, (p.coeff i).coeff j ∈ KZ.Qbar) :
    ∃ P : KZ.Qbar[X][X], P.map (mapRingHom (algebraMap KZ.Qbar ℂ)) = p := by
  have : p ∈ Polynomial.lifts (mapRingHom (algebraMap KZ.Qbar ℂ)) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro i
    obtain ⟨c, hc⟩ := QPoly.mem_range (p := p.coeff i) (hp i)
    exact ⟨c, hc⟩
  exact (Polynomial.mem_lifts _).1 this

theorem bev_lift (P : KZ.Qbar[X][X]) (z w : ℂ) :
    ((P.map (mapRingHom (algebraMap KZ.Qbar ℂ))).map (evalRingHom z)).eval w = bev P z w := by
  rw [Polynomial.map_map, eval_map, bev]
  congr 1
  ext c
  · simp
  · simp

/-- `D f` is algebraic when `f` is a holomorphic algebraic germ and `D` has algebraic
coefficients. -/
theorem algAt_app {z₀ : ℂ} {f : ℂ → ℂ} (hf : AlgAt z₀ f) (han : AnalyticAt ℂ f z₀)
    (D : BranchClaim.DiffOp) (hD : D.IsAlg) : AlgAt z₀ (D.app f) :=
  AlgAt.fun_sum _ fun k _ => (algAt_eval z₀ (hD k)).fun_mul (hf.iteratedDeriv han k)

end SemialgMoments.OneVar

end
end
