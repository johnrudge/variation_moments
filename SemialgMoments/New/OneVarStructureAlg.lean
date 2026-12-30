module

public import SemialgMoments.New.OneVarStructureDefs
public import SemialgMoments.Monodromy.PuiseuxConvergent
public import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
public import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.FieldTheory.RatFunc.Basic
public import Mathlib.RingTheory.Localization.Integral
public import Mathlib.Algebra.Polynomial.Lifts

/-!
# One-variable structure theorem (milestone B1): field theory of algebraic function germs

`exists_curve`: if `f = f1 + i f2` and `w = w1 + i w2` near `x0`, the four real functions being
holomorphically extendable and algebraic over `ℚ̄(x)`, and `f` is not locally constant, then
`w` is algebraic over `ℚ̄(f)`, witnessed by a polynomial separable over `ℂ(s)`.
-/

@[expose] public section
noncomputable section

open Polynomial Filter Topology

namespace SemialgMoments.OneVar

open Monodromy

section FieldTheory

open IntermediateField

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- A nonzero polynomial with coefficients in the range of `f` is a lift. -/
lemma partA_exists_lift {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S) (Q : S[X])
    (h : ∀ n, Q.coeff n ∈ Set.range f) : ∃ q : R[X], q.map f = Q :=
  (Polynomial.mem_lifts _).mp ((Polynomial.lifts_iff_coeff_lifts _).mpr h)

lemma partA_isAlgebraic_of_poly (F : IntermediateField K L) {s : L} (Q : L[X]) (hQ : Q ≠ 0)
    (hc : ∀ n, Q.coeff n ∈ F) (h : Q.eval s = 0) : IsAlgebraic F s := by
  obtain ⟨q, rfl⟩ := partA_exists_lift (algebraMap F L) Q (fun n => ⟨⟨_, hc n⟩, rfl⟩)
  refine ⟨q, fun h0 => hQ (by rw [h0, Polynomial.map_zero]), ?_⟩
  rwa [aeval_def, ← eval_map]

/-- Exchange lemma. -/
lemma partA_exchange {ξ S : L} (hS : IsAlgebraic K⟮ξ⟯ S) (hT : Transcendental K S) :
    IsAlgebraic K⟮S⟯ ξ := by
  by_cases hne : ξ = S
  · subst hne
    exact isAlgebraic_algebraMap (⟨ξ, mem_adjoin_simple_self K ξ⟩ : K⟮ξ⟯)
  by_contra hξ
  rw [isAlgebraic_adjoin_iff] at hS hξ
  have h1 : AlgebraicIndepOn K (id : L → L) {S} :=
    (algebraicIndependent_singleton_iff (⟨S, rfl⟩ : ({S} : Set L))).mpr hT
  have h2 : AlgebraicIndepOn K (id : L → L) {ξ, S} :=
    (AlgebraicIndepOn.insert_iff (by simpa using hne)).mpr
      ⟨h1, (Set.image_id ({S} : Set L)).symm ▸ hξ⟩
  rw [Set.pair_comm] at h2
  have h3 := ((AlgebraicIndepOn.insert_iff (by simpa using Ne.symm hne)).mp h2).2
  exact h3 ((Set.image_id ({ξ} : Set L)).symm ▸ hS)

/-- Transitivity through the exchange lemma. -/
theorem partA_alg_trans {ξ S W : L} (hS : IsAlgebraic K⟮ξ⟯ S) (hW : IsAlgebraic K⟮ξ⟯ W)
    (hT : Transcendental K S) : IsAlgebraic K⟮S⟯ W := by
  have hξ := partA_exchange hS hT
  let A := algebraicClosure K⟮S⟯ L
  have hle : K⟮ξ⟯ ≤ A.restrictScalars K := by
    rw [adjoin_simple_le_iff]
    exact (mem_algebraicClosure_iff).mpr hξ
  obtain ⟨q, hq, hq0⟩ := hW
  have hA : IsAlgebraic A W := by
    refine partA_isAlgebraic_of_poly A (q.map (algebraMap K⟮ξ⟯ L))
      ((Polynomial.map_ne_zero_iff (algebraMap K⟮ξ⟯ L).injective).mpr hq) (fun n => ?_) ?_
    · rw [coeff_map]; exact hle (q.coeff n).2
    · rwa [eval_map, ← aeval_def]
  exact hA.restrictScalars K⟮S⟯

/-- Clearing denominators in the minimal polynomial over `K(S)`. -/
theorem partA_exists_sep [CharZero K] {S W : L} (hT : Transcendental K S)
    (hW : IsAlgebraic K⟮S⟯ W) :
    ∃ p0 : K[X][X], (p0.map (algebraMap K[X] (RatFunc K))).Separable ∧
      (p0.map (aeval S : K[X] →ₐ[K] L).toRingHom).eval W = 0 := by
  have hinj : Function.Injective (aeval S : K[X] →ₐ[K] L).toRingHom :=
    transcendental_iff_injective.mp hT
  let φ : RatFunc K →+* L := IsFractionRing.lift hinj
  have hφ : ∀ q : K[X], φ (algebraMap K[X] (RatFunc K) q) = aeval S q := fun q =>
    IsFractionRing.lift_algebraMap hinj q
  let F : IntermediateField K L := Subfield.toIntermediateField φ.fieldRange (fun x =>
    ⟨algebraMap K[X] (RatFunc K) (C x), by rw [hφ, aeval_C]⟩)
  have hle : K⟮S⟯ ≤ F := by
    rw [adjoin_simple_le_iff]
    exact ⟨algebraMap K[X] (RatFunc K) X, by rw [hφ, aeval_X]⟩
  obtain ⟨q, hq, hq0⟩ := hW
  obtain ⟨g, hg⟩ := partA_exists_lift φ (q.map (algebraMap K⟮S⟯ L)) (fun n => by
    rw [coeff_map]; exact hle (q.coeff n).2)
  let _ : Algebra (RatFunc K) L := φ.toAlgebra
  have halg : IsAlgebraic (RatFunc K) W := by
    refine ⟨g, fun h0 => hq ?_, ?_⟩
    · apply Polynomial.map_injective _ (algebraMap K⟮S⟯ L).injective
      rw [← hg, h0, Polynomial.map_zero, Polynomial.map_zero]
    · rw [aeval_def, ← eval_map]
      change eval W (g.map φ) = 0
      rw [hg, eval_map, ← aeval_def]; exact hq0
  have hint : IsIntegral (RatFunc K) W := halg.isIntegral
  set m := minpoly (RatFunc K) W with hm
  have hsep : m.Separable := (minpoly.irreducible hint).separable
  have hm0 : eval₂ φ W m = 0 := minpoly.aeval (RatFunc K) W
  obtain ⟨b, hb, hbm⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors K[X]) m
  refine ⟨IsLocalization.integerNormalization (nonZeroDivisors K[X]) m, ?_, ?_⟩
  · rw [hbm, Algebra.smul_def, Polynomial.algebraMap_apply]
    refine Separable.unit_mul (Polynomial.isUnit_C.mpr (IsUnit.mk0 _ ?_)) hsep
    exact (map_ne_zero_iff _ (IsFractionRing.injective K[X] (RatFunc K))).mpr
      (nonZeroDivisors.ne_zero hb)
  · have hcomp : (aeval S : K[X] →ₐ[K] L).toRingHom = φ.comp (algebraMap K[X] (RatFunc K)) :=
      RingHom.ext fun q => (hφ q).symm
    rw [hcomp, ← Polynomial.map_map, hbm, Algebra.smul_def, Polynomial.algebraMap_apply,
      eval_map, eval₂_mul, hm0, mul_zero]

end FieldTheory

section Analytic

open LaurentSeries Problem26.KZ IntermediateField

lemma partA_atZero_pow {s : LaurentSeries ℂ} {F : ℂ → ℂ} (h : AtZero s F) (n : ℕ) :
    AtZero (s ^ n) (fun t => F t ^ n) := by
  induction n with
  | zero => exact AtZero.one.congr (Eventually.of_forall fun t => by simp)
  | succ n ih =>
    rw [pow_succ]
    exact (ih.mul h).congr (Eventually.of_forall fun t => by simp [pow_succ])

lemma partA_atZero_sum {ι : Type*} (T : Finset ι) {s : ι → LaurentSeries ℂ} {F : ι → ℂ → ℂ}
    (h : ∀ i ∈ T, AtZero (s i) (F i)) :
    AtZero (∑ i ∈ T, s i) (fun t => ∑ i ∈ T, F i t) := by
  classical
  induction T using Finset.induction_on with
  | empty => exact AtZero.zero.congr (Eventually.of_forall fun t => by simp)
  | @insert i T hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

lemma partA_atZero_aeval {s : LaurentSeries ℂ} {F : ℂ → ℂ} (h : AtZero s F) (q : ℂ[X]) :
    AtZero (aeval s q) (fun t => q.eval (F t)) := by
  simp only [aeval_eq_sum_range, eval_eq_sum_range]
  refine partA_atZero_sum _ fun i _ => ?_
  rw [Algebra.smul_def]
  exact (AtZero.C (q.coeff i)).mul (partA_atZero_pow h i)

lemma partA_atZero_biv (σ : ℂ[X] →+* LaurentSeries ℂ) (Z : ℂ → ℂ)
    (hσ : ∀ q, AtZero (σ q) (fun t => q.eval (Z t))) {w : LaurentSeries ℂ} {G : ℂ → ℂ}
    (hw : AtZero w G) (P : ℂ[X][X]) :
    AtZero ((P.map σ).eval w) (fun t => (spec P (Z t)).eval (G t)) := by
  simp only [eval_map, eval₂_eq_sum_range, spec_eval]
  exact partA_atZero_sum _ fun i _ => (hσ _).mul (partA_atZero_pow hw i)

lemma partA_taylorHom_C (c a : ℂ) : taylorHom c (C a) = HahnSeries.C a := by
  simp [taylorHom]

lemma partA_taylorHom_mem (x0 : ℂ) {q : ℂ[X]} (hq : ∀ j, q.coeff j ∈ Qbar) :
    taylorHom x0 q ∈ Qbar⟮taylorHom x0 X⟯ := by
  rw [q.as_sum_support, map_sum]
  refine sum_mem fun i _ => ?_
  rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, partA_taylorHom_C]
  refine mul_mem ?_ (pow_mem (mem_adjoin_simple_self _ _) i)
  exact (Qbar⟮taylorHom x0 X⟯).algebraMap_mem ⟨q.coeff i, hq i⟩

/-- The Laurent series of a holomorphically extendable function algebraic over `ℚ̄(x)`. -/
lemma partA_series {h : ℝ → ℂ} {x0 : ℝ} (a : CxAn h x0) (r : AlgRel h) :
    ∃ (G : ℂ → ℂ) (s : LaurentSeries ℂ), AnalyticAt ℂ G 0 ∧
      (∀ᶠ x : ℝ in 𝓝 x0, G ((x : ℂ) - x0) = h x) ∧ AtZero s G ∧
      IsAlgebraic Qbar⟮taylorHom x0 X⟯ s := by
  obtain ⟨H, hH, hHh⟩ := a
  obtain ⟨P, hP0, hPQ, hP⟩ := r
  set G : ℂ → ℂ := fun t => H (x0 + t) with hG
  have hGan : AnalyticAt ℂ G 0 :=
    hH.comp_of_eq (analyticAt_const.add analyticAt_id) (by simp)
  have hGh : ∀ᶠ x : ℝ in 𝓝 x0, G ((x : ℂ) - x0) = h x := by
    filter_upwards [hHh] with x hx
    simp only [hG, add_sub_cancel]; exact hx
  obtain ⟨s, hs⟩ : ∃ s, AtZero s G := ⟨_, AtZero.taylor hGan⟩
  refine ⟨G, s, hGan, hGh, hs, ?_⟩
  set Q : ℂ → ℂ := fun t => (spec P (x0 + t)).eval (G t) with hQ
  have hE : AtZero ((P.map (taylorHom x0)).eval s) Q :=
    partA_atZero_biv (taylorHom x0) (fun t => x0 + t)
      (fun q => (represents_taylorHom x0 1 q).atZero one_pos) hs P
  have hQan : AnalyticAt ℂ Q 0 :=
    (analyticAt_spec_eval (p := P) ((x0 : ℂ) + 0, G 0)).comp_of_eq
      (AnalyticAt.prod (f := fun t : ℂ => (x0 : ℂ) + t) (analyticAt_const.add analyticAt_id) hGan)
      rfl
  have hQ0 : ∀ᶠ x : ℝ in 𝓝 x0, Q ((x : ℂ) - x0) = 0 := by
    filter_upwards [hGh] with x hx
    simp only [hQ, hx, add_sub_cancel]; exact hP x
  have htend : Tendsto (fun x : ℝ => (x : ℂ) - x0) (𝓝[≠] x0) (𝓝[≠] (0 : ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · exact ((by fun_prop : Continuous fun x : ℝ => (x : ℂ) - x0).tendsto' x0 0
        (by simp)).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with x hx
      simpa [sub_eq_zero] using hx
  have hfreq : ∃ᶠ z in 𝓝[≠] (0 : ℂ), Q z = 0 :=
    htend.frequently (hQ0.filter_mono nhdsWithin_le_nhds).frequently
  have hev : ∀ᶠ z in 𝓝 (0 : ℂ), Q z = 0 := hQan.frequently_zero_iff_eventually_zero.mp hfreq
  have hzero : (P.map (taylorHom x0)).eval s = 0 :=
    (hE.congr (hev.filter_mono nhdsWithin_le_nhds)).unique AtZero.zero
  refine partA_isAlgebraic_of_poly _ (P.map (taylorHom x0))
    ((Polynomial.map_ne_zero_iff (taylorHom_injective x0)).mpr hP0) (fun n => ?_) hzero
  rw [coeff_map]
  exact partA_taylorHom_mem x0 (hPQ n)

lemma partA_real_of_punctured {Q : ℂ → ℂ} {c : ℂ} {x0 : ℝ} (hQ : ContinuousAt Q 0)
    (h : ∀ᶠ z in 𝓝[≠] (0 : ℂ), Q z = c) : ∀ᶠ x : ℝ in 𝓝 x0, Q ((x : ℂ) - x0) = c := by
  have h1 : ∀ᶠ z in 𝓝 (0 : ℂ), Q z = c :=
    (hQ.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE continuousAt_const).mp h
  exact ((by fun_prop : Continuous fun x : ℝ => (x : ℂ) - x0).tendsto' x0 0 (by simp)).eventually h1

/-- If `f = f1 + i f2` and `w = w1 + i w2` near `x0`, where the four real functions have
holomorphic extensions near `x0` and satisfy polynomial relations over `ℚ̄` in `x`, and `f` is not
locally constant at `x0`, then `w` is algebraic over `ℚ̄(f)`: there is a `p(s, w)` with `ℚ̄`
coefficients, separable over `ℂ(s)`, with `p(f x, w x) = 0` near `x0`. -/
theorem exists_curve {f1 f2 w1 w2 : ℝ → ℝ} {x0 : ℝ}
    (a1 : CxAn (fun x => (f1 x : ℂ)) x0) (a2 : CxAn (fun x => (f2 x : ℂ)) x0)
    (a3 : CxAn (fun x => (w1 x : ℂ)) x0) (a4 : CxAn (fun x => (w2 x : ℂ)) x0)
    (r1 : AlgRel (fun x => (f1 x : ℂ))) (r2 : AlgRel (fun x => (f2 x : ℂ)))
    (r3 : AlgRel (fun x => (w1 x : ℂ))) (r4 : AlgRel (fun x => (w2 x : ℂ)))
    (hnc : ¬ ∀ᶠ x in 𝓝 x0, (f1 x : ℂ) + f2 x * Complex.I = f1 x0 + f2 x0 * Complex.I) :
    ∃ p : ℂ[X][X], QPoly2 p ∧ (p.map (algebraMap ℂ[X] (RatFunc ℂ))).Separable ∧
      ∀ᶠ x : ℝ in 𝓝 x0,
        (spec p ((f1 x : ℂ) + f2 x * Complex.I)).eval ((w1 x : ℂ) + w2 x * Complex.I) = 0 := by
  obtain ⟨G1, s1, an1, e1, z1, alg1⟩ := partA_series a1 r1
  obtain ⟨G2, s2, an2, e2, z2, alg2⟩ := partA_series a2 r2
  obtain ⟨G3, s3, an3, e3, z3, alg3⟩ := partA_series a3 r3
  obtain ⟨G4, s4, an4, e4, z4, alg4⟩ := partA_series a4 r4
  have hI : Complex.I ∈ Qbar := by
    rw [mem_algebraicClosure_iff]
    exact (Complex.isIntegral_I ℚ).isAlgebraic
  set ξ : LaurentSeries ℂ := taylorHom x0 X with hξ
  have hIalg : IsAlgebraic Qbar⟮ξ⟯ (HahnSeries.C Complex.I : LaurentSeries ℂ) :=
    isAlgebraic_algebraMap (⟨_, (Qbar⟮ξ⟯).algebraMap_mem ⟨Complex.I, hI⟩⟩ : Qbar⟮ξ⟯)
  set S : LaurentSeries ℂ := s1 + s2 * HahnSeries.C Complex.I with hS
  set W : LaurentSeries ℂ := s3 + s4 * HahnSeries.C Complex.I with hW
  set Ff : ℂ → ℂ := fun t => G1 t + G2 t * Complex.I with hFf
  set Wf : ℂ → ℂ := fun t => G3 t + G4 t * Complex.I with hWf
  have zS : AtZero S Ff := z1.add (z2.mul (AtZero.C _))
  have zW : AtZero W Wf := z3.add (z4.mul (AtZero.C _))
  have cF : ContinuousAt Ff 0 :=
    an1.continuousAt.add (an2.continuousAt.mul continuousAt_const)
  have cW : ContinuousAt Wf 0 :=
    an3.continuousAt.add (an4.continuousAt.mul continuousAt_const)
  have algS : IsAlgebraic Qbar⟮ξ⟯ S := alg1.add (alg2.mul hIalg)
  have algW : IsAlgebraic Qbar⟮ξ⟯ W := alg3.add (alg4.mul hIalg)
  have hT : Transcendental Qbar S := by
    intro halg
    have halg' : IsAlgebraic ℂ S := halg.tower_top ℂ
    have hdeg : (minpoly ℂ S).degree = 1 :=
      IsAlgClosed.degree_eq_one_of_irreducible ℂ (minpoly.irreducible halg'.isIntegral)
    obtain ⟨c, hc⟩ := minpoly.mem_range_of_degree_eq_one ℂ S hdeg
    have hc' : S = HahnSeries.C c := by rw [← hc]; rfl
    have h1 : ∀ᶠ z in 𝓝[≠] (0 : ℂ), Ff z = c := zS.eventuallyEq (hc' ▸ AtZero.C c)
    have h2 : ∀ᶠ x : ℝ in 𝓝 x0, Ff ((x : ℂ) - x0) = c := partA_real_of_punctured cF h1
    apply hnc
    have h3 : ∀ᶠ x : ℝ in 𝓝 x0, (f1 x : ℂ) + f2 x * Complex.I = c := by
      filter_upwards [h2, e1, e2] with x hx h1 h2
      rw [← hx, hFf]; simp only [h1, h2]
    filter_upwards [h3] with x hx
    rw [hx, h3.self_of_nhds]
  have algW' : IsAlgebraic Qbar⟮S⟯ W := partA_alg_trans algS algW hT
  obtain ⟨p0, hsep, hp0⟩ := partA_exists_sep hT algW'
  refine ⟨p0.map (mapRingHom (algebraMap Qbar ℂ)), ?_, ?_, ?_⟩
  · intro i j
    rw [coeff_map, coe_mapRingHom, coeff_map]
    exact ((p0.coeff i).coeff j).2
  · have hy : nonZeroDivisors Qbar[X] ≤
        (nonZeroDivisors ℂ[X]).comap (mapRingHom (algebraMap Qbar ℂ)) :=
      nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _
        (Polynomial.map_injective _ (algebraMap Qbar ℂ).injective)
    have hcomp := IsLocalization.map_comp (S := RatFunc Qbar) (Q := RatFunc ℂ) hy
    rw [Polynomial.map_map, ← hcomp, ← Polynomial.map_map]
    exact hsep.map
  · have hcomp : (aeval S : Qbar[X] →ₐ[Qbar] LaurentSeries ℂ).toRingHom =
        ((aeval S : ℂ[X] →ₐ[ℂ] LaurentSeries ℂ).toRingHom).comp
          (mapRingHom (algebraMap Qbar ℂ)) := by
      refine Polynomial.ringHom_ext (fun a => ?_) ?_
      · simp [IsScalarTower.algebraMap_apply Qbar ℂ (LaurentSeries ℂ)]
      · simp
    rw [hcomp, ← Polynomial.map_map] at hp0
    have hE := partA_atZero_biv (aeval S : ℂ[X] →ₐ[ℂ] LaurentSeries ℂ).toRingHom Ff
      (fun q => partA_atZero_aeval zS q) zW (p0.map (mapRingHom (algebraMap Qbar ℂ)))
    rw [hp0] at hE
    set p := p0.map (mapRingHom (algebraMap Qbar ℂ))
    have h1 : ∀ᶠ z in 𝓝[≠] (0 : ℂ), (spec p (Ff z)).eval (Wf z) = 0 :=
      hE.eventuallyEq AtZero.zero
    have hc : ContinuousAt (fun z => (spec p (Ff z)).eval (Wf z)) 0 :=
      (analyticAt_spec_eval (p := p) (Ff 0, Wf 0)).continuousAt.comp_of_eq
        (cF.prodMk cW) rfl
    filter_upwards [partA_real_of_punctured (x0 := x0) hc h1, e1, e2, e3, e4]
      with x hx h1 h2 h3 h4
    simpa only [hFf, hWf, h1, h2, h3, h4] using hx

end Analytic

end SemialgMoments.OneVar
