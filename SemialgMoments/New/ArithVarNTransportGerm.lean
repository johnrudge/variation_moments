module

public import SemialgMoments.New.ArithVarNTransportJac
public import SemialgMoments.New.OneVarAlgGerm

/-!
# Holomorphic solutions of non-degenerate polynomial systems are algebraic

`algAt_of_jacobian`: let `y = (y_1, …, y_N)` be holomorphic at `s₀` and let
`P_1, …, P_N ∈ ℚ̄[s][Y_1, …, Y_N]` with `P_i(s, y(s)) = 0` near `s₀` and
`det (∂P_i/∂Y_l)(s₀, y(s₀)) ≠ 0`.  Then every `y_l` is algebraic over `ℚ̄[s]` at `s₀` (`AlgAt`).

The germs at `s₀` of functions holomorphic at `s₀` form an integral domain `AG s₀` (isolated
zeros); the Jacobian criterion (`isAlgebraic_of_jacobian`) is applied in its fraction field,
over the fraction field of `ℚ̄[s]`.
-/

@[expose] public section
noncomputable section

open Filter Topology Polynomial Problem26

namespace SemialgMoments.ArithVar.VarN

open SemialgMoments.OneVar

/-- The germs at `s₀` of functions holomorphic at `s₀`. -/
def AG (s₀ : ℂ) : Subring (Germ (𝓝 s₀) ℂ) where
  carrier := {g | ∃ f : ℂ → ℂ, AnalyticAt ℂ f s₀ ∧ (f : Germ (𝓝 s₀) ℂ) = g}
  mul_mem' := by
    rintro _ _ ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩
    exact ⟨f * g, hf.mul hg, rfl⟩
  one_mem' := ⟨1, analyticAt_const, rfl⟩
  add_mem' := by
    rintro _ _ ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩
    exact ⟨f + g, hf.add hg, rfl⟩
  zero_mem' := ⟨0, analyticAt_const, rfl⟩
  neg_mem' := by
    rintro _ ⟨f, hf, rfl⟩
    exact ⟨-f, hf.neg, rfl⟩

/-- The element of `AG s₀` given by a function holomorphic at `s₀`. -/
def AG.mk {s₀ : ℂ} (f : ℂ → ℂ) (hf : AnalyticAt ℂ f s₀) : AG s₀ := ⟨f, f, hf, rfl⟩

theorem AG.coe_mk {s₀ : ℂ} (f : ℂ → ℂ) (hf : AnalyticAt ℂ f s₀) :
    ((AG.mk f hf : AG s₀) : Germ (𝓝 s₀) ℂ) = f := rfl

theorem AG.mk_eq_zero {s₀ : ℂ} {f : ℂ → ℂ} {hf : AnalyticAt ℂ f s₀} :
    AG.mk f hf = 0 ↔ ∀ᶠ s in 𝓝 s₀, f s = 0 := by
  rw [← Subtype.val_inj]
  change (f : Germ (𝓝 s₀) ℂ) = ((0 : ℂ → ℂ) : Germ (𝓝 s₀) ℂ) ↔ _
  rw [Germ.coe_eq]
  rfl

instance (s₀ : ℂ) : NoZeroDivisors (AG s₀) where
  eq_zero_or_eq_zero_of_mul_eq_zero := by
    rintro ⟨_, f, hf, rfl⟩ ⟨_, g, hg, rfl⟩ h
    have h' : ∀ᶠ s in 𝓝 s₀, f s * g s = 0 := by
      have := congrArg Subtype.val h
      change ((f * g : ℂ → ℂ) : Germ (𝓝 s₀) ℂ) = ((0 : ℂ → ℂ) : Germ (𝓝 s₀) ℂ) at this
      exact Germ.coe_eq.1 this
    rcases hf.eventually_eq_zero_or_eventually_ne_zero with h1 | h1
    · left
      exact Subtype.ext (Germ.coe_eq.2 h1)
    · right
      rcases hg.eventually_eq_zero_or_eventually_ne_zero with h2 | h2
      · exact Subtype.ext (Germ.coe_eq.2 h2)
      · exfalso
        have : ∀ᶠ s in 𝓝[≠] s₀, False := by
          filter_upwards [h1, h2, nhdsWithin_le_nhds h'] with s a b c
          exact mul_ne_zero a b c
        exact (this.exists).elim fun _ h => h

instance (s₀ : ℂ) : IsDomain (AG s₀) := NoZeroDivisors.to_isDomain _

theorem analyticAt_polyFun (c : KZ.Qbar[X]) (s₀ : ℂ) : AnalyticAt ℂ (polyFun c) s₀ := by
  have e : polyFun c = fun z => (c.map (algebraMap KZ.Qbar ℂ)).eval z := by
    funext z; rw [eval_map]; rfl
  rw [e]
  exact (c.map _).differentiable.analyticAt s₀

/-- `ℚ̄[s] → AG s₀`. -/
def agPoly (s₀ : ℂ) : KZ.Qbar[X] →+* AG s₀ :=
  ((Germ.coeRingHom (𝓝 s₀)).comp polyFun).codRestrict (AG s₀)
    fun c => ⟨polyFun c, analyticAt_polyFun c s₀, rfl⟩

instance (s₀ : ℂ) : Algebra KZ.Qbar[X] (AG s₀) := (agPoly s₀).toAlgebra

theorem algebraMap_AG (s₀ : ℂ) (c : KZ.Qbar[X]) :
    ((algebraMap KZ.Qbar[X] (AG s₀) c : AG s₀) : Germ (𝓝 s₀) ℂ) = (polyFun c : ℂ → ℂ) := rfl

theorem agPoly_injective (s₀ : ℂ) : Function.Injective (algebraMap KZ.Qbar[X] (AG s₀)) := by
  refine (injective_iff_map_eq_zero _).2 fun c hc => ?_
  by_contra hc0
  apply polyFun_germ_ne_zero s₀ hc0
  rw [pg_eq_zero_iff]
  have : ∀ᶠ s in 𝓝 s₀, polyFun c s = 0 := by
    have := congrArg Subtype.val hc
    rw [algebraMap_AG] at this
    exact Germ.coe_eq.1 this
  exact nhdsWithin_le_nhds this

/-- The field of germs of meromorphic functions at `s₀`. -/
abbrev MG (s₀ : ℂ) : Type := FractionRing (AG s₀)

instance (s₀ : ℂ) : FaithfulSMul KZ.Qbar[X] (MG s₀) := by
  rw [faithfulSMul_iff_algebraMap_injective, IsScalarTower.algebraMap_eq KZ.Qbar[X] (AG s₀)]
  exact (IsFractionRing.injective (AG s₀) (MG s₀)).comp (agPoly_injective s₀)

/-- Evaluation of `Q ∈ ℚ̄[s][Y_1, …, Y_N]` at `(s, v)`. -/
def mev {N : ℕ} (s : ℂ) (v : Fin N → ℂ) (Q : MvPolynomial (Fin N) KZ.Qbar[X]) : ℂ :=
  Q.eval₂ (eval₂RingHom (algebraMap KZ.Qbar ℂ) s) v

theorem coe_aeval_AG {N : ℕ} {s₀ : ℂ} (y : Fin N → ℂ → ℂ) (hy : ∀ l, AnalyticAt ℂ (y l) s₀)
    (Q : MvPolynomial (Fin N) KZ.Qbar[X]) :
    ((MvPolynomial.aeval (fun l => AG.mk (y l) (hy l)) Q : AG s₀) : Germ (𝓝 s₀) ℂ) =
      ((fun s => mev s (fun l => y l s) Q : ℂ → ℂ) : Germ (𝓝 s₀) ℂ) := by
  induction Q using MvPolynomial.induction_on with
  | C a =>
    rw [MvPolynomial.aeval_C, algebraMap_AG]
    congr 1
    funext s
    simp [mev]
  | add p q hp hq =>
    rw [map_add, Subring.coe_add, hp, hq]
    simp only [mev, MvPolynomial.eval₂_add]
    rfl
  | mul_X p i hp =>
    rw [map_mul, Subring.coe_mul, hp, MvPolynomial.aeval_X, AG.coe_mk]
    simp only [mev, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X]
    rfl

theorem coe_aeval_AG_one {s₀ : ℂ} (f : ℂ → ℂ) (hf : AnalyticAt ℂ f s₀) (p : KZ.Qbar[X][X]) :
    ((Polynomial.aeval (AG.mk f hf) p : AG s₀) : Germ (𝓝 s₀) ℂ) =
      ((fun s => bev p s (f s) : ℂ → ℂ) : Germ (𝓝 s₀) ℂ) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, Subring.coe_add, hp, hq]
    simp only [bev, Polynomial.eval₂_add]
    rfl
  | monomial n a =>
    rw [Polynomial.aeval_monomial, Subring.coe_mul, SubmonoidClass.coe_pow, AG.coe_mk,
      algebraMap_AG]
    simp only [bev, Polynomial.eval₂_monomial]
    rfl

/-- **Holomorphic solutions of non-degenerate polynomial systems are algebraic.** -/
theorem algAt_of_jacobian {N : ℕ} {s₀ : ℂ} (y : Fin N → ℂ → ℂ) (hy : ∀ l, AnalyticAt ℂ (y l) s₀)
    (P : Fin N → MvPolynomial (Fin N) KZ.Qbar[X])
    (hP : ∀ i, ∀ᶠ s in 𝓝 s₀, mev s (fun l => y l s) (P i) = 0)
    (hJ : (Matrix.of fun i l => mev s₀ (fun l => y l s₀) (MvPolynomial.pderiv l (P i))).det ≠ 0)
    (l : Fin N) : AlgAt s₀ (y l) := by
  classical
  let _ : Algebra (FractionRing KZ.Qbar[X]) (MG s₀) := FractionRing.liftAlgebra _ _
  set x₀ : Fin N → AG s₀ := fun l => AG.mk (y l) (hy l) with hx₀
  set x : Fin N → MG s₀ := fun l => algebraMap (AG s₀) (MG s₀) (x₀ l) with hx
  set PK : Fin N → MvPolynomial (Fin N) (FractionRing KZ.Qbar[X]) :=
    fun i => MvPolynomial.map (algebraMap KZ.Qbar[X] (FractionRing KZ.Qbar[X])) (P i) with hPK
  have hev : ∀ Q : MvPolynomial (Fin N) KZ.Qbar[X],
      MvPolynomial.aeval x (MvPolynomial.map (algebraMap KZ.Qbar[X] (FractionRing KZ.Qbar[X])) Q)
        = algebraMap (AG s₀) (MG s₀) (MvPolynomial.aeval x₀ Q) := fun Q => by
    rw [MvPolynomial.aeval_map_algebraMap]
    rw [← IsScalarTower.coe_toAlgHom' KZ.Qbar[X] (AG s₀) (MG s₀), MvPolynomial.comp_aeval_apply]
    rfl
  have hrel : ∀ i, MvPolynomial.aeval x (PK i) = 0 := fun i => by
    rw [hPK, hev]
    convert map_zero (algebraMap (AG s₀) (MG s₀))
    apply Subtype.ext
    rw [coe_aeval_AG y hy]
    exact Germ.coe_eq.2 (hP i)
  have hdet : (Matrix.of fun i l => MvPolynomial.aeval x (MvPolynomial.pderiv l (PK i))).det ≠ 0 := by
    have hm : (Matrix.of fun i l => MvPolynomial.aeval x (MvPolynomial.pderiv l (PK i))) =
        (algebraMap (AG s₀) (MG s₀)).mapMatrix
          (Matrix.of fun i l => MvPolynomial.aeval x₀ (MvPolynomial.pderiv l (P i))) := by
      ext i l
      simp only [Matrix.of_apply, RingHom.mapMatrix_apply, Matrix.map_apply, hPK,
        MvPolynomial.pderiv_map]
      exact hev _
    rw [hm, ← RingHom.map_det]
    intro h0
    rw [IsFractionRing.to_map_eq_zero_iff] at h0
    apply hJ
    set Mf : Matrix (Fin N) (Fin N) (ℂ → ℂ) := Matrix.of fun i l =>
      fun s => mev s (fun l => y l s) (MvPolynomial.pderiv l (P i)) with hMf
    have h1 : ((AG s₀).subtype (Matrix.of fun i l =>
        MvPolynomial.aeval x₀ (MvPolynomial.pderiv l (P i))).det) =
        Germ.coeRingHom (𝓝 s₀) Mf.det := by
      rw [RingHom.map_det, RingHom.map_det]
      congr 1
      ext i l
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, hMf]
      exact coe_aeval_AG y hy _
    rw [h0, map_zero] at h1
    have h2 : ∀ᶠ s in 𝓝 s₀, Mf.det s = 0 := Germ.coe_eq.1 h1.symm
    have h3 := h2.self_of_nhds
    have h4 : Mf.det s₀ = (Matrix.of fun i l =>
        mev s₀ (fun l => y l s₀) (MvPolynomial.pderiv l (P i))).det := by
      rw [show Mf.det s₀ = Pi.evalRingHom (fun _ : ℂ => ℂ) s₀ Mf.det from rfl, RingHom.map_det]
      rfl
    rw [← h4]
    exact h3
  have halg := isAlgebraic_of_jacobian x PK hrel hdet l
  rw [← IsFractionRing.isAlgebraic_iff KZ.Qbar[X] (FractionRing KZ.Qbar[X]) (MG s₀)] at halg
  have halg0 : IsAlgebraic KZ.Qbar[X] (x₀ l) :=
    (isAlgebraic_algHom_iff (IsScalarTower.toAlgHom KZ.Qbar[X] (AG s₀) (MG s₀))
      (IsFractionRing.injective (AG s₀) (MG s₀))).1 halg
  obtain ⟨p, hp0, hp⟩ := halg0
  rw [algAt_iff]
  refine ⟨p, hp0, nhdsWithin_le_nhds ?_⟩
  have h1 := congrArg Subtype.val hp
  rw [coe_aeval_AG_one] at h1
  exact Germ.coe_eq.1 h1

end SemialgMoments.ArithVar.VarN
