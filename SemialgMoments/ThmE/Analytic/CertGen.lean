module

public import SemialgMoments.ThmE.Analytic.Series
public import SemialgMoments.ThmE.Certificate

/-!
# Certificates from continuable convergent series

`CO hρ` is the ring of power series converging absolutely on the closed disc of radius `ρ > ‖t₀‖`
whose sums continue along all paths off `S` (no growth condition). `sumO` sends such a series to
its germ at `t₀`; it is an injective ring homomorphism.

`cert_of_det`: if `emb` is injective and `f_i ∈ CO hρ` with `det (g_j • f_i) ≠ 0` in `FS S t₀` for
some `g_j ∈ Γ S t₀`, then the `emb f_i` have a certificate of independence. This is the last step
of Lemma special, which applies to any germs which continue along the loops.
-/

@[expose] public section
noncomputable section

open Filter Topology Set Metric Complex
open scoped Classical PowerSeries

namespace SemialgMoments.ThmE.Analytic

open SemialgMoments.Monodromy SemialgMoments.PSEval

variable {S : Set ℂ} {t₀ : ℂ} {ρ : ℝ}

variable (S) in
/-- Convergent power series whose sums near `t₀` are continuable off `S`. -/
def CO (hρ : ‖t₀‖ < ρ) : Subring ℂ⟦X⟧ where
  carrier := {f | AbsConv f ρ ∧ ∃ φ : O S t₀, rep φ =ᶠ[𝓝 t₀] eval f}
  zero_mem' := ⟨AbsConv.zero ρ, 0, by
    have : rep (0 : O S t₀) =ᶠ[𝓝 t₀] 0 := Germ.coe_eq.1 (rep_coe 0)
    filter_upwards [this] with t ht
    rw [ht, eval_zero]; rfl⟩
  one_mem' := ⟨AbsConv.one (le_trans (norm_nonneg _) hρ.le), 1, by
    have : rep (1 : O S t₀) =ᶠ[𝓝 t₀] 1 := Germ.coe_eq.1 (rep_coe 1)
    filter_upwards [this, eventually_le_rho hρ] with t ht ht'
    rw [ht, eval_one ht']; rfl⟩
  add_mem' := by
    rintro f g ⟨hf, φ, hφ⟩ ⟨hg, ψ, hψ⟩
    have hρ0 : 0 ≤ ρ := le_trans (norm_nonneg _) hρ.le
    refine ⟨hf.add hρ0 hg, φ + ψ, ?_⟩
    filter_upwards [rep_add φ ψ, hφ, hψ, eventually_le_rho hρ] with t h1 h2 h3 h4
    rw [h1, Pi.add_apply, h2, h3, eval_add hρ0 hf hg h4]
  mul_mem' := by
    rintro f g ⟨hf, φ, hφ⟩ ⟨hg, ψ, hψ⟩
    have hρ0 : 0 ≤ ρ := le_trans (norm_nonneg _) hρ.le
    refine ⟨hf.mul hρ0 hg, φ * ψ, ?_⟩
    filter_upwards [rep_mul φ ψ, hφ, hψ, eventually_le_rho hρ] with t h1 h2 h3 h4
    rw [h1, Pi.mul_apply, h2, h3, eval_mul hρ0 hf hg h4]
  neg_mem' := by
    rintro f ⟨hf, φ, hφ⟩
    refine ⟨?_, -φ, ?_⟩
    · have := hf.mul (le_trans (norm_nonneg _) hρ.le)
        (AbsConv.polynomial (le_trans (norm_nonneg _) hρ.le) (Polynomial.C (-1)))
      simpa using this
    · filter_upwards [rep_neg φ, hφ] with t h1 h2
      rw [h1, Pi.neg_apply, h2, eval_neg]

variable (hρ : ‖t₀‖ < ρ)

theorem O_ext' {φ ψ : O S t₀} (h : rep φ =ᶠ[𝓝 t₀] rep ψ) : φ = ψ := by
  rw [eq_mk φ, eq_mk ψ]; exact mk_eq_mk _ _ h

/-- The germ of the sum. -/
def sumOFun (f : CO S hρ) : O S t₀ := Classical.choose f.2.2

theorem sumOFun_spec (f : CO S hρ) : rep (sumOFun hρ f) =ᶠ[𝓝 t₀] eval f :=
  Classical.choose_spec f.2.2

theorem sumOFun_eq (f : CO S hρ) {φ : O S t₀} (h : rep φ =ᶠ[𝓝 t₀] eval f) : sumOFun hρ f = φ :=
  O_ext' ((sumOFun_spec hρ f).trans h.symm)

/-- The germ of the sum, as a ring homomorphism. -/
def sumO : CO S hρ →+* O S t₀ where
  toFun := sumOFun hρ
  map_one' := by
    apply sumOFun_eq
    have : rep (1 : O S t₀) =ᶠ[𝓝 t₀] 1 := Germ.coe_eq.1 (rep_coe 1)
    filter_upwards [this, eventually_le_rho hρ] with t ht ht'
    rw [ht, OneMemClass.coe_one, eval_one ht']; rfl
  map_mul' f g := by
    apply sumOFun_eq
    have hρ0 : 0 ≤ ρ := le_trans (norm_nonneg _) hρ.le
    filter_upwards [rep_mul (sumOFun hρ f) (sumOFun hρ g), sumOFun_spec hρ f, sumOFun_spec hρ g,
      eventually_le_rho hρ] with t h1 h2 h3 h4
    rw [h1, Pi.mul_apply, h2, h3, MulMemClass.coe_mul, eval_mul hρ0 f.2.1 g.2.1 h4]
  map_zero' := by
    apply sumOFun_eq
    have : rep (0 : O S t₀) =ᶠ[𝓝 t₀] 0 := Germ.coe_eq.1 (rep_coe 0)
    filter_upwards [this] with t ht
    rw [ht, ZeroMemClass.coe_zero, eval_zero]; rfl
  map_add' f g := by
    apply sumOFun_eq
    have hρ0 : 0 ≤ ρ := le_trans (norm_nonneg _) hρ.le
    filter_upwards [rep_add (sumOFun hρ f) (sumOFun hρ g), sumOFun_spec hρ f, sumOFun_spec hρ g,
      eventually_le_rho hρ] with t h1 h2 h3 h4
    rw [h1, Pi.add_apply, h2, h3, AddMemClass.coe_add, eval_add hρ0 f.2.1 g.2.1 h4]

theorem sumO_spec (f : CO S hρ) : rep (sumO hρ f) =ᶠ[𝓝 t₀] eval f := sumOFun_spec hρ f

theorem sumO_injective : Function.Injective (sumO (S := S) hρ) := by
  rw [injective_iff_map_eq_zero]
  intro f hf
  have hρ0 : 0 < ρ := lt_of_le_of_lt (norm_nonneg _) hρ
  have h0 : eval (f : ℂ⟦X⟧) =ᶠ[𝓝 t₀] 0 := by
    have := sumO_spec hρ f
    rw [hf] at this
    exact this.symm.trans (Germ.coe_eq.1 (rep_coe 0))
  have han : AnalyticOnNhd ℂ (eval (f : ℂ⟦X⟧)) (ball 0 ρ) := analyticOnNhd_eval f.2.1
  have hz := han.eqOn_zero_of_preconnected_of_eventuallyEq_zero (convex_ball 0 ρ).isPreconnected
    (mem_ball_zero_iff.2 hρ) h0
  apply Subtype.ext
  exact eq_zero_of_eval_eq_zero hρ0 f.2.1 fun t ht => hz (mem_ball_zero_iff.2 ht)

theorem poly_mem_CO (P : Polynomial ℂ) : (P : ℂ⟦X⟧) ∈ CO S hρ := by
  have hρ0 : 0 ≤ ρ := le_trans (norm_nonneg _) hρ.le
  refine ⟨AbsConv.polynomial hρ0 P, polyO P, ?_⟩
  filter_upwards [rep_mk (Cont.entire (S := S) (t₀ := t₀) P.differentiable),
    eventually_le_rho hρ] with t h1 h2
  rw [show polyO (S := S) (t₀ := t₀) P = mk _ from rfl, h1, eval_polynomial hρ0 P h2]

theorem sumO_poly (P : Polynomial ℂ) :
    sumO (S := S) hρ ⟨(P : ℂ⟦X⟧), poly_mem_CO hρ P⟩ = polyO P :=
  sumOFun_eq hρ _ (by
    have hρ0 : 0 ≤ ρ := le_trans (norm_nonneg _) hρ.le
    filter_upwards [rep_mk (Cont.entire (S := S) (t₀ := t₀) P.differentiable),
      eventually_le_rho hρ] with t h1 h2
    rw [show polyO (S := S) (t₀ := t₀) P = mk _ from rfl, h1, eval_polynomial hρ0 P h2])

/-! ### The certificate -/

section Cert

open SemialgMoments.ThmE.Concrete

variable {Ω : Type} [Field Ω] [CharZero Ω] [Algebra ℂ Ω] (emb : ℂ⟦X⟧ →ₐ[ℂ] Ω)

/-- `emb` on `CO`. -/
def embCO : CO S hρ →+* Ω := emb.toRingHom.comp (CO S hρ).subtype

theorem embCO_injective (hemb : Function.Injective emb) : Function.Injective (embCO (S := S) hρ emb) :=
  hemb.comp Subtype.val_injective

/-- The field generated by `emb (CO)`. -/
def liftCO (hemb : Function.Injective emb) : FractionRing (CO S hρ) →+* Ω :=
  IsFractionRing.lift (embCO_injective (S := S) hρ emb hemb)

/-- **Certificates of independence from a nonzero monodromy determinant.** -/
theorem cert_of_det (hemb : Function.Injective emb) {ι : Type} [Fintype ι] (f : ι → CO S hρ) (g : ι → Γ S t₀)
    (hdet : (Matrix.of fun j i => g j • algebraMap (O S t₀) (FS S t₀) (sumO hρ (f i))).det ≠ 0) :
    Cert emb (fun i => emb (f i : ℂ⟦X⟧)) := by
  set L := liftCO hρ emb hemb
  set E : Subfield Ω := L.fieldRange
  set e : FractionRing (CO S hρ) ≃+* E := L.rangeRestrictFieldEquiv
  set ψ : FractionRing (CO S hρ) →+* FS S t₀ :=
    IsFractionRing.lift (g := (algebraMap (O S t₀) (FS S t₀)).comp (sumO hρ))
      ((IsFractionRing.injective (O S t₀) (FS S t₀)).comp (sumO_injective hρ))
  set φ : E →+* FS S t₀ := ψ.comp e.symm.toRingHom
  -- elements of `CO` in `E`
  have hL : ∀ x : CO S hρ, L (algebraMap _ _ x) = emb x := fun x =>
    IsFractionRing.lift_algebraMap (embCO_injective (S := S) hρ emb hemb) x
  have memE : ∀ x : CO S hρ, emb (x : ℂ⟦X⟧) ∈ E := fun x => ⟨_, hL x⟩
  have hφ : ∀ x : CO S hρ, φ ⟨emb x, memE x⟩ = algebraMap (O S t₀) (FS S t₀) (sumO hρ x) := by
    intro x
    have : e.symm ⟨emb x, memE x⟩ = algebraMap _ _ x := by
      apply e.injective
      rw [RingEquiv.apply_symm_apply]
      exact Subtype.ext (hL x).symm
    simp only [φ, RingHom.coe_comp, Function.comp_apply, RingEquiv.toRingHom_eq_coe,
      RingEquiv.coe_toRingHom, this, ψ, IsFractionRing.lift_algebraMap]
  -- polynomials
  have hpoly : ∀ P : Polynomial ℂ, emb (P : ℂ⟦X⟧) ∈ E := fun P => memE ⟨_, poly_mem_CO hρ P⟩
  have hfixP : ∀ (P : Polynomial ℂ) (γ : Γ S t₀),
      γ • φ ⟨emb (P : ℂ⟦X⟧), hpoly P⟩ = φ ⟨emb (P : ℂ⟦X⟧), hpoly P⟩ := by
    intro P γ
    rw [hφ ⟨_, poly_mem_CO hρ P⟩, sumO_poly]
    exact smul_algebraMap_of_fixed (fun δ => contMap_polyO δ P) γ
  have haeval : ∀ P : Polynomial ℂ, Polynomial.aeval (emb PowerSeries.X) P = emb (P : ℂ⟦X⟧) := by
    intro P
    rw [Polynomial.aeval_algHom_apply, Polynomial.aeval_def]
    exact congrArg emb (Polynomial.eval₂_C_X_eq_coe (φ := P))
  have halg : ∀ c : ℂ, algebraMap ℂ Ω c ∈ E := fun c => by
    have : algebraMap ℂ Ω c = emb ((Polynomial.C c : Polynomial ℂ) : ℂ⟦X⟧) := by
      rw [Polynomial.coe_C, ← emb.commutes c]; rfl
    rw [this]; exact hpoly _
  have hX : emb PowerSeries.X ∈ E := by
    have := hpoly Polynomial.X
    rwa [Polynomial.coe_X] at this
  have hKE : ∀ x ∈ Kt emb, x ∈ E := by
    intro x hx
    have hle : Kt emb ≤ E.toIntermediateField halg :=
      IntermediateField.adjoin_le_iff.2 (Set.singleton_subset_iff.2 hX)
    exact hle hx
  refine ⟨FS S t₀, inferInstance, Γ S t₀, inferInstance, inferInstance, E, φ, hKE,
    fun i => memE (f i), ?_, fun i => ⟨emb (f i : ℂ⟦X⟧), memE (f i)⟩, g, fun i => rfl, ?_⟩
  · intro γ x hx
    obtain ⟨r, s, hrs⟩ := (IntermediateField.mem_adjoin_simple_iff _ _).1 hx
    have hx' : x = ⟨emb (r : ℂ⟦X⟧), hpoly r⟩ / ⟨emb (s : ℂ⟦X⟧), hpoly s⟩ := by
      apply Subtype.ext
      rw [Subfield.coe_div, hrs, haeval, haeval]
    rw [hx', map_div₀, smul_div₀', hfixP, hfixP]
  · have e2 : (fun j i => g j • φ ⟨emb (f i : ℂ⟦X⟧), memE (f i)⟩) =
        fun j i => g j • algebraMap (O S t₀) (FS S t₀) (sumO hρ (f i)) := by
      funext j i; rw [hφ]
    simpa only [e2] using hdet

end Cert

end SemialgMoments.ThmE.Analytic
