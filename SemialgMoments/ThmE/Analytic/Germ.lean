module

public import SemialgMoments.Monodromy.General
public import SemialgMoments.Monodromy.ContOps

/-!
# The ring of continuable germs and the monodromy action

For a set `S ⊆ ℂ` and a base point `t₀`, `O S t₀` is the ring of germs at `t₀` of holomorphic
functions which continue analytically along every path in `ℂ ∖ S` starting at `t₀`. Continuation
along a loop at `t₀` avoiding `S` is a ring automorphism of `O S t₀` (`contEquiv`); its inverse is
continuation along the reversed loop. Only reparametrisation and uniqueness of continuation are
used. The free group `Γ S t₀` on these loops acts on the fraction field `FS S t₀` by field
automorphisms. Polynomials lie in `O S t₀` and are fixed, so `ℂ(t)` embeds in `FS S t₀` and is
fixed by `Γ S t₀`.
-/

@[expose] public section
noncomputable section

open Filter Topology Set unitInterval
open scoped Classical

namespace SemialgMoments.ThmE.Analytic

open SemialgMoments.Monodromy

/-! ### Operations on continuations -/

-- `IsContinuation.add` (pointwise sum) is in `Monodromy/ContOps`.

theorem _root_.SemialgMoments.Monodromy.IsContinuation.mul {γ : I → ℂ} {F G : I → ℂ → ℂ} (hF : IsContinuation γ F)
    (hG : IsContinuation γ G) : IsContinuation γ (F * G) :=
  ⟨fun t => (hF.analyticAt t).mul (hG.analyticAt t), fun t => by
    filter_upwards [hF.locally_eq t, hG.locally_eq t] with s h1 h2
    exact h1.mul h2⟩

theorem _root_.SemialgMoments.Monodromy.IsContinuation.neg {γ : I → ℂ} {F : I → ℂ → ℂ} (hF : IsContinuation γ F) :
    IsContinuation γ (-F) :=
  ⟨fun t => (hF.analyticAt t).neg, fun t => by
    filter_upwards [hF.locally_eq t] with s h1
    exact h1.neg⟩

/-- A constant family of entire functions is a continuation along every path. -/
theorem _root_.SemialgMoments.Monodromy.IsContinuation.const {γ : I → ℂ} {f : ℂ → ℂ} (hf : Differentiable ℂ f) :
    IsContinuation γ (fun _ => f) :=
  ⟨fun _ => hf.analyticAt _, fun _ => Eventually.of_forall fun _ => EventuallyEq.rfl⟩

-- Reparametrisation `IsContinuation.comp` is in `Monodromy/ContOps`.

theorem _root_.SemialgMoments.Monodromy.IsContinuation.congr_path {γ γ' : I → ℂ} {F : I → ℂ → ℂ} (hF : IsContinuation γ F)
    (h : γ = γ') : IsContinuation γ' F := h ▸ hF

/-! ### Continuable germs -/

variable (S : Set ℂ) (t₀ : ℂ)

/-- `f` is holomorphic at `t₀` and continues along every path in `ℂ ∖ S` from `t₀`. -/
def Cont (f : ℂ → ℂ) : Prop :=
  AnalyticAt ℂ f t₀ ∧ ∀ (x : ℂ) (γ : Path t₀ x), (∀ t, γ t ∉ S) →
    ∃ F : I → ℂ → ℂ, IsContinuation γ F ∧ F 0 =ᶠ[𝓝 t₀] f

variable {S t₀}

theorem Cont.congr {f g : ℂ → ℂ} (hf : Cont S t₀ f) (h : f =ᶠ[𝓝 t₀] g) : Cont S t₀ g := by
  refine ⟨hf.1.congr h, fun x γ hγ => ?_⟩
  obtain ⟨F, hF, h0⟩ := hf.2 x γ hγ
  exact ⟨F, hF, h0.trans h⟩

theorem Cont.add {f g : ℂ → ℂ} (hf : Cont S t₀ f) (hg : Cont S t₀ g) : Cont S t₀ (f + g) := by
  refine ⟨hf.1.add hg.1, fun x γ hγ => ?_⟩
  obtain ⟨F, hF, h0⟩ := hf.2 x γ hγ
  obtain ⟨G, hG, h0'⟩ := hg.2 x γ hγ
  exact ⟨F + G, hF.add hG, h0.add h0'⟩

theorem Cont.mul {f g : ℂ → ℂ} (hf : Cont S t₀ f) (hg : Cont S t₀ g) : Cont S t₀ (f * g) := by
  refine ⟨hf.1.mul hg.1, fun x γ hγ => ?_⟩
  obtain ⟨F, hF, h0⟩ := hf.2 x γ hγ
  obtain ⟨G, hG, h0'⟩ := hg.2 x γ hγ
  exact ⟨F * G, hF.mul hG, h0.mul h0'⟩

theorem Cont.neg {f : ℂ → ℂ} (hf : Cont S t₀ f) : Cont S t₀ (-f) := by
  refine ⟨hf.1.neg, fun x γ hγ => ?_⟩
  obtain ⟨F, hF, h0⟩ := hf.2 x γ hγ
  exact ⟨-F, hF.neg, h0.neg⟩

theorem Cont.entire {f : ℂ → ℂ} (hf : Differentiable ℂ f) : Cont S t₀ f :=
  ⟨hf.analyticAt _, fun _ _ _ => ⟨fun _ => f, IsContinuation.const hf, EventuallyEq.rfl⟩⟩

variable (S t₀)

/-- The ring of continuable germs at `t₀`. -/
def O : Subring (Germ (𝓝 t₀) ℂ) where
  carrier := {φ | ∃ f, Cont S t₀ f ∧ (f : Germ (𝓝 t₀) ℂ) = φ}
  zero_mem' := ⟨0, Cont.entire (differentiable_const 0), rfl⟩
  one_mem' := ⟨1, Cont.entire (differentiable_const 1), rfl⟩
  add_mem' := by
    rintro _ _ ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩
    exact ⟨f + g, hf.add hg, rfl⟩
  mul_mem' := by
    rintro _ _ ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩
    exact ⟨f * g, hf.mul hg, rfl⟩
  neg_mem' := by
    rintro _ ⟨f, hf, rfl⟩
    exact ⟨-f, hf.neg, rfl⟩

variable {S t₀}

/-- A representative of an element of `O`. -/
def rep (φ : O S t₀) : ℂ → ℂ := Classical.choose φ.2

theorem rep_cont (φ : O S t₀) : Cont S t₀ (rep φ) := (Classical.choose_spec φ.2).1

theorem rep_coe (φ : O S t₀) : (rep φ : Germ (𝓝 t₀) ℂ) = φ := (Classical.choose_spec φ.2).2

/-- A germ in `O` is determined by any representative. -/
def mk {f : ℂ → ℂ} (hf : Cont S t₀ f) : O S t₀ := ⟨f, f, hf, rfl⟩

theorem rep_mk {f : ℂ → ℂ} (hf : Cont S t₀ f) : rep (mk hf) =ᶠ[𝓝 t₀] f :=
  Germ.coe_eq.1 (rep_coe (mk hf))

theorem eq_mk (φ : O S t₀) : φ = mk (rep_cont φ) := Subtype.ext (rep_coe φ).symm

theorem mk_eq_mk {f g : ℂ → ℂ} (hf : Cont S t₀ f) (hg : Cont S t₀ g) (h : f =ᶠ[𝓝 t₀] g) :
    mk hf = mk hg := Subtype.ext (Germ.coe_eq.2 h)

theorem mk_add {f g : ℂ → ℂ} (hf : Cont S t₀ f) (hg : Cont S t₀ g) :
    mk (hf.add hg) = mk hf + mk hg := rfl

theorem mk_mul {f g : ℂ → ℂ} (hf : Cont S t₀ f) (hg : Cont S t₀ g) :
    mk (hf.mul hg) = mk hf * mk hg := rfl

/-! ### Continuation along a loop -/

/-- Loops at `t₀` in `ℂ ∖ S`. -/
def Loop (S : Set ℂ) (t₀ : ℂ) : Type := {γ : Path t₀ t₀ // ∀ t, γ t ∉ S}

def Loop.symm (γ : Loop S t₀) : Loop S t₀ := ⟨γ.1.symm, fun t => γ.2 _⟩

/-- A chosen continuation of `rep φ` along `γ`. -/
def contFam (γ : Loop S t₀) (φ : O S t₀) : I → ℂ → ℂ :=
  Classical.choose ((rep_cont φ).2 t₀ γ.1 γ.2)

theorem contFam_spec (γ : Loop S t₀) (φ : O S t₀) :
    IsContinuation γ.1 (contFam γ φ) ∧ contFam γ φ 0 =ᶠ[𝓝 t₀] rep φ :=
  Classical.choose_spec ((rep_cont φ).2 t₀ γ.1 γ.2)

/-- Uniqueness: the end germ does not depend on the continuation or the representative. -/
theorem end_unique (γ : Loop S t₀) {F G : I → ℂ → ℂ} (hF : IsContinuation γ.1 F)
    (hG : IsContinuation γ.1 G) (h : F 0 =ᶠ[𝓝 t₀] G 0) : F 1 =ᶠ[𝓝 t₀] G 1 := by
  have := hF.eventuallyEq γ.1.continuous hG (t₀ := 0) (by simpa using h) 1
  simpa using this

/-- The end germ of a continuation of a continuable germ along a loop is continuable. -/
theorem cont_end (γ : Loop S t₀) {f : ℂ → ℂ} (hf : Cont S t₀ f) {F : I → ℂ → ℂ}
    (hF : IsContinuation γ.1 F) (h0 : F 0 =ᶠ[𝓝 t₀] f) : Cont S t₀ (F 1) := by
  refine ⟨by simpa using hF.analyticAt 1, fun x δ hδ => ?_⟩
  have hγδ : ∀ t, (γ.1.trans δ) t ∉ S := by
    intro t
    rw [Path.trans_apply]
    split_ifs
    · exact γ.2 _
    · exact hδ _
  obtain ⟨H, hH, hH0⟩ := hf.2 x (γ.1.trans δ) hγδ
  -- the two halves
  let φ₁ : I → I := fun t => ⟨(t : ℝ) / 2, by constructor <;> nlinarith [t.2.1, t.2.2]⟩
  let φ₂ : I → I := fun t => ⟨(1 + (t : ℝ)) / 2, by constructor <;> nlinarith [t.2.1, t.2.2]⟩
  have hφ₁ : Continuous φ₁ := by fun_prop
  have hφ₂ : Continuous φ₂ := by fun_prop
  have e₁ : (γ.1.trans δ) ∘ φ₁ = γ.1 := by
    funext t
    simp only [Function.comp_apply, Path.trans_apply, φ₁]
    rw [dite_eq_left (by linarith [t.2.2])]
    congr 1
    ext; simp only; ring
  have e₂ : (γ.1.trans δ) ∘ φ₂ = δ := by
    funext t
    simp only [Function.comp_apply, Path.trans_apply, φ₂]
    split_ifs with ht
    · have h0 : (t : ℝ) = 0 := by linarith [t.2.1]
      have : t = 0 := Subtype.ext h0
      subst this
      have : (⟨2 * ((1 + ((0 : I) : ℝ)) / 2), by simp⟩ : I) = 1 := Subtype.ext (by simp)
      rw [this, γ.1.target, δ.source]
    · congr 1
      ext; simp only; ring
  have h₁ := (hH.comp hφ₁).congr_path e₁
  have h₂ := (hH.comp hφ₂).congr_path e₂
  have hmid : (H ∘ φ₁) 1 =ᶠ[𝓝 t₀] F 1 :=
    end_unique γ h₁ hF (by
      simp only [Function.comp_apply]
      have : φ₁ 0 = 0 := Subtype.ext (by simp [φ₁])
      rw [this]
      exact hH0.trans h0.symm)
  refine ⟨H ∘ φ₂, h₂, ?_⟩
  have : φ₂ 0 = φ₁ 1 := Subtype.ext (by simp [φ₁, φ₂])
  simp only [Function.comp_apply, this]
  exact hmid

/-- Continuation along `γ` as a map `O → O`. -/
def contMap (γ : Loop S t₀) (φ : O S t₀) : O S t₀ :=
  mk (cont_end γ (rep_cont φ) (contFam_spec γ φ).1 (contFam_spec γ φ).2)

/-- The continuation map computed from any continuation of any representative. -/
theorem contMap_eq (γ : Loop S t₀) {f : ℂ → ℂ} (hf : Cont S t₀ f) {F : I → ℂ → ℂ}
    (hF : IsContinuation γ.1 F) (h0 : F 0 =ᶠ[𝓝 t₀] f) :
    contMap γ (mk hf) = mk (cont_end γ hf hF h0) := by
  apply mk_eq_mk
  apply end_unique γ (contFam_spec γ _).1 hF
  exact (contFam_spec γ _).2.trans ((rep_mk hf).trans h0.symm)

theorem contMap_add (γ : Loop S t₀) (φ ψ : O S t₀) :
    contMap γ (φ + ψ) = contMap γ φ + contMap γ ψ := by
  obtain ⟨hF, hF0⟩ := contFam_spec γ φ
  obtain ⟨hG, hG0⟩ := contFam_spec γ ψ
  have e := contMap_eq γ ((rep_cont φ).add (rep_cont ψ)) (hF.add hG) (hF0.add hG0)
  have e1 := contMap_eq γ (rep_cont φ) hF hF0
  have e2 := contMap_eq γ (rep_cont ψ) hG hG0
  calc contMap γ (φ + ψ) = contMap γ (mk ((rep_cont φ).add (rep_cont ψ))) := by
        rw [mk_add (rep_cont φ) (rep_cont ψ), ← eq_mk, ← eq_mk]
    _ = mk _ := e
    _ = mk (cont_end γ (rep_cont φ) hF hF0) + mk (cont_end γ (rep_cont ψ) hG hG0) := rfl
    _ = contMap γ φ + contMap γ ψ := by rw [← e1, ← e2, ← eq_mk, ← eq_mk]

theorem contMap_mul (γ : Loop S t₀) (φ ψ : O S t₀) :
    contMap γ (φ * ψ) = contMap γ φ * contMap γ ψ := by
  obtain ⟨hF, hF0⟩ := contFam_spec γ φ
  obtain ⟨hG, hG0⟩ := contFam_spec γ ψ
  have e := contMap_eq γ ((rep_cont φ).mul (rep_cont ψ)) (hF.mul hG) (hF0.mul hG0)
  have e1 := contMap_eq γ (rep_cont φ) hF hF0
  have e2 := contMap_eq γ (rep_cont ψ) hG hG0
  calc contMap γ (φ * ψ) = contMap γ (mk ((rep_cont φ).mul (rep_cont ψ))) := by
        rw [mk_mul (rep_cont φ) (rep_cont ψ), ← eq_mk, ← eq_mk]
    _ = mk _ := e
    _ = mk (cont_end γ (rep_cont φ) hF hF0) * mk (cont_end γ (rep_cont ψ) hG hG0) := rfl
    _ = contMap γ φ * contMap γ ψ := by rw [← e1, ← e2, ← eq_mk, ← eq_mk]

/-- Entire functions are fixed by continuation. -/
theorem contMap_entire (γ : Loop S t₀) {f : ℂ → ℂ} (hf : Differentiable ℂ f) :
    contMap γ (mk (Cont.entire (S := S) (t₀ := t₀) hf)) = mk (Cont.entire (S := S) (t₀ := t₀) hf) :=
  (contMap_eq γ _ (IsContinuation.const hf) EventuallyEq.rfl).trans rfl

theorem contMap_one (γ : Loop S t₀) : contMap γ 1 = 1 :=
  contMap_entire γ (f := 1) (differentiable_const 1)

/-- Continuing back along the reversed loop returns the germ. -/
theorem contMap_symm (γ : Loop S t₀) (φ : O S t₀) : contMap γ.symm (contMap γ φ) = φ := by
  obtain ⟨hF, hF0⟩ := contFam_spec γ φ
  have hc : Cont S t₀ (contFam γ φ 1) := cont_end γ (rep_cont φ) hF hF0
  have e1 : contMap γ φ = mk hc := by
    conv_lhs => rw [eq_mk φ]
    exact contMap_eq γ _ hF hF0
  rw [e1]
  obtain ⟨hG, hG0⟩ := contFam_spec γ.symm (mk hc)
  rw [contMap_eq γ.symm hc hG (hG0.trans (rep_mk _))]
  conv_rhs => rw [eq_mk φ]
  apply mk_eq_mk
  have hpath : (γ.symm.1 : I → ℂ) ∘ σ = γ.1 := by
    funext t
    show γ.1 (σ (σ t)) = γ.1 t
    rw [symm_symm]
  have hG' : IsContinuation γ.1 (contFam γ.symm (mk hc) ∘ σ) :=
    (hG.comp continuous_symm).congr_path hpath
  have h1 : (contFam γ.symm (mk hc) ∘ σ) 1 =ᶠ[𝓝 (γ.1 1)] contFam γ φ 1 := by
    have : (contFam γ.symm (mk hc) ∘ σ) 1 = contFam γ.symm (mk hc) 0 := by
      simp [Function.comp_apply]
    rw [this, γ.1.target]
    exact hG0.trans (rep_mk hc)
  have h2 := hG'.eventuallyEq γ.1.continuous hF (t₀ := 1) h1 0
  have : (contFam γ.symm (mk hc) ∘ σ) 0 = contFam γ.symm (mk hc) 1 := by
    simp [Function.comp_apply]
  rw [this, γ.1.source] at h2
  exact h2.trans hF0

/-- Continuation along a loop as a ring automorphism of `O`. -/
def contEquiv (γ : Loop S t₀) : O S t₀ ≃+* O S t₀ where
  toFun := contMap γ
  invFun := contMap γ.symm
  left_inv := contMap_symm γ
  right_inv φ := by
    have := contMap_symm γ.symm φ
    have hs : γ.symm.symm = γ := by
      apply Subtype.ext; ext t; simp [Loop.symm]
    rwa [hs] at this
  map_mul' := contMap_mul γ
  map_add' := contMap_add γ

/-! ### The fraction field and the action -/

instance : NoZeroDivisors (O S t₀) where
  eq_zero_or_eq_zero_of_mul_eq_zero {φ ψ} h := by
    rw [eq_mk φ, eq_mk ψ] at h ⊢
    have hf := (rep_cont φ).1
    have hg := (rep_cont ψ).1
    have h' : rep φ * rep ψ =ᶠ[𝓝 t₀] 0 := Germ.coe_eq.1 (congrArg Subtype.val h)
    rcases hf.eventually_eq_zero_or_eventually_ne_zero with h1 | h1
    · left; exact Subtype.ext (Germ.coe_eq.2 h1)
    rcases hg.eventually_eq_zero_or_eventually_ne_zero with h2 | h2
    · right; exact Subtype.ext (Germ.coe_eq.2 h2)
    exfalso
    have := (h1.and h2).and (nhdsWithin_le_nhds h')
    obtain ⟨z, ⟨hz1, hz2⟩, hz⟩ := this.exists
    exact mul_ne_zero hz1 hz2 hz

instance : Nontrivial (O S t₀) :=
  ⟨⟨0, 1, fun h => by
    have : ((0 : ℂ → ℂ) : Germ (𝓝 t₀) ℂ) = ((1 : ℂ → ℂ) : Germ (𝓝 t₀) ℂ) := congrArg Subtype.val h
    have h1 := (Germ.coe_eq.1 this).self_of_nhds
    simp at h1⟩⟩

instance : IsDomain (O S t₀) := NoZeroDivisors.to_isDomain _

/-- The field of fractions of continuable germs. -/
abbrev FS (S : Set ℂ) (t₀ : ℂ) : Type := FractionRing (O S t₀)

/-- Continuation along a loop on the fraction field. -/
def contField (γ : Loop S t₀) : RingAut (FS S t₀) :=
  IsLocalization.ringEquivOfRingEquiv (M := nonZeroDivisors (O S t₀))
    (T := nonZeroDivisors (O S t₀)) (FS S t₀) (FS S t₀) (contEquiv γ)
    (MulEquivClass.map_nonZeroDivisors (contEquiv γ))

theorem contField_algebraMap (γ : Loop S t₀) (φ : O S t₀) :
    contField γ (algebraMap _ (FS S t₀) φ) = algebraMap _ _ (contMap γ φ) :=
  IsLocalization.ringEquivOfRingEquiv_eq (M := nonZeroDivisors (O S t₀))
    (T := nonZeroDivisors (O S t₀)) (S := FS S t₀) (Q := FS S t₀) _ φ

/-- The monodromy group: the free group on the loops. -/
abbrev Γ (S : Set ℂ) (t₀ : ℂ) : Type := FreeGroup (Loop S t₀)

def monodromy : Γ S t₀ →* RingAut (FS S t₀) := FreeGroup.lift contField

instance : MulSemiringAction (Γ S t₀) (FS S t₀) :=
  MulSemiringAction.compHom _ monodromy

theorem smul_def (g : Γ S t₀) (x : FS S t₀) : g • x = monodromy g x := rfl

/-- An element of `O` fixed by every loop is fixed by the whole group. -/
theorem smul_algebraMap_of_fixed {φ : O S t₀} (h : ∀ γ : Loop S t₀, contMap γ φ = φ) (g : Γ S t₀) :
    g • algebraMap _ (FS S t₀) φ = algebraMap _ _ φ := by
  have hof : ∀ γ : Loop S t₀, FreeGroup.of γ • algebraMap _ (FS S t₀) φ = algebraMap _ _ φ := by
    intro γ
    rw [smul_def, monodromy, FreeGroup.lift_apply_of, contField_algebraMap, h]
  induction g using FreeGroup.induction_on with
  | one => exact one_smul _ _
  | of γ => exact hof γ
  | inv_of γ _ => exact inv_smul_eq_iff.2 (hof γ).symm
  | mul g g' ih ih' => rw [mul_smul, ih', ih]

/-! ### Rational functions -/

/-- A polynomial as a continuable germ. -/
def polyO (p : Polynomial ℂ) : O S t₀ := mk (Cont.entire (S := S) (t₀ := t₀) p.differentiable)

theorem contMap_polyO (γ : Loop S t₀) (p : Polynomial ℂ) : contMap γ (polyO p) = polyO p :=
  contMap_entire γ p.differentiable

/-- `K = ℂ(t)` inside the field of fractions. -/
def Kf (S : Set ℂ) (t₀ : ℂ) : Subfield (FS S t₀) :=
  Subfield.closure (range fun p : Polynomial ℂ => algebraMap (O S t₀) (FS S t₀) (polyO p))

theorem fixK (g : Γ S t₀) : ∀ x ∈ Kf S t₀, g • x = x := by
  have : Kf S t₀ ≤ FixedPoints.subfield (Γ S t₀) (FS S t₀) := by
    refine Subfield.closure_le.2 ?_
    rintro _ ⟨p, rfl⟩
    exact fun g => smul_algebraMap_of_fixed (fun γ => contMap_polyO γ p) g
  exact fun x hx => this hx g

end SemialgMoments.ThmE.Analytic
