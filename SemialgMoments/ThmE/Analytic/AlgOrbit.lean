module

public import SemialgMoments.ThmE.Analytic.AlgNils

/-!
# Algebraic germs have finite monodromy orbits

For an algebraic germ `φ` in the Nilsson ring (a root of `p(z, ·)` near the regular point `t₀`),
the orbit of `φ` in `FN` under the monodromy group is finite (`finite_orbit`). So its `ℚ`-span
is finite dimensional (`finiteDimensional_span_orbit`). This is condition `fin''` of an
admissible pair for the diagonal side.
-/

@[expose] public section
noncomputable section

open Filter Topology Set Metric Complex Polynomial unitInterval
open scoped Classical

namespace SemialgMoments.ThmE.Analytic

open SemialgMoments.Monodromy

variable {S : Set ℂ} {t₀ : ℂ} {p : ℂ[X][X]} (hS : S.Finite)

/-- Evaluation at the base point. -/
def evalO : O S t₀ →+* ℂ where
  toFun φ := rep φ t₀
  map_one' := by
    have : rep (1 : O S t₀) =ᶠ[𝓝 t₀] 1 := Germ.coe_eq.1 (rep_coe 1)
    simpa using this.eq_of_nhds
  map_mul' φ ψ := (rep_mul φ ψ).eq_of_nhds
  map_zero' := by
    have : rep (0 : O S t₀) =ᶠ[𝓝 t₀] 0 := Germ.coe_eq.1 (rep_coe 0)
    simpa using this.eq_of_nhds
  map_add' φ ψ := (rep_add φ ψ).eq_of_nhds

instance : CharZero (O S t₀) := RingHom.charZero (evalO (S := S) (t₀ := t₀))

instance : CharZero (NR t₀ hS) := RingHom.charZero ((evalO (S := S) (t₀ := t₀)).comp (NR t₀ hS).subtype)

instance : CharZero (FN (t₀ := t₀) hS) :=
  charZero_of_injective_algebraMap (IsFractionRing.injective (NR t₀ hS) (FN (t₀ := t₀) hS))

/-- Root germs of `p` in the Nilsson ring. -/
def RootN (p : ℂ[X][X]) : Set (NR t₀ hS) :=
  {ψ | ∀ᶠ z in 𝓝 t₀, (spec p z).eval (rep (ψ : O S t₀) z) = 0}

theorem contMap_root (γ : Loop S t₀) {f : O S t₀}
    (hf : ∀ᶠ z in 𝓝 t₀, (spec p z).eval (rep f z) = 0) :
    ∀ᶠ z in 𝓝 t₀, (spec p z).eval (rep (Analytic.contMap γ f) z) = 0 := by
  obtain ⟨hF, hF0⟩ := contFam_spec γ f
  have h1 := root_of_continuation (p := p) γ.1.continuous hF
    (by rw [γ.1.source]; filter_upwards [hF0, hf] with z h1 h2; rw [h1]; exact h2) 1
  rw [γ.1.target] at h1
  filter_upwards [rep_mk (cont_end γ (rep_cont f) hF hF0), h1] with z h2 h3
  rw [show rep (Analytic.contMap γ f) z = contFam γ f 1 z from h2]; exact h3

theorem contEquivN_root (γ : Loop S t₀) {ψ : NR t₀ hS} (h : ψ ∈ RootN hS p) :
    contEquivN hS γ ψ ∈ RootN hS p :=
  contMap_root γ h

theorem contEquivN_symm_root (γ : Loop S t₀) {ψ : NR t₀ hS} (h : ψ ∈ RootN hS p) :
    (contEquivN hS γ).symm ψ ∈ RootN hS p :=
  contMap_root γ.symm h

theorem orbit_root {ψ : NR t₀ hS} (h : ψ ∈ RootN hS p) (g : Γ S t₀) :
    ∃ ψ' ∈ RootN hS p, g • algebraMap (NR t₀ hS) (FN (t₀ := t₀) hS) ψ =
      algebraMap (NR t₀ hS) (FN (t₀ := t₀) hS) ψ' := by
  induction g using FreeGroup.induction_on generalizing ψ with
  | one => exact ⟨ψ, h, one_smul _ _⟩
  | of γ =>
    exact ⟨_, contEquivN_root hS γ h, by rw [smul_of, contFieldN_algebraMap]⟩
  | inv_of γ _ =>
    refine ⟨_, contEquivN_symm_root hS γ h, ?_⟩
    rw [inv_smul_eq_iff, smul_of, contFieldN_algebraMap, RingEquiv.apply_symm_apply]
  | mul g g' ih ih' =>
    obtain ⟨ψ₁, h₁, e₁⟩ := ih' h
    obtain ⟨ψ₂, h₂, e₂⟩ := ih h₁
    exact ⟨ψ₂, h₂, by rw [mul_smul, e₁, e₂]⟩

/-- Root germs at a regular point are determined by their value. -/
theorem root_injOn (hreg : t₀ ∈ Regular p) :
    Set.InjOn (fun ψ : NR t₀ hS => rep (ψ : O S t₀) t₀) (RootN hS p) := by
  intro ψ₁ h₁ ψ₂ h₂ h12
  let e : Curve p := ⟨(t₀, rep (ψ₁ : O S t₀) t₀), hreg, h₁.self_of_nhds⟩
  have a1 := e.branch_unique (rep_cont (ψ₁ : O S t₀)).1.continuousAt rfl h₁
  have a2 := e.branch_unique (rep_cont (ψ₂ : O S t₀)).1.continuousAt h12.symm h₂
  have heq : rep (ψ₁ : O S t₀) =ᶠ[𝓝 t₀] rep (ψ₂ : O S t₀) := a1.trans a2.symm
  apply Subtype.ext
  rw [eq_mk (ψ₁ : O S t₀), eq_mk (ψ₂ : O S t₀)]
  exact mk_eq_mk _ _ heq

theorem rootN_finite (hreg : t₀ ∈ Regular p) : (RootN (t₀ := t₀) hS p).Finite := by
  have hp : spec p t₀ ≠ 0 := spec_ne_zero hreg.1
  refine Set.Finite.of_finite_image ?_ (root_injOn hS hreg)
  refine (spec p t₀).roots.toFinset.finite_toSet.subset ?_
  rintro _ ⟨ψ, hψ, rfl⟩
  simp only [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hp, IsRoot.def]
  exact hψ.self_of_nhds

theorem finite_orbit (hreg : t₀ ∈ Regular p) {ψ : NR t₀ hS} (h : ψ ∈ RootN hS p) :
    (Set.range fun g : Γ S t₀ => g • algebraMap (NR t₀ hS) (FN (t₀ := t₀) hS) ψ).Finite := by
  refine ((rootN_finite hS hreg).image (algebraMap (NR t₀ hS) (FN (t₀ := t₀) hS))).subset ?_
  rintro _ ⟨g, rfl⟩
  obtain ⟨ψ', h', e'⟩ := orbit_root hS h g
  exact ⟨ψ', h', e'.symm⟩

/-- **Condition `fin''`** for algebraic germs. -/
theorem finiteDimensional_span_orbit (hreg : t₀ ∈ Regular p) {ψ : NR t₀ hS}
    (h : ψ ∈ RootN hS p) :
    FiniteDimensional ℚ (Submodule.span ℚ
      (Set.range fun g : Γ S t₀ => g • algebraMap (NR t₀ hS) (FN (t₀ := t₀) hS) ψ)) :=
  FiniteDimensional.span_of_finite ℚ (finite_orbit hS hreg h)

end SemialgMoments.ThmE.Analytic
