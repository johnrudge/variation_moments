module

public import OAI.NumberTheory.Transcendence.Geo.Analytic.Integration
public import OAI.NumberTheory.Transcendence.Geo.Analytic.SimplexStokes
public import SemialgMoments.OAIExt.OAI.NumberTheory.Transcendence.Geo.Betti.RelPath
import Mathlib.Topology.Metrizable.Urysohn
import OAI.NumberTheory.Transcendence.Geo.Analytic.Bump

/-!
# Cochains from integration

* `Betti.smoothCochain`, `Betti.restrictSmooth`.
* `Analytic.Form.integralCochain`, `Analytic.Form.integralClass`.
* Relative versions (fiber): `Betti.relRestrictSmooth`, `Analytic.Form.relIntegralClass` etc.
* Restriction in diagrams: `Betti.viaRestrictSmooth F A` for `F` into plot spaces.
  You may want `attribute [local implicit_reducible] Functor.comp`.
* Formulas to evaluate such periods on paths. In fact, a singular cohomology
  class restricting to a given smooth singular cohomology class has a
  representative restricting *at cochain level* to the given representative.
  See e.g. `Betti.exists_integral_rep`.

No degree restriction on input forms: we integrate the component in
the matching degree. Work with any plot spaces unless noted.
-/

@[expose] public section
noncomputable section
open CategoryTheory Simplicial Function Set TopologicalSpace

namespace OAI.NumberTheory.Transcendence

namespace Analytic

variable (X : Type*) [TopologicalSpace X] [Plots X] [CManifold X]



end Analytic


open Analytic

namespace Betti

variable (A : Type) [AddCommGroup A] (X : Type) [TopologicalSpace X] [Plots X]
  {Y : Type} [TopologicalSpace Y] [Plots Y]
  {i : ℤ} {n : ℕ}




variable {X} (f : C(X,Y)) (hf : ∀ x, SmoothAt f x)



variable {A} {B : Type} [AddCommGroup B]



variable (R : Type*) [Ring R] [Module R A]



end Betti

open Betti

namespace Analytic.Form

variable {X Y : Type} [TopologicalSpace X] [Plots X] [TopologicalSpace Y] [Plots Y]
  {i j : ℤ} {n : ℕ}




















end Analytic.Form

/-! ## Relative version -/

section Relative
variable {X D : Type} [TopologicalSpace X] [Plots X] [TopologicalSpace D] [Plots D]

open Cx.fiber

namespace Betti

variable (A : Type) [AddCommGroup A] (f : C(D,X)) (hf : ∀ x, SmoothAt f x)




variable {A}


end Betti

namespace Analytic.Form

variable (f : C(D,X)) (hf : ∀ x, SmoothAt f x)









variable {f hf} {α α' : Form X} {β β' : Form D}





end Analytic.Form

namespace Betti

open Analytic.Form

variable {i : ℤ} {α : Form X} {β : Form D} {f : C(D,X)} {hf : ∀ x, SmoothAt f x}




end Betti

end Relative

/-! ## Evaluations in low degrees -/

namespace Betti

open Analytic.Form

variable {X : Type} [TopologicalSpace X] [Plots X] {α : Form X}




variable {x y : X} {F : ℝ → X}




lemma relValue_of_integral {D : Type} [TopologicalSpace D] [Plots D]
    {f : C(D,X)} {hs : ∀ x, SmoothAt f x} {β : Form D} {a : relCohom ℂ f 1}
    (h : d α = 0) (g : pullGlobal f hs α = d β)
    (e : (relRestrictSmooth ℂ f hs).H 1 a = relIntegralClass f hs 1 α β)
    {x y : D} (p : Path (f x) (f y)) (hf : SmoothOn F (Icc 0 1)) (hp : ∀ t : unitInterval, F t = p t) :
    relValue f p a = (∫ u in 0..1, Ext.eval (fun _ : Fin 1 => (1 : ℝ)) (α.eval F u)) +
      β.value x - β.value y := by
  obtain ⟨c,hc,rfl,e₁,e₂⟩ := exists_relIntegral_rep h g e
  change (restrictSmooth ℂ D).f 0 (relCorrection f c) = integralCochain 0 β at e₂
  rw [relValue_cl p hc, pathEval_of_integral e₁ p hf hp,
    evalZero_of_integral e₂, evalZero_of_integral e₂]

end Betti

/-! ## Restriction in diagrams -/

namespace Betti

variable {C : Type*} [Category* C] {k : Reg} (F : C ⥤ PlotCat.{0} k)
  (A : Type) [AddCommGroup A]












variable {F} {G H : C ⥤ PlotCat.{0} k}








end Betti

/-! ## Some assembly specs

These are intermediate inputs used in normalizing integration
against rational cohomology.
-/



end OAI.NumberTheory.Transcendence
