module

public import OAI.NumberTheory.Transcendence.Geo.Analytic.PeriodIntegration
public import OAI.NumberTheory.Transcendence.Geo.Analytic.SmoothBridge
public import OAI.NumberTheory.Transcendence.Geo.Analytic.HolToSmooth
public import OAI.NumberTheory.Transcendence.Geo.Deligne.PeriodOps
public import OAI.NumberTheory.Transcendence.Geo.Betti.Wrapper
public import SemialgMoments.OAIExt.OAI.NumberTheory.Transcendence.MixedTate.AV.XPairForm
import OAI.NumberTheory.Transcendence.Geo.An.Smooth
import OAI.NumberTheory.Transcendence.Geo.Analytic.DrCmpProof
import OAI.NumberTheory.Transcendence.Geo.SA.Scheme
import OAI.NumberTheory.Transcendence.Geo.SA.Topology

/-! # Algebraic periods by integration

* `Geo.toForm`: global algebraic differential forms as smooth forms
  on complex point spaces (canonical map via holomorphic forms).
  Unbundled as `Geo.asForm` to `Analytic.Form`.
* `Cell.viaRestrictSmooth_period_fromForms`: the period of an algebraic
  differential form computed by integration on smooth simplices.
  Holds for any smooth cell. Also single schemes and pairs.

Germs of `asForm`: `Geo.raw_asForm`, `stalkForm`, `holizeOs`, `holizeStalk`.
Dlog computed in `Geo.asForm_dlog`.

For performance and defeq: if hiding definitions like `DiffSpace.sections`,
hide also `Geo.toForm` (`attribute [local irreducible]`), lest unfolding
under such local attributes trigger projection errors.

See also `Geo.Analytic.Integration` on extracting pairings with paths.
-/

@[expose] public section
noncomputable section

open CategoryTheory Opposite AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence

open Analytic
open Cx (NatX)
open TopologicalSpace (Opens MetrizableSpace)


attribute [local instance] Cx.ScalarF.comp'
attribute [local irreducible]
  DiffSpace.derived
  CxSh.god CxSh.Arrow.rg CxSh.Hom.rg
  Cell.coh Cell.cohNat Cell.betSh

namespace Geo

open PlotCat

variable {K : Type} [CommRing K] (σ : K →+* ℂ)

section

attribute [local irreducible]
  DiffSpace.sections DiffSpace.into
  LogFam.space LogFam.Map.space LogFam.spaceScalar
  PlotCat.holSpace PlotCat.Hom.holSpace PlotCat.holScalar



variable {X Y : SchFT K} {i j : ℤ}









end


end Geo

/-! ## Comparison -/

attribute [local irreducible] Cx.Hom.H

namespace Cell
open Geo PlotCat Betti

variable {K : Type} [Field K] (X : Cell (SchFT K)) (σ : K →+* ℂ)


private def cmpDerived :
    NatX (Hol σ) ((SFT.anPlotFunctor (Sp.pt σ)).op ⋙ smoothDerived .hol) :=
  holToDerived.whisker (SFT.anPlotFunctor (Sp.pt σ)).op

private lemma comp_into :
    ((smoothInto .hol).whisker (SFT.anPlotFunctor (Sp.pt σ)).op).comp (toForm σ) =
      (cmpDerived σ).comp ((NtoHol σ).comp (Ninto K)) := by
  rw [plottedMap_compare]
  exact congrArg (fun f => (f.whisker (SFT.anPlotFunctor (Sp.pt σ)).op).comp
    (comparePlotted DiffSpace.sections σ)) holToDerived_into.symm

private lemma comp_augment :
    (cmpDerived σ).comp (toHol σ) =
      (smoothAugment .hol).whisker (SFT.anPlotFunctor (Sp.pt σ)).op :=
  congrArg (fun f => f.whisker (SFT.anPlotFunctor (Sp.pt σ)).op) holToDerived_augment

attribute [local irreducible]
  DiffSpace.sections DiffSpace.into
  LogFam.space LogFam.Map.space LogFam.spaceScalar
  PlotCat.holSpace PlotCat.Hom.holSpace PlotCat.holScalar

attribute [local irreducible] Geo.toForm

variable [Geo.Comparison]


/-! ### Single schemes and pairs -/

variable {A B : SchFT K} {i : ℤ}


variable {f : B ⟶ A} {a : ((NΓ K).obj (op A)).E i}
  {b : ((NΓ K).obj (op B)).E (i-1)}

omit [Geo.Comparison] in
lemma PairFormCycle.pull_asForm (h : PairFormCycle f a b) :
    Form.pullGlobal (f.an (Sp.pt σ)) (smoothAtAn _ f) (asForm σ a) =
      Form.d (asForm σ b) := by
  rw [Geo.pull_asForm, h.2, asForm_d]

/-- Period by integration for a relative cocycle in global algebraic forms. -/
theorem relRestrictSmooth_period_pairForm [Smooth A.π] [Smooth B.π]
    (h : PairFormCycle f a b) :
    (relRestrictSmooth ℂ (f.an (Sp.pt σ)) (smoothAtAn _ f)).H i (pairB (Sp.pt σ) ℂ i f
      ((pair f).period σ i (pairForm f i a b))) =
    Form.relIntegralClass (f.an (Sp.pt σ)) (smoothAtAn _ f) i (asForm σ a) (asForm σ b) := by
  have hs : ∀ j, Smooth ((pair f).X j).π := by
    rintro (_ | _)
    · exact ‹Smooth B.π›
    · exact ‹Smooth A.π›
  have e := congrArg
    ((cohPairIso (smoothVia (SFT.anPlotFunctor (Sp.pt σ)) ℂ) f).hom.H i)
    ((pair f).viaRestrictSmooth_period_fromForms σ hs
      ((cohPairIso (NΓ K) f).inv.H i
        ((Cx.fiber ((NΓ K).map f.op)).cl (Cx.fiber.mk a b))))
  erw [Cx.square_H_apply (cohPairIso_nat _ _ _), Cx.square_H_apply (cohPairIso_nat _ _ _),
    Cx.iso_inv_hom_H_apply, Cx.Hom.H_cl (Cx.fiber.map _ _ _) h.cycle_mk] at e
  exact e

end Cell

/-! ## Germ computations -/

namespace Geo

variable {K : Type} [CommRing K] (σ : K →+* ℂ) {X : SchFT K}








variable {x : X.pt (Sp.pt σ)}





variable {U : Opens (X.pt (Sp.pt σ))} {φ : X.pt (Sp.pt σ) → ℂ}










end Geo
end OAI.NumberTheory.Transcendence
