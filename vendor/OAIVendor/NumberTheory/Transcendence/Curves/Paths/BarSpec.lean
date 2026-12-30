module

public import OAIVendor.NumberTheory.Transcendence.Curves.Cobar.Eval
public import OAI.NumberTheory.Transcendence.Geo.An.SolAff
public import OAI.NumberTheory.Transcendence.Geo.Point.RatPt
public import OAIVendor.NumberTheory.Transcendence.Geo.Point.RatPt.Restored
public import OAI.NumberTheory.Transcendence.Groups.RSys.Matrix
public import Mathlib.Topology.MetricSpace.Ultra.TotallySeparated
public import OAI.NumberTheory.Transcendence.Curves.Paths.GalRel
public import Mathlib.Topology.Algebra.Group.Units
public import OAIVendor.NumberTheory.Transcendence.Curves.Paths.Matrices
public import OAIVendor.NumberTheory.Transcendence.Curves.Paths.TWordsTopology
public import OAI.NumberTheory.Transcendence.Curves.Paths.ProPath
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.RingTheory.FiniteType
public import OAI.NumberTheory.Transcendence.Torsion.ZHat
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.EtTrans

/-!
# Target for Galois compatibility of the path Cell

On a smooth affine curve: whenever we have bases matching the
path coordinates (evaluation in the raw Cell), Galois transport
by profinite paths agrees with étale transport on coefficients.
Dual convention: path coordinates are homological.
-/

@[expose] public section
noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry Module Matrix

namespace OAI.NumberTheory.Transcendence

namespace Sol

open SFT

variable {k A : Type} [CommRing k] [CommRing A] [Algebra k A] [Algebra.FiniteType k A]

/-- The affine section determined by a rational point. -/
def affSec (x : Sol (.id k) A) : 𝟙_ (SchFT k) ⟶ aff k A :=
  sectionEquiv _ x.affPt

lemma affSec_pt (x : Sol (.id k) A) {R : Type} [CommRing R] (s : k →+* R) :
    x.affSec.pt (basePt (Sp.pt s)) = (x.extend s).affPt :=
  (ratEquiv_pt x.affPt _).trans ((ratMap_sp ..).trans (x.affPt_map s).symm)

lemma affSec_comp {B : Type} [CommRing B] [Algebra k B] [Algebra.FiniteType k B]
    (x : Sol (.id k) B) (f : A →ₐ[k] B) :
    (x.comp f).affSec = x.affSec ≫ affMap f :=
  (congrArg (sectionEquiv _) (x.affPt_comp f)).trans (ratEquiv_comp x.affPt _).symm

end Sol

namespace Curves.Cobar

variable {k A : Type} [Field k] [CommRing A] [Algebra k A] [Algebra.FiniteType k A]
  {s : k →+* ℂ}

def affPath (x y : Sol (.id k) A) (p : Path (x.extend s) (y.extend s)) :
    PathAt (Sp.pt s) x.affSec y.affSec :=
  (p.map Sol.continuous_affPt).cast (x.affSec_pt s) (y.affSec_pt s)

lemma affPath_apply (x y : Sol (.id k) A) (p : Path (x.extend s) (y.extend s)) (t) :
    affPath x y p t = (p t).affPt := rfl

namespace Raw

open Cell MumfordTate Groups

/-- Matching the path coordinates by evaluation (it suffices to exhibit
one representative of each class). -/
def Matches {x y : Sol (.id k) A} {n : ℕ} {X : Cell (SchFT k)} {α : Type}
    (b : PathBasis (Sol s A) α) (f : cell x.affSec y.affSec n ⟶ X)
    (c : Basis (Word α n) ℚ (X.HB (Sp.pt s) ℚ 0)) : Prop :=
  ∀ g : πpath (x.extend s) (y.extend s), ∃ p, Path.Homotopic.Quotient.mk p = g ∧
    ∀ i, eval (affPath x y p) (pullB (Sp.pt s) ℚ 0 f (c i)) = b.betti ℚ n g i



end Raw
end Curves.Cobar
end OAI.NumberTheory.Transcendence
