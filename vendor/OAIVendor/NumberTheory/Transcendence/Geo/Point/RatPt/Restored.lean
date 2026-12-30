module

public import OAI.NumberTheory.Transcendence.Geo.Point.RatPt
public import OAI.NumberTheory.Transcendence.Geo.Point.Section

/-! # Rational points on SFT schemes -/

@[expose] public section
noncomputable section

open CategoryTheory
universe u

namespace AlgebraicGeometry.SFT

variable {R A B : Type u} [CommRing R] [CommRing A] [CommRing B] {X Y : SchFT R}



lemma hom_ratMap (p : (Sp R).pt A) (x : X.ratPt) :
    (X.ratMap p x).val.hom = p.hom ≫ x.val.hom := by
  rw [val_ratMap, Scheme.pt.hom_map, Scheme.pt.toRingHom, Sp.map_pre]









lemma ratEquiv_pt {p : (Sp R).pt A} (x : X.ratPt) (y : (base (Sp R)).pt p) :
    (X.ratEquiv x).pt y = X.ratMap p x := by
  rw [basePt_unique y]
  exact Subtype.ext (Scheme.pt.ext (hom_ratMap p x).symm)


end AlgebraicGeometry.SFT
