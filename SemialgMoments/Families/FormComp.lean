module

public import SemialgMoments.Families.FormFinal

/-!
# The complement pair `(Y ∖ F_s, D ∖ F_s)` in every degree

* `CRelC`, `BRelC`, `LamC 𝔇 q s = H_q(Y ∖ F_s, D ∖ F_s; ℤ)` (smooth cubical model), `clsC`.
* `CompForm 𝔇 s ρ`: a smooth `q`-form near `Y ∖ F_s`, closed on `Y ∖ F_s` and restricting to
  zero on each component of `D ∖ F_s`.
* `pairC`: the pairing `[Z] ↦ ∫_Z ρ` (Stokes), and `perC ρ η = ∫_η ρ`.
* `IsTransportC`: a transported family of classes of the complement pairs along a ray (near each
  parameter one fixed relative cycle represents the classes).
* `ZCoeffsC`: the coefficients of `ρ_r` in `z` are restrictions of semialgebraic functions.
-/

@[expose] public section
noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped ContDiff

namespace SemialgMoments.ArithVar.VarN

namespace FormTransport

open FormStokes FormPair FormSA RayTop TrivChains TrivHyp CubeDatum HomTransport
open OAI.NumberTheory.Transcendence.Geo OAI.NumberTheory.Transcendence.Geo.SA

variable {𝔇 : CubeDatum} {q : ℕ}

variable (𝔇 q) in
/-- Smooth relative `q`-cycles of `(Y ∖ F_s, D ∖ F_s)`. -/
def CRelC (s : ℂ) : AddSubgroup (Chain q 𝔇.N) where
  carrier := {Z | SuppIn Z (YF 𝔇 s) ∧ RelCycle q Z (DF 𝔇 s)}
  add_mem' h h' := ⟨suppIn_add h.1 h'.1, relCycle_add h.2 h'.2⟩
  zero_mem' := ⟨HomTransport.suppIn_zero' _, relCycle_zero _⟩
  neg_mem' h := ⟨HomTransport.suppIn_neg h.1, LerayHypProof.relCycle_neg h.2⟩

variable (𝔇 q) in
/-- Relative boundaries `∂e + d`, `e` smooth in `Y ∖ F_s`, `d` smooth in `D ∖ F_s`. -/
def BRelC (s : ℂ) : AddSubgroup (Chain q 𝔇.N) where
  carrier := {Z | ∃ (e : Chain (q + 1) 𝔇.N) (d : Chain q 𝔇.N), SuppIn e (YF 𝔇 s) ∧
    SuppIn d (DF 𝔇 s) ∧ Z = bdry e + d}
  add_mem' := by
    rintro _ _ ⟨e, d, he, hd, rfl⟩ ⟨e', d', he', hd', rfl⟩
    exact ⟨e + e', d + d', suppIn_add he he', suppIn_add hd hd', by rw [map_add]; abel⟩
  zero_mem' := ⟨0, 0, HomTransport.suppIn_zero' _, HomTransport.suppIn_zero' _, by simp⟩
  neg_mem' := by
    rintro _ ⟨e, d, he, hd, rfl⟩
    exact ⟨-e, -d, HomTransport.suppIn_neg he, HomTransport.suppIn_neg hd, by rw [map_neg]; abel⟩

variable (𝔇 q) in
/-- **`H_q(Y ∖ F_s, D ∖ F_s; ℤ)`** (smooth cubical model). -/
abbrev LamC (s : ℂ) : Type :=
  CRelC 𝔇 q s ⧸ (BRelC 𝔇 q s).addSubgroupOf (CRelC 𝔇 q s)

/-- The class of a smooth relative cycle of the complement pair. -/
def clsC {s : ℂ} (Z : Chain q 𝔇.N) (h : Z ∈ CRelC 𝔇 q s) : LamC 𝔇 q s :=
  QuotientAddGroup.mk (⟨Z, h⟩ : CRelC 𝔇 q s)

theorem clsC_surj {s : ℂ} (κ : LamC 𝔇 q s) : ∃ Z, ∃ h : Z ∈ CRelC 𝔇 q s, κ = clsC Z h := by
  obtain ⟨⟨Z, h⟩, rfl⟩ := QuotientAddGroup.mk_surjective κ
  exact ⟨Z, h, rfl⟩

theorem sub_mem_BRelC_of_clsC_eq {s : ℂ} {Z Z' : Chain q 𝔇.N} {h : Z ∈ CRelC 𝔇 q s}
    {h' : Z' ∈ CRelC 𝔇 q s} (he : clsC Z h = clsC Z' h') : Z' - Z ∈ BRelC 𝔇 q s := by
  have := (QuotientAddGroup.eq).1 he
  rw [AddSubgroup.mem_addSubgroupOf] at this
  simpa [sub_eq_neg_add] using this

theorem levelSet_YF (s : ℂ) : LevelSet 𝔇.eqs (YF 𝔇 s) := by
  rintro y ⟨⟨hy, -⟩, -⟩ y' ⟨⟨hy', -⟩, -⟩ i
  rw [hy i, hy' i]

theorem levelSet_DFc (s : ℂ) : LevelSet 𝔇.eqs (DF 𝔇 s) := fun y hy y' hy' =>
  levelSet_YF s y ⟨hy.1.1, hy.2⟩ y' ⟨hy'.1.1, hy'.2⟩

theorem DF_sub_YF {s : ℂ} : DF 𝔇 s ⊆ YF 𝔇 s := fun _ hy => ⟨hy.1.1, hy.2⟩

variable (𝔇) in
/-- **A form on the complement pair** `(Y ∖ F_s, D ∖ F_s)`: a smooth `q`-form on an open
neighbourhood of `Y ∖ F_s` in `ℂ^N`, closed on `Y ∖ F_s` and restricting to zero on each
component of `D ∖ F_s`. -/
def CompForm (s : ℂ) (ρ : Form q 𝔇.N) : Prop :=
  ∃ W : Set (Fin 𝔇.N → ℂ), IsOpen W ∧ YF 𝔇 s ⊆ W ∧ ContDiffOn ℝ ∞ ρ W ∧
    ClosedOnP 𝔇.eqs ρ (YF 𝔇 s) ∧ ZeroOnFaces 𝔇.eqs (zc 𝔇) ρ (DF 𝔇 s)

/-- **The pairing `[Z] ↦ ∫_Z ρ`** of `H_q(Y ∖ F_s, D ∖ F_s)` with a form on the complement
pair. -/
def pairC {s : ℂ} (ρ : Form q 𝔇.N) (hρ : CompForm 𝔇 s ρ) : LamC 𝔇 q s →+ ℂ :=
  QuotientAddGroup.lift _ ((fPerHom ρ).comp (CRelC 𝔇 q s).subtype) (by
    rintro ⟨Z, hZ⟩ hB
    rw [AddSubgroup.mem_addSubgroupOf] at hB
    obtain ⟨e, d, he, hd, hed⟩ := hB
    obtain ⟨W, hW, hFW, hρs, hcl, hz⟩ := hρ
    show fPer ρ Z = 0
    rw [show Z = bdry e + d from hed, fPer_add,
      fPer_bdry_eq_zero_closed 𝔇.eqs ρ hW hFW (hρs.of_le (by simp)) (levelSet_YF s) hcl e he,
      fPer_eq_zero_faces 𝔇.eqs (zc 𝔇) hW (fun y hy => hFW (DF_sub_YF hy)) hρs.continuousOn
        (levelSet_DFc s) (fun y hy => by
          obtain ⟨-, k, hk⟩ := hy.1
          exact ⟨k, hk⟩) hz d hd, add_zero])

theorem pairC_cls {s : ℂ} (ρ : Form q 𝔇.N) (hρ : CompForm 𝔇 s ρ) (Z : Chain q 𝔇.N)
    (h : Z ∈ CRelC 𝔇 q s) : pairC ρ hρ (clsC Z h) = fPer ρ Z := rfl

/-- **The integral `∫_η ρ`** over a class of the complement pair (zero if `ρ` is not a form on
the complement pair). -/
def perC {s : ℂ} (ρ : Form q 𝔇.N) (η : LamC 𝔇 q s) : ℂ := by
  classical exact if h : CompForm 𝔇 s ρ then pairC ρ h η else 0

theorem perC_eq {s : ℂ} {ρ : Form q 𝔇.N} (hρ : CompForm 𝔇 s ρ) {Z : Chain q 𝔇.N}
    (h : Z ∈ CRelC 𝔇 q s) {η : LamC 𝔇 q s} (hη : η = clsC Z h) : perC ρ η = fPer ρ Z := by
  rw [perC, dite_eq_left hρ, hη, pairC_cls]

variable (𝔇) in
/-- A **transported family** of classes `η_r ∈ H_q(Y ∖ F_{sr r}, D ∖ F_{sr r})`, `r ∈ J`: near
every parameter, one fixed relative cycle represents the classes. -/
def IsTransportC (sr : ℝ → ℂ) (J : Set ℝ) (κ : ∀ r, LamC 𝔇 q (sr r)) : Prop :=
  ∀ r₀ ∈ J, ∃ Z : Chain q 𝔇.N, ∀ᶠ r in 𝓝 r₀, r ∈ J → ∃ h : Z ∈ CRelC 𝔇 q (sr r), κ r = clsC Z h

variable (𝔇) in
/-- The coefficients of `ρ_r` in the coordinates `z` are, on tangent frames of `Y` at the points
of `Y ∖ F_{sr r}`, restrictions of functions of `(r, y)` semialgebraic over `kp`. -/
def ZCoeffsC (kp : Set ℝ) (sr : ℝ → ℂ) (J : Set ℝ) {q : ℕ} (ρ : ℝ → Form q 𝔇.N) : Prop :=
  ∃ a : (Fin q → Fin (𝔇.q + 1) ⊕ Fin (𝔇.q + 1)) → ℝ → (Fin 𝔇.N → ℂ) → ℂ,
    (∀ sel, SA kp fun p : ℝ × (Fin 𝔇.N → ℂ) => a sel p.1 p.2) ∧
    ∀ r ∈ J, ∀ y ∈ YF 𝔇 (sr r), ∀ w : Fin q → Fin 𝔇.N → ℂ, (∀ j, TanP 𝔇.eqs y (w j)) →
      ρ r y w = zForm 𝔇 (fun sel => a sel r y) w

end FormTransport

end SemialgMoments.ArithVar.VarN
