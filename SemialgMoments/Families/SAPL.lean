module

public import SemialgMoments.Families.SANull

/-!
# Semialgebraic maps on domains, and piecewise linear maps

Stage S1 of the semialgebraic trivialisation.

* `SAOn D f`: the graph of `f` over `D` is semialgebraic. Rules: `SAOn.comp`, `SAOn.inv`,
  `SAOn.biUnion`, `SAOn.congr`.
-/

@[expose] public section
noncomputable section

open Set Topology

namespace SemialgMoments.Families.OMin

open OAI.NumberTheory.Transcendence.Geo

local notation "U" => (Set.univ : Set ℝ)

variable {X Y Z : Type} [SACoord X] [SACoord Y] [SACoord Z] [SAObject U X] [SAObject U Y]
  [SAObject U Z]

/-- The graph of `f` over `D` is semialgebraic. -/
def SAOn (D : Set X) (f : X → Y) : Prop := SA U fun p : X × Y => p.1 ∈ D ∧ f p.1 = p.2

theorem SAOn.dom {D : Set X} {f : X → Y} (h : SAOn D f) : SA U fun x => x ∈ D := by
  have : (fun x => x ∈ D) = fun x => ∃ y, x ∈ D ∧ f x = y := by
    funext x; exact propext ⟨fun hx => ⟨f x, hx, rfl⟩, fun ⟨_, hx, _⟩ => hx⟩
  rw [this]; unfold SAOn at h; sadef

theorem SA.saOn {f : X → Y} (hf : SA U f) {D : Set X} (hD : SA U fun x => x ∈ D) : SAOn D f := by
  unfold SAOn; sadef

theorem SAOn.congr {D : Set X} {f g : X → Y} (h : SAOn D f) (he : EqOn f g D) : SAOn D g := by
  have : (fun p : X × Y => p.1 ∈ D ∧ g p.1 = p.2) = fun p => p.1 ∈ D ∧ f p.1 = p.2 := by
    funext p; exact propext ⟨fun ⟨h1, h2⟩ => ⟨h1, (he h1).trans h2⟩,
      fun ⟨h1, h2⟩ => ⟨h1, (he h1).symm.trans h2⟩⟩
  unfold SAOn; rw [this]; exact h

theorem SAOn.mono {D D' : Set X} {f : X → Y} (h : SAOn D f) (hD' : SA U fun x => x ∈ D')
    (hsub : D' ⊆ D) : SAOn D' f := by
  have : (fun p : X × Y => p.1 ∈ D' ∧ f p.1 = p.2) = fun p => p.1 ∈ D' ∧ (p.1 ∈ D ∧ f p.1 = p.2) := by
    funext p; exact propext ⟨fun ⟨h1, h2⟩ => ⟨h1, hsub h1, h2⟩, fun ⟨h1, _, h2⟩ => ⟨h1, h2⟩⟩
  unfold SAOn at h ⊢; rw [this]; sadef

theorem SAOn.comp {D : Set X} {D' : Set Y} {f : X → Y} {g : Y → Z} (hf : SAOn D f)
    (hg : SAOn D' g) (hmaps : MapsTo f D D') : SAOn D (g ∘ f) := by
  have : (fun p : X × Z => p.1 ∈ D ∧ (g ∘ f) p.1 = p.2) =
      fun p => ∃ y, (p.1 ∈ D ∧ f p.1 = y) ∧ (y ∈ D' ∧ g y = p.2) := by
    funext p
    exact propext ⟨fun ⟨h1, h2⟩ => ⟨f p.1, ⟨h1, rfl⟩, hmaps h1, h2⟩,
      fun ⟨y, ⟨h1, h2⟩, _, h3⟩ => ⟨h1, by rw [Function.comp, h2]; exact h3⟩⟩
  unfold SAOn at hf hg ⊢; rw [this]; sadef

theorem SAOn.inv [Nonempty X] {D : Set X} {f : X → Y} (hf : SAOn D f) (hi : InjOn f D) :
    SAOn (f '' D) (Function.invFunOn f D) := by
  have : (fun p : Y × X => p.1 ∈ f '' D ∧ Function.invFunOn f D p.1 = p.2) =
      fun p => p.2 ∈ D ∧ f p.2 = p.1 := by
    funext p
    obtain ⟨y, x⟩ := p
    dsimp only
    apply propext
    constructor
    · rintro ⟨hy, rfl⟩
      exact ⟨Function.invFunOn_mem hy, Function.invFunOn_eq hy⟩
    · rintro ⟨hx, rfl⟩
      exact ⟨mem_image_of_mem f hx, hi.leftInvOn_invFunOn hx⟩
  unfold SAOn at hf ⊢; rw [this]; sadef

theorem SAOn.union {D D' : Set X} {f : X → Y} (h : SAOn D f) (h' : SAOn D' f) :
    SAOn (D ∪ D') f := by
  have : (fun p : X × Y => p.1 ∈ D ∪ D' ∧ f p.1 = p.2) =
      fun p => (p.1 ∈ D ∧ f p.1 = p.2) ∨ (p.1 ∈ D' ∧ f p.1 = p.2) := by
    funext p; simp only [mem_union, or_and_right]
  unfold SAOn at h h' ⊢; rw [this]; sadef

theorem SAOn.biUnion {ι : Type*} (s : Finset ι) {D : ι → Set X} {f : X → Y}
    (h : ∀ i ∈ s, SAOn (D i) f) : SAOn (⋃ i ∈ s, D i) f := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.notMem_empty, iUnion_of_empty, iUnion_empty]
    unfold SAOn
    have : (fun p : X × Y => p.1 ∈ (∅ : Set X) ∧ f p.1 = p.2) = fun _ => False := by
      funext p; simp
    rw [this]; sadef
  | insert i s hi ih =>
    rw [Finset.set_biUnion_insert]
    exact (h i (Finset.mem_insert_self _ _)).union (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- Pairing. -/
theorem SAOn.prodMk {D : Set X} {f : X → Y} {g : X → Z} (hf : SAOn D f) (hg : SAOn D g) :
    SAOn D fun x => (f x, g x) := by
  have : (fun p : X × (Y × Z) => p.1 ∈ D ∧ (f p.1, g p.1) = p.2) =
      fun p => (p.1 ∈ D ∧ f p.1 = p.2.1) ∧ (p.1 ∈ D ∧ g p.1 = p.2.2) := by
    funext p
    obtain ⟨x, y, z⟩ := p
    apply propext
    constructor
    · rintro ⟨h1, he⟩
      simp only [Prod.mk.injEq] at he
      exact ⟨⟨h1, he.1⟩, h1, he.2⟩
    · rintro ⟨⟨h1, e1⟩, -, e2⟩; exact ⟨h1, Prod.ext e1 e2⟩
  unfold SAOn at hf hg ⊢; rw [this]; sadef

end SemialgMoments.Families.OMin
