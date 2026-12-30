module

public import SemialgMoments.Families.CHSub
public import SemialgMoments.Families.CHBridge

/-!
# Face-adapted relative homology of the fibres

The faces `{z_j = 0}`, `{z_j = 1}` of the fibre `F_s` span the subcomplex of face-adapted chains
(`PF`: each cube in a single face).

* **`fgRelF`**: the homology of `F_s` relative to the face-adapted chains is finitely generated
  in every degree (Mayer–Vietoris over the faces, all of whose intersections are semialgebraic).
* **`Φ_relCycK`**, **`bridge_relK`**: face-adapted relative cycles restrict to relative cycles, and
  a relative boundary gives a concrete relation `cl Z = ∂ e + d + δ` with `d` face-adapted.
-/

@[expose] public section
noncomputable section

open Set unitInterval
open scoped Classical
open OAI.NumberTheory.Transcendence.Geo OAI.NumberTheory.Transcendence.Geo.SA
open OAI.NumberTheory.Transcendence.Betti

namespace SemialgMoments.ArithVar.VarN.RayTop

open CubeDatum CubHom

local notation "Uℝ" => (Set.univ : Set ℝ)

variable (𝔇 : CubeDatum) (s : ℂ)

instance instSASpaceF : SASpace Uℝ ↥(𝔇.F s) := SASpace.subtype (sa_memF 𝔇 s)

/-- Semialgebraic subsets of the fibre. -/
def SAsub (A : Set ↥(𝔇.F s)) : Prop := SA Uℝ fun x : ↥(𝔇.F s) => x ∈ A

theorem mvFinite_of_SAsub {A : Set ↥(𝔇.F s)} (hA : SAsub 𝔇 s A) : MVFinite ↥A := by
  haveI : SATopology := SATopology.assembled
  haveI : SASpace Uℝ ↥A := SASpace.subtype hA
  exact SASpace.mvFinite Uℝ _

/-- Cubes in one of the sets of a list. -/
def PL (L : List (Set ↥(𝔇.F s))) : ∀ q : ℕ, Cu q ↥(𝔇.F s) → Prop :=
  fun q c => ∃ A ∈ L, InP A q c

theorem faceClosed_PL (L : List (Set ↥(𝔇.F s))) : FaceClosed (PL 𝔇 s L) :=
  fun q c i ε ⟨A, hA, hc⟩ => ⟨A, hA, faceClosed_InP A q c i ε hc⟩

theorem PL_nil : PL 𝔇 s [] = fun _ _ => False := by
  funext q c; simp [PL]

theorem PL_cons (A : Set ↥(𝔇.F s)) (L : List (Set ↥(𝔇.F s))) :
    PL 𝔇 s (A :: L) = fun q c => InP A q c ∨ PL 𝔇 s L q c := by
  funext q c; simp [PL]

theorem PL_inter (A : Set ↥(𝔇.F s)) (L : List (Set ↥(𝔇.F s))) :
    (fun q c => InP A q c ∧ PL 𝔇 s L q c) = PL 𝔇 s (L.map (A ∩ ·)) := by
  funext q c
  apply propext
  constructor
  · rintro ⟨hA, B, hB, hc⟩
    exact ⟨A ∩ B, List.mem_map_of_mem hB, fun x => ⟨hA x, hc x⟩⟩
  · rintro ⟨C, hC, hc⟩
    obtain ⟨B, hB, rfl⟩ := List.mem_map.1 hC
    exact ⟨fun x => (hc x).1, B, hB, fun x => (hc x).2⟩

/-- **Finite generation for unions of semialgebraic subsets.** -/
theorem fgK_list (n : ℕ) : ∀ L : List (Set ↥(𝔇.F s)), (∀ A ∈ L, SAsub 𝔇 s A) →
    FGK (PL 𝔇 s L) n := by
  induction n with
  | zero =>
    intro L hL
    induction L with
    | nil => rw [PL_nil]; exact fgK_false 0
    | cons A L ih =>
      rw [PL_cons]
      exact fgK_or_zero (fgK_of_fg A (fg_of_mvFinite (mvFinite_of_SAsub 𝔇 s (hL A (by simp))) 0))
        (ih fun B hB => hL B (List.mem_cons_of_mem _ hB))
  | succ n ihn =>
    intro L hL
    induction L with
    | nil => rw [PL_nil]; exact fgK_false _
    | cons A L ih =>
      have hA := hL A (by simp)
      have hL' : ∀ B ∈ L, SAsub 𝔇 s B := fun B hB => hL B (List.mem_cons_of_mem _ hB)
      rw [PL_cons]
      refine fgK_or_succ (faceClosed_InP A) (faceClosed_PL 𝔇 s L)
        (fgK_of_fg A (fg_of_mvFinite (mvFinite_of_SAsub 𝔇 s hA) _)) (ih hL') ?_
      rw [PL_inter]
      refine ihn _ fun C hC => ?_
      obtain ⟨B, hB, rfl⟩ := List.mem_map.1 hC
      have h1 := hA
      have h2 := hL' B hB
      unfold SAsub at h1 h2 ⊢
      simp only [Set.mem_inter_iff]
      exact SA.and h1 h2

/-! ## The faces -/

/-- The value of a face. -/
def fv (b : Bool) : ℂ := if b then 1 else 0

theorem fv_cases (b : Bool) : fv b = 0 ∨ fv b = 1 := by cases b <;> simp [fv]

/-- The face `z_j = b` of the fibre. -/
def FA (j : Fin (𝔇.q + 1) × Bool) : Set ↥(𝔇.F s) := {x | 𝔇.z x.1 j.1 = fv j.2}

theorem sa_FA (j : Fin (𝔇.q + 1) × Bool) : SAsub 𝔇 s (FA 𝔇 s j) := by
  have h : SA Uℝ fun y : Fin 𝔇.N → ℂ => 𝔇.z y j.1 = fv j.2 := by
    simp only [CubeDatum.z]
    cases j.2 <;> simp only [fv] <;> sadef
  exact h.comp SA.self.val

/-- The list of faces. -/
def faceList : List (Set ↥(𝔇.F s)) :=
  (Finset.univ : Finset (Fin (𝔇.q + 1) × Bool)).toList.map (FA 𝔇 s)

/-- Face-adapted cubes. -/
def PF : ∀ q : ℕ, Cu q ↥(𝔇.F s) → Prop := PL 𝔇 s (faceList 𝔇 s)

theorem PF_iff {q : ℕ} {c : Cu q ↥(𝔇.F s)} :
    PF 𝔇 s q c ↔ ∃ j : Fin (𝔇.q + 1) × Bool, ∀ x, 𝔇.z (c x).1 j.1 = fv j.2 := by
  constructor
  · rintro ⟨A, hA, hc⟩
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hA
    exact ⟨j, hc⟩
  · rintro ⟨j, hj⟩
    exact ⟨FA 𝔇 s j, List.mem_map_of_mem (Finset.mem_toList.2 (Finset.mem_univ j)), hj⟩

/-- **Finite generation of face-adapted relative homology of the fibres.** -/
theorem fgRelF (q : ℕ) : FGRelK (PF 𝔇 s) q := by
  cases q with
  | zero => exact fgRelK_zero (fg_of_mvFinite (mvFinite_F 𝔇 s) 0)
  | succ n =>
    refine fgRelK_of_fg (fg_of_mvFinite (mvFinite_F 𝔇 s) (n + 1)) (fgK_list 𝔇 s n _ ?_)
    intro A hA
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hA
    exact sa_FA 𝔇 s j

/-! ## Bridge -/

variable {𝔇 s} {q : ℕ}

theorem PF_resCu {c : Cub q 𝔇.N} (hg : GoodC 𝔇 s c) (hf : InFace 𝔇 c) : PF 𝔇 s q (resCu c hg) := by
  obtain ⟨j, ε, hε, hc⟩ := hf
  refine (PF_iff 𝔇 s).2 ⟨(j, decide (ε = 1)), fun x => ?_⟩
  have : 𝔇.z ((resCu c hg) x).1 j = ε := hc _ (coeI_mem_cube x)
  rcases hε with rfl | rfl <;> simpa [fv] using this

theorem Φ_relCycK {p : ℕ} {Z : Chain (p + 1) 𝔇.N} (hZ : AllGoodC 𝔇 s Z)
    (hb : ∀ c ∈ (bdry Z).support, GoodC 𝔇 s c ∧ InFace 𝔇 c) :
    Φ 𝔇 s Z ∈ relCycK (PF 𝔇 s) (p + 1) := by
  show bd (Φ 𝔇 s Z) ∈ subC (PF 𝔇 s) p ⊔ Dg p ↥(𝔇.F s)
  rw [← Φ_bdry hZ, sum_single_support (bdry Z) (Φ 𝔇 s)]
  refine Submodule.mem_sup_left (Submodule.sum_mem _ fun c hc => ?_)
  rw [Φ_single, resQ, dite_eq_left (hb c hc).1]
  exact Submodule.smul_mem _ _ (single_mem_subC (PF_resCu (hb c hc).1 (hb c hc).2) 1)

theorem mem_D_of {y : Fin 𝔇.N → ℂ} (hy : y ∈ 𝔇.F s) {j : Fin (𝔇.q + 1)} {b : Bool}
    (h : 𝔇.z y j = fv b) : y ∈ 𝔇.D ∩ 𝔇.F s :=
  ⟨⟨hy.1, j, by rw [h]; exact fv_cases b⟩, hy⟩

/-- **From a face-adapted relative boundary to a concrete relation.** -/
theorem bridge_relK {Z : Chain q 𝔇.N} (hZ : AllGoodC 𝔇 s Z)
    (h : Φ 𝔇 s Z ∈ relBndK (PF 𝔇 s) q) :
    ∃ (e : Chain (q + 1) 𝔇.N) (d δ : Chain q 𝔇.N), cl Z = bdry e + d + δ ∧
      (∀ c ∈ e.support, Continuous c ∧ ∀ x, c x ∈ 𝔇.F s) ∧
      (∀ c ∈ d.support, Continuous c ∧ (∀ x, c x ∈ 𝔇.D ∩ 𝔇.F s) ∧
        ∃ j : Fin (𝔇.q + 1), ∃ b : Bool, ∀ x, 𝔇.z (c x) j = fv b) ∧
      (∀ c ∈ δ.support, Continuous c ∧ (∀ x, c x ∈ 𝔇.F s) ∧ Degen c) := by
  obtain ⟨β, hβ, d', hd', hab⟩ := Submodule.mem_sup.1 h
  obtain ⟨_, ⟨e, rfl⟩, δ, hδ, rfl⟩ := Submodule.mem_sup.1 hβ
  refine ⟨Ext e, Ext d', Ext δ, ?_, ?_, ?_, ?_⟩
  · rw [← Ext_Φ hZ, ← hab, map_add, map_add, Ext_bd]; abel
  · intro c hc
    obtain ⟨c', -, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hc)
    exact ⟨continuous_extCu c', extCu_mem c'⟩
  · intro c hc
    obtain ⟨c', hc', rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hc)
    obtain ⟨j, hj⟩ := (PF_iff 𝔇 s).1 (mem_subC.1 hd' c' hc')
    exact ⟨continuous_extCu c', fun x => mem_D_of (extCu_mem c' x) (hj _), j.1, j.2,
      fun x => hj _⟩
  · intro c hc
    obtain ⟨c', hc', rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hc)
    obtain ⟨j, hj⟩ := mem_Dg_iff.1 hδ c' hc'
    refine ⟨continuous_extCu c', extCu_mem c', j, fun x t => ?_⟩
    simp only [extCu]
    have : clampI (Function.update x j t) =
        Function.update (clampI x) j (clampI (fun _ => t) j) := by
      funext i
      by_cases hi : i = j
      · subst hi; simp [clampI]
      · simp [clampI, hi]
    rw [this, hj]

end SemialgMoments.ArithVar.VarN.RayTop
