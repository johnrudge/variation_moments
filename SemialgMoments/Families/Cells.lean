module

public import SemialgMoments.Families.CellN

/-!
# Cylindrical cells

`IsCell n d C`: `C ⊆ ℝⁿ` is a cylindrical cell of dimension `d`. It is built from the point `ℝ⁰`
by graphs of continuous semialgebraic functions and by bands between such functions (or `±∞`).

* `IsCell.sa`, `IsCell.nonempty`, `IsCell.isPreconnected`: cells are semialgebraic, nonempty and
  connected.
* `IsCell.isOpen`: a cell of full dimension is open.
* `IsCell.model`: a cell of dimension `d` is semialgebraically homeomorphic to a cell of full
  dimension in `ℝᵈ`.
-/

@[expose] public section
noncomputable section

open Set Topology

namespace SemialgMoments.Families.OMin

open OAI.NumberTheory.Transcendence.Geo

local notation "U" => (Set.univ : Set ℝ)

theorem sa_snoc {X : Type*} [SACoord X] [SAObject U X] {n : ℕ} {g : X → (Fin n → ℝ)}
    {t : X → ℝ} (hg : SA U g) (ht : SA U t) :
    SA U fun x => (Fin.snoc (g x) (t x) : Fin (n + 1) → ℝ) := by
  refine SA.of_iff (fun x w => Fin.init w = g x ∧ w (Fin.last n) = t x) (by sadef) fun x w => ?_
  constructor
  · rintro rfl; simp
  · rintro ⟨h1, h2⟩; rw [← h1, ← h2]; exact Fin.snoc_init_self w

/-- The graph of `h` over `C`. -/
def graphSet {n : ℕ} (C : Set (Fin n → ℝ)) (h : (Fin n → ℝ) → ℝ) : Set (Fin (n + 1) → ℝ) :=
  {z | Fin.init z ∈ C ∧ z (Fin.last n) = h (Fin.init z)}

/-- The band over `C` between `lo` and `hi` (`none` meaning `∓∞`). -/
def bandSet {n : ℕ} (C : Set (Fin n → ℝ)) (lo hi : Option ((Fin n → ℝ) → ℝ)) :
    Set (Fin (n + 1) → ℝ) :=
  {z | Fin.init z ∈ C ∧ (∀ l ∈ lo, l (Fin.init z) < z (Fin.last n)) ∧
    (∀ h ∈ hi, z (Fin.last n) < h (Fin.init z))}

/-- An admissible bound: semialgebraic and continuous on `C`. -/
def Bd {n : ℕ} (C : Set (Fin n → ℝ)) (lo : Option ((Fin n → ℝ) → ℝ)) : Prop :=
  ∀ l ∈ lo, SA U l ∧ ContinuousOn l C

/-- Cylindrical cells. -/
inductive IsCell : (n : ℕ) → ℕ → Set (Fin n → ℝ) → Prop
  | pt : IsCell 0 0 univ
  | graph {n d : ℕ} {C : Set (Fin n → ℝ)} (h : (Fin n → ℝ) → ℝ) :
      IsCell n d C → SA U h → ContinuousOn h C → IsCell (n + 1) d (graphSet C h)
  | band {n d : ℕ} {C : Set (Fin n → ℝ)} (lo hi : Option ((Fin n → ℝ) → ℝ)) :
      IsCell n d C → Bd C lo → Bd C hi → (∀ l ∈ lo, ∀ h ∈ hi, ∀ x ∈ C, l x < h x) →
      IsCell (n + 1) (d + 1) (bandSet C lo hi)

theorem sa_graphSet {n : ℕ} {C : Set (Fin n → ℝ)} {h : (Fin n → ℝ) → ℝ}
    (hC : SA U fun x => x ∈ C) (hh : SA U h) : SA U fun z => z ∈ graphSet C h := by
  simp only [graphSet, mem_ofPred_eq]; sadef

theorem sa_bandSet {n : ℕ} {C : Set (Fin n → ℝ)} {lo hi : Option ((Fin n → ℝ) → ℝ)}
    (hC : SA U fun x => x ∈ C) (hlo : Bd C lo) (hhi : Bd C hi) :
    SA U fun z => z ∈ bandSet C lo hi := by
  cases lo with
  | none =>
    cases hi with
    | none => simp only [bandSet, mem_ofPred_eq, Option.mem_def, reduceCtorEq, false_imp_iff,
        implies_true, and_true]; sadef
    | some h =>
      have := (hhi h rfl).1
      simp only [bandSet, mem_ofPred_eq, Option.mem_def, reduceCtorEq, false_imp_iff,
        implies_true, true_and, Option.some.injEq, forall_eq']; sadef
  | some l =>
    have := (hlo l rfl).1
    cases hi with
    | none => simp only [bandSet, mem_ofPred_eq, Option.mem_def, reduceCtorEq, false_imp_iff,
        implies_true, and_true, Option.some.injEq, forall_eq']; sadef
    | some h =>
      have := (hhi h rfl).1
      simp only [bandSet, mem_ofPred_eq, Option.mem_def, Option.some.injEq, forall_eq']; sadef

theorem IsCell.sa {n d : ℕ} {C : Set (Fin n → ℝ)} (hC : IsCell n d C) :
    SA U fun x => x ∈ C := by
  induction hC with
  | pt => exact SA.const_univ
  | graph h _ hs _ ih => exact sa_graphSet ih hs
  | band lo hi _ hlo hhi _ ih => exact sa_bandSet ih hlo hhi

theorem IsCell.le {n d : ℕ} {C : Set (Fin n → ℝ)} (hC : IsCell n d C) : d ≤ n := by
  induction hC with
  | pt => exact le_rfl
  | graph _ _ _ _ ih => omega
  | band _ _ _ _ _ _ ih => omega

/-- A point strictly between the bounds. -/
def mid {n : ℕ} (lo hi : Option ((Fin n → ℝ) → ℝ)) (x : Fin n → ℝ) : ℝ :=
  match lo, hi with
  | none, none => 0
  | some l, none => l x + 1
  | none, some h => h x - 1
  | some l, some h => (l x + h x) / 2

theorem mid_mem {n : ℕ} {lo hi : Option ((Fin n → ℝ) → ℝ)} {x : Fin n → ℝ}
    (hlt : ∀ l ∈ lo, ∀ h ∈ hi, l x < h x) :
    (∀ l ∈ lo, l x < mid lo hi x) ∧ (∀ h ∈ hi, mid lo hi x < h x) := by
  cases lo with
  | none =>
    cases hi with
    | none => simp [mid]
    | some h => simp [mid]
  | some l =>
    cases hi with
    | none => simp [mid]
    | some h =>
      have := hlt l rfl h rfl
      simp only [mid, Option.mem_def, Option.some.injEq, forall_eq']
      constructor <;> linarith

theorem IsCell.nonempty {n d : ℕ} {C : Set (Fin n → ℝ)} (hC : IsCell n d C) : C.Nonempty := by
  induction hC with
  | pt => exact univ_nonempty
  | graph h _ _ _ ih =>
    obtain ⟨x, hx⟩ := ih
    exact ⟨Fin.snoc x (h x), by simp [graphSet, hx]⟩
  | band lo hi _ _ _ hlt ih =>
    obtain ⟨x, hx⟩ := ih
    have hm := mid_mem (lo := lo) (hi := hi) fun l hl h hh => hlt l hl h hh x hx
    exact ⟨Fin.snoc x (mid lo hi x), by simpa [bandSet, hx] using hm⟩

/-! ## Connectedness -/

theorem graphSet_eq_image {n : ℕ} (C : Set (Fin n → ℝ)) (h : (Fin n → ℝ) → ℝ) :
    graphSet C h = (fun x => (Fin.snoc x (h x) : Fin (n + 1) → ℝ)) '' C := by
  ext z
  constructor
  · rintro ⟨hz, he⟩
    refine ⟨Fin.init z, hz, ?_⟩
    show Fin.snoc (Fin.init z) (h (Fin.init z)) = z
    rw [← he]; exact Fin.snoc_init_self z
  · rintro ⟨x, hx, rfl⟩
    simp [graphSet, hx]

/-- The band as the image of `C × T` under `(x, t) ↦ (x, F x t)`. -/
theorem bandSet_eq_image {n : ℕ} {C : Set (Fin n → ℝ)} {lo hi : Option ((Fin n → ℝ) → ℝ)}
    (T : Set ℝ) (F : (Fin n → ℝ) → ℝ → ℝ)
    (hF : ∀ x ∈ C, ∀ y, ((∀ l ∈ lo, l x < y) ∧ (∀ h ∈ hi, y < h x)) ↔ ∃ t ∈ T, F x t = y) :
    bandSet C lo hi =
      (fun p : (Fin n → ℝ) × ℝ => (Fin.snoc p.1 (F p.1 p.2) : Fin (n + 1) → ℝ)) '' (C ×ˢ T) := by
  ext z
  constructor
  · rintro ⟨hz, hb⟩
    obtain ⟨t, ht, he⟩ := (hF _ hz _).1 hb
    refine ⟨(Fin.init z, t), ⟨hz, ht⟩, ?_⟩
    simp only [he]; exact Fin.snoc_init_self z
  · rintro ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩
    have := (hF x hx (F x t)).2 ⟨t, ht, rfl⟩
    simpa [bandSet, hx] using this

theorem IsCell.isPreconnected {n d : ℕ} {C : Set (Fin n → ℝ)} (hC : IsCell n d C) :
    IsPreconnected C := by
  induction hC with
  | pt => exact isPreconnected_univ
  | graph h _ _ hc ih =>
    rw [graphSet_eq_image]
    exact ih.image _ (continuousOn_id.finSnoc (X := fun _ => ℝ) hc)
  | @band n d C lo hi _ hlo hhi hlt ih =>
    have key : ∀ (T : Set ℝ) (F : (Fin n → ℝ) → ℝ → ℝ), IsPreconnected T →
        ContinuousOn (fun p : (Fin n → ℝ) × ℝ => F p.1 p.2) (C ×ˢ T) →
        (∀ x ∈ C, ∀ y, ((∀ l ∈ lo, l x < y) ∧ (∀ h ∈ hi, y < h x)) ↔ ∃ t ∈ T, F x t = y) →
        IsPreconnected (bandSet C lo hi) := fun T F hT hFc hF => by
      rw [bandSet_eq_image T F hF]
      exact (ih.prod hT).image _ (continuousOn_fst.finSnoc (X := fun _ => ℝ) hFc)
    cases lo with
    | none =>
      cases hi with
      | none =>
        refine key univ (fun _ t => t) isPreconnected_univ continuousOn_snd fun x _ y => ?_
        simp
      | some h =>
        have hhc := (hhi h rfl).2
        refine key (Ioi 0) (fun x t => h x - t) isPreconnected_Ioi
          ((hhc.comp continuousOn_fst fun p hp => hp.1).sub continuousOn_snd) fun x _ y => ?_
        simp only [Option.mem_def, reduceCtorEq, false_imp_iff, implies_true, true_and,
          Option.some.injEq, forall_eq', mem_Ioi]
        exact ⟨fun hy => ⟨h x - y, by linarith, by ring⟩, fun ⟨t, ht, he⟩ => by linarith⟩
    | some l =>
      have hlc := (hlo l rfl).2
      cases hi with
      | none =>
        refine key (Ioi 0) (fun x t => l x + t) isPreconnected_Ioi
          ((hlc.comp continuousOn_fst fun p hp => hp.1).add continuousOn_snd) fun x _ y => ?_
        simp only [Option.mem_def, reduceCtorEq, false_imp_iff, implies_true, and_true,
          Option.some.injEq, forall_eq', mem_Ioi]
        exact ⟨fun hy => ⟨y - l x, by linarith, by ring⟩, fun ⟨t, ht, he⟩ => by linarith⟩
      | some h =>
        have hhc := (hhi h rfl).2
        have hl' := hlc.comp continuousOn_fst fun p (hp : p ∈ C ×ˢ Ioo (0 : ℝ) 1) => hp.1
        have hh' := hhc.comp continuousOn_fst fun p (hp : p ∈ C ×ˢ Ioo (0 : ℝ) 1) => hp.1
        refine key (Ioo 0 1) (fun x t => l x + t * (h x - l x)) isPreconnected_Ioo
          (hl'.add (continuousOn_snd.mul (hh'.sub hl'))) fun x hx y => ?_
        have hlh := hlt l rfl h rfl x hx
        simp only [Option.mem_def, Option.some.injEq, forall_eq', mem_Ioo]
        constructor
        · rintro ⟨h1, h2⟩
          refine ⟨(y - l x) / (h x - l x), ⟨div_pos (by linarith) (by linarith),
            (div_lt_one (by linarith)).2 (by linarith)⟩, ?_⟩
          rw [div_mul_cancel₀ _ (by linarith : h x - l x ≠ 0)]; ring
        · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
          constructor
          · nlinarith
          · nlinarith

/-! ## Openness -/

theorem isOpen_init_preimage {n : ℕ} {C : Set (Fin n → ℝ)} (hC : IsOpen C) :
    IsOpen {z : Fin (n + 1) → ℝ | Fin.init z ∈ C} :=
  hC.preimage continuous_id.finInit

theorem isOpen_lower {n : ℕ} {C : Set (Fin n → ℝ)} (hC : IsOpen C) {l : (Fin n → ℝ) → ℝ}
    (hl : ContinuousOn l C) :
    IsOpen {z : Fin (n + 1) → ℝ | Fin.init z ∈ C ∧ l (Fin.init z) < z (Fin.last n)} := by
  have hc : ContinuousOn (fun z : Fin (n + 1) → ℝ => z (Fin.last n) - l (Fin.init z))
      {z | Fin.init z ∈ C} :=
    (continuous_apply _).continuousOn.sub
      (hl.comp continuous_id.finInit.continuousOn fun z hz => hz)
  have := hc.isOpen_inter_preimage (isOpen_init_preimage hC) isOpen_Ioi (t := Ioi 0)
  convert this using 1
  ext z; simp [sub_pos]

theorem isOpen_upper {n : ℕ} {C : Set (Fin n → ℝ)} (hC : IsOpen C) {h : (Fin n → ℝ) → ℝ}
    (hh : ContinuousOn h C) :
    IsOpen {z : Fin (n + 1) → ℝ | Fin.init z ∈ C ∧ z (Fin.last n) < h (Fin.init z)} := by
  have h1 : ContinuousOn (fun z : Fin (n + 1) → ℝ => h (Fin.init z)) {z | Fin.init z ∈ C} :=
    hh.comp (continuous_id.finInit.continuousOn) fun z hz => hz
  have hc : ContinuousOn (fun z : Fin (n + 1) → ℝ => h (Fin.init z) - z (Fin.last n))
      {z | Fin.init z ∈ C} := h1.sub (continuous_apply _).continuousOn
  have := hc.isOpen_inter_preimage (isOpen_init_preimage hC) isOpen_Ioi (t := Ioi 0)
  convert this using 1
  ext z; simp [sub_pos]

theorem isOpen_bandSet {n : ℕ} {C : Set (Fin n → ℝ)} (hC : IsOpen C)
    {lo hi : Option ((Fin n → ℝ) → ℝ)} (hlo : Bd C lo) (hhi : Bd C hi) :
    IsOpen (bandSet C lo hi) := by
  cases lo with
  | none =>
    cases hi with
    | none =>
      convert isOpen_init_preimage hC using 1
      ext z; simp [bandSet]
    | some h =>
      convert isOpen_upper hC (hhi h rfl).2 using 1
      ext z; simp [bandSet]
  | some l =>
    cases hi with
    | none =>
      convert isOpen_lower hC (hlo l rfl).2 using 1
      ext z; simp [bandSet]
    | some h =>
      convert (isOpen_lower hC (hlo l rfl).2).inter (isOpen_upper hC (hhi h rfl).2) using 1
      ext z; simp only [bandSet, Option.mem_def, Option.some.injEq, forall_eq', mem_ofPred_eq,
        mem_inter_iff]; tauto

theorem IsCell.isOpen_aux {n d : ℕ} {C : Set (Fin n → ℝ)} (hC : IsCell n d C) :
    d = n → IsOpen C := by
  induction hC with
  | pt => intro; exact isOpen_univ
  | graph _ hC' _ _ _ => intro he; have := hC'.le; omega
  | band lo hi _ hlo hhi _ ih =>
    intro he
    exact isOpen_bandSet (ih (by omega)) hlo hhi

theorem IsCell.isOpen {n : ℕ} {C : Set (Fin n → ℝ)} (hC : IsCell n n C) : IsOpen C :=
  hC.isOpen_aux rfl

/-! ## Models -/

/-- **A `d`-dimensional cell is semialgebraically homeomorphic to an open cell in `ℝᵈ`.** -/
theorem IsCell.model {n d : ℕ} {C : Set (Fin n → ℝ)} (hC : IsCell n d C) :
    ∃ (φ : (Fin n → ℝ) → (Fin d → ℝ)) (ψ : (Fin d → ℝ) → (Fin n → ℝ)),
      SA U φ ∧ SA U ψ ∧ ContinuousOn φ C ∧ ContinuousOn ψ (φ '' C) ∧
      (∀ x ∈ C, ψ (φ x) = x) ∧ IsCell d d (φ '' C) := by
  induction hC with
  | pt =>
    refine ⟨id, id, SA.self, SA.self, continuousOn_id, continuousOn_id, fun _ _ => rfl, ?_⟩
    rw [image_id]; exact IsCell.pt
  | @graph n d C h hC hs hc ih =>
    obtain ⟨φ, ψ, hφ, hψ, hφc, hψc, hψφ, hcell⟩ := ih
    have himg : (φ ∘ Fin.init) '' graphSet C h = φ '' C := by
      rw [image_comp]
      congr 1
      ext x
      constructor
      · rintro ⟨z, hz, rfl⟩; exact hz.1
      · intro hx; exact ⟨Fin.snoc x (h x), by simp [graphSet, hx], by simp⟩
    refine ⟨φ ∘ Fin.init, fun w => Fin.snoc (ψ w) (h (ψ w)), hφ.comp (by sadef),
      sa_snoc hψ (hs.comp hψ), ?_, ?_, ?_, ?_⟩
    · exact hφc.comp continuous_id.finInit.continuousOn fun z hz => hz.1
    · rw [himg]
      have hmaps : MapsTo ψ (φ '' C) C := by
        rintro _ ⟨x, hx, rfl⟩; rw [hψφ x hx]; exact hx
      exact hψc.finSnoc (X := fun _ => ℝ) (hc.comp hψc hmaps)
    · intro z hz
      simp only [Function.comp_apply, hψφ _ hz.1]
      rw [← hz.2]; exact Fin.snoc_init_self z
    · rw [himg]; exact hcell
  | @band n d C lo hi hC hlo hhi hlt ih =>
    obtain ⟨φ, ψ, hφ, hψ, hφc, hψc, hψφ, hcell⟩ := ih
    have hmaps : MapsTo ψ (φ '' C) C := by
      rintro _ ⟨x, hx, rfl⟩; rw [hψφ x hx]; exact hx
    set φ' : (Fin (n + 1) → ℝ) → (Fin (d + 1) → ℝ) :=
      fun z => Fin.snoc (φ (Fin.init z)) (z (Fin.last n))
    set ψ' : (Fin (d + 1) → ℝ) → (Fin (n + 1) → ℝ) :=
      fun w => Fin.snoc (ψ (Fin.init w)) (w (Fin.last d))
    have himg : φ' '' bandSet C lo hi =
        bandSet (φ '' C) (lo.map (· ∘ ψ)) (hi.map (· ∘ ψ)) := by
      ext w
      constructor
      · rintro ⟨z, ⟨hz, hl, hh⟩, rfl⟩
        refine ⟨by simp [φ']; exact mem_image_of_mem φ hz, ?_, ?_⟩
        · intro l' hl'
          obtain ⟨l, hl0, rfl⟩ := Option.mem_map.1 hl'
          simpa [φ', hψφ _ hz] using hl l hl0
        · intro h' hh'
          obtain ⟨h, hh0, rfl⟩ := Option.mem_map.1 hh'
          simpa [φ', hψφ _ hz] using hh h hh0
      · rintro ⟨⟨x, hx, hxw⟩, hl, hh⟩
        refine ⟨Fin.snoc x (w (Fin.last d)), ⟨by simpa using hx, fun l hl0 => ?_,
          fun h hh0 => ?_⟩, ?_⟩
        · have := hl (l ∘ ψ) (Option.mem_map_of_mem _ hl0)
          simpa [← hxw, hψφ x hx] using this
        · have := hh (h ∘ ψ) (Option.mem_map_of_mem _ hh0)
          simpa [← hxw, hψφ x hx] using this
        · simp only [φ', Fin.init_snoc, Fin.snoc_last, hxw]; exact Fin.snoc_init_self w
    refine ⟨φ', ψ', sa_snoc (hφ.comp (by sadef)) (by sadef),
      sa_snoc (hψ.comp (by sadef)) (by sadef), ?_, ?_, ?_, ?_⟩
    · exact (hφc.comp continuous_id.finInit.continuousOn fun z hz => hz.1).finSnoc (X := fun _ => ℝ)
        (continuous_apply _).continuousOn
    · rw [himg]
      exact (hψc.comp continuous_id.finInit.continuousOn fun w hw => hw.1).finSnoc (X := fun _ => ℝ)
        (continuous_apply _).continuousOn
    · intro z hz
      simp only [φ', ψ', Fin.init_snoc, Fin.snoc_last, hψφ _ hz.1]
      exact Fin.snoc_init_self z
    · rw [himg]
      refine IsCell.band _ _ hcell ?_ ?_ ?_
      · intro l' hl'
        obtain ⟨l, hl0, rfl⟩ := Option.mem_map.1 hl'
        exact ⟨(hlo l hl0).1.comp hψ, (hlo l hl0).2.comp hψc hmaps⟩
      · intro h' hh'
        obtain ⟨h, hh0, rfl⟩ := Option.mem_map.1 hh'
        exact ⟨(hhi h hh0).1.comp hψ, (hhi h hh0).2.comp hψc hmaps⟩
      · intro l' hl' h' hh' w hw
        obtain ⟨l, hl0, rfl⟩ := Option.mem_map.1 hl'
        obtain ⟨h, hh0, rfl⟩ := Option.mem_map.1 hh'
        exact hlt l hl0 h hh0 _ (hmaps hw)

end SemialgMoments.Families.OMin
