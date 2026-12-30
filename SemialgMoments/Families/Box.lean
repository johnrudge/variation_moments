module

public import SemialgMoments.Families.CellDecomp

/-!
# Cells are semialgebraic open cubes

**`IsCell.box`**: a cell of dimension `d` is semialgebraically homeomorphic to the open cube
`(0,1)ᵈ`. Each band coordinate is straightened by `str` and `unstr`.
-/

@[expose] public section
noncomputable section

open Set Topology

namespace SemialgMoments.Families.OMin

open OAI.NumberTheory.Transcendence.Geo

local notation "U" => (Set.univ : Set ℝ)

/-- The open unit cube. -/
def cube (d : ℕ) : Set (Fin d → ℝ) := {w | ∀ i, w i ∈ Ioo (0 : ℝ) 1}

variable {X : Type*}

/-- Straightening of a band fibre onto `(0,1)`. -/
def str (lo hi : Option (X → ℝ)) (x : X) (y : ℝ) : ℝ :=
  match lo, hi with
  | none, none => (1 + y / (1 + |y|)) / 2
  | some l, none => (y - l x) / (1 + (y - l x))
  | none, some h => (h x - y) / (1 + (h x - y))
  | some l, some h => (y - l x) / (h x - l x)

/-- Its inverse. -/
def unstr (lo hi : Option (X → ℝ)) (x : X) (u : ℝ) : ℝ :=
  match lo, hi with
  | none, none => (2 * u - 1) / (1 - |2 * u - 1|)
  | some l, none => l x + u / (1 - u)
  | none, some h => h x - u / (1 - u)
  | some l, some h => l x + u * (h x - l x)

/-- The fibre of a band. -/
def fib (lo hi : Option (X → ℝ)) (x : X) : Set ℝ :=
  {y | (∀ l ∈ lo, l x < y) ∧ (∀ h ∈ hi, y < h x)}

theorem abs_div_one_add_lt (y : ℝ) : |y / (1 + |y|)| < 1 := by
  have h : 0 < 1 + |y| := by positivity
  rw [abs_div, abs_of_pos h, div_lt_one h]; linarith

theorem str_props {lo hi : Option (X → ℝ)} {x : X} (hlt : ∀ l ∈ lo, ∀ h ∈ hi, l x < h x) :
    (∀ y ∈ fib lo hi x, str lo hi x y ∈ Ioo (0 : ℝ) 1 ∧ unstr lo hi x (str lo hi x y) = y) ∧
    (∀ u ∈ Ioo (0 : ℝ) 1, unstr lo hi x u ∈ fib lo hi x ∧ str lo hi x (unstr lo hi x u) = u) := by
  cases lo with
  | none =>
    cases hi with
    | none =>
      simp only [fib, str, unstr, Option.mem_def, reduceCtorEq, false_imp_iff, implies_true,
        and_self, ofPred_true, mem_univ, true_and, mem_Ioo]
      constructor
      · intro y _
        have h1 := abs_div_one_add_lt y
        rw [abs_lt] at h1
        refine ⟨⟨by linarith, by linarith⟩, ?_⟩
        have hp : 0 < 1 + |y| := by positivity
        have : 2 * ((1 + y / (1 + |y|)) / 2) - 1 = y / (1 + |y|) := by ring
        rw [this, abs_div, abs_of_pos hp]
        field_simp
        ring
      · rintro u ⟨hu0, hu1⟩
        set v := 2 * u - 1
        have hv : |v| < 1 := by rw [abs_lt]; constructor <;> linarith
        have hp : 0 < 1 - |v| := by linarith
        have habs : |v / (1 - |v|)| = |v| / (1 - |v|) := by rw [abs_div, abs_of_pos hp]
        rw [habs]
        have : 1 + |v| / (1 - |v|) = 1 / (1 - |v|) := by field_simp; ring
        rw [this]
        field_simp
        ring
    | some h =>
      simp only [fib, str, unstr, Option.mem_def, reduceCtorEq, false_imp_iff, implies_true,
        true_and, Option.some.injEq, forall_eq', mem_ofPred_eq, mem_Ioo]
      constructor
      · intro y hy
        have ht : 0 < h x - y := by linarith
        refine ⟨⟨div_pos ht (by linarith), (div_lt_one (by linarith)).2 (by linarith)⟩, ?_⟩
        have : 1 - (h x - y) / (1 + (h x - y)) = 1 / (1 + (h x - y)) := by field_simp; ring
        rw [this]; field_simp; ring
      · rintro u ⟨hu0, hu1⟩
        have h1 : 0 < 1 - u := by linarith
        refine ⟨by have := div_pos hu0 h1; linarith, ?_⟩
        have : h x - (h x - u / (1 - u)) = u / (1 - u) := by ring
        rw [this]
        have : 1 + u / (1 - u) = 1 / (1 - u) := by field_simp; ring
        rw [this]; field_simp
  | some l =>
    cases hi with
    | none =>
      simp only [fib, str, unstr, Option.mem_def, reduceCtorEq, false_imp_iff, implies_true,
        and_true, Option.some.injEq, forall_eq', mem_ofPred_eq, mem_Ioo]
      constructor
      · intro y hy
        have ht : 0 < y - l x := by linarith
        refine ⟨⟨div_pos ht (by linarith), (div_lt_one (by linarith)).2 (by linarith)⟩, ?_⟩
        have : 1 - (y - l x) / (1 + (y - l x)) = 1 / (1 + (y - l x)) := by field_simp; ring
        rw [this]; field_simp; ring
      · rintro u ⟨hu0, hu1⟩
        have h1 : 0 < 1 - u := by linarith
        refine ⟨by have := div_pos hu0 h1; linarith, ?_⟩
        have : l x + u / (1 - u) - l x = u / (1 - u) := by ring
        rw [this]
        have : 1 + u / (1 - u) = 1 / (1 - u) := by field_simp; ring
        rw [this]; field_simp
    | some h =>
      have hlh := hlt l rfl h rfl
      simp only [fib, str, unstr, Option.mem_def, Option.some.injEq, forall_eq', mem_ofPred_eq,
        mem_Ioo]
      have hd : 0 < h x - l x := by linarith
      constructor
      · rintro y ⟨h1, h2⟩
        refine ⟨⟨div_pos (by linarith) hd, (div_lt_one hd).2 (by linarith)⟩, ?_⟩
        field_simp; ring
      · rintro u ⟨hu0, hu1⟩
        refine ⟨⟨by nlinarith, by nlinarith⟩, ?_⟩
        field_simp; ring

section Cont

variable [TopologicalSpace X] {C : Set X}

theorem continuousOn_str {lo hi : Option (X → ℝ)}
    (hlo : ∀ l ∈ lo, ContinuousOn l C) (hhi : ∀ h ∈ hi, ContinuousOn h C)
    (hlt : ∀ l ∈ lo, ∀ h ∈ hi, ∀ x ∈ C, l x < h x) :
    ContinuousOn (fun p : X × ℝ => str lo hi p.1 p.2) {p | p.1 ∈ C ∧ p.2 ∈ fib lo hi p.1} := by
  have hfst : ∀ {f : X → ℝ}, ContinuousOn f C →
      ContinuousOn (fun p : X × ℝ => f p.1) {p | p.1 ∈ C ∧ p.2 ∈ fib lo hi p.1} :=
    fun hf => hf.comp continuousOn_fst fun p hp => hp.1
  cases lo with
  | none =>
    cases hi with
    | none =>
      simp only [str]
      refine ((continuousOn_const.add (continuousOn_snd.div (continuousOn_const.add
        continuousOn_snd.abs) fun p _ => (by positivity : (0 : ℝ) < 1 + |p.2|).ne')).div_const 2)
    | some h =>
      simp only [str]
      have hh := hfst (hhi h rfl)
      refine (hh.sub continuousOn_snd).div (continuousOn_const.add (hh.sub continuousOn_snd))
        fun p hp => ?_
      have := hp.2.2 h rfl; linarith
  | some l =>
    have hl := hfst (hlo l rfl)
    cases hi with
    | none =>
      simp only [str]
      refine (continuousOn_snd.sub hl).div (continuousOn_const.add (continuousOn_snd.sub hl))
        fun p hp => ?_
      have := hp.2.1 l rfl; linarith
    | some h =>
      simp only [str]
      have hh := hfst (hhi h rfl)
      refine (continuousOn_snd.sub hl).div (hh.sub hl) fun p hp => ?_
      have := hlt l rfl h rfl p.1 hp.1; linarith

theorem continuousOn_unstr {lo hi : Option (X → ℝ)}
    (hlo : ∀ l ∈ lo, ContinuousOn l C) (hhi : ∀ h ∈ hi, ContinuousOn h C) :
    ContinuousOn (fun p : X × ℝ => unstr lo hi p.1 p.2) {p | p.1 ∈ C ∧ p.2 ∈ Ioo (0 : ℝ) 1} := by
  have hfst : ∀ {f : X → ℝ}, ContinuousOn f C →
      ContinuousOn (fun p : X × ℝ => f p.1) {p | p.1 ∈ C ∧ p.2 ∈ Ioo (0 : ℝ) 1} :=
    fun hf => hf.comp continuousOn_fst fun p hp => hp.1
  have hq : ContinuousOn (fun p : X × ℝ => p.2 / (1 - p.2)) {p | p.1 ∈ C ∧ p.2 ∈ Ioo (0 : ℝ) 1} :=
    continuousOn_snd.div (continuousOn_const.sub continuousOn_snd) fun p hp => by
      have := hp.2.2; linarith
  cases lo with
  | none =>
    cases hi with
    | none =>
      simp only [unstr]
      have hv : ContinuousOn (fun p : X × ℝ => 2 * p.2 - 1) {p | p.1 ∈ C ∧ p.2 ∈ Ioo (0 : ℝ) 1} :=
        (continuousOn_const.mul continuousOn_snd).sub continuousOn_const
      refine hv.div (continuousOn_const.sub hv.abs) fun p hp => ?_
      have h1 : |2 * p.2 - 1| < 1 := by
        rw [abs_lt]; constructor <;> linarith [hp.2.1, hp.2.2]
      linarith
    | some h => simp only [unstr]; exact (hfst (hhi h rfl)).sub hq
  | some l =>
    cases hi with
    | none => simp only [unstr]; exact (hfst (hlo l rfl)).add hq
    | some h =>
      simp only [unstr]
      have hl := hfst (hlo l rfl)
      exact hl.add (continuousOn_snd.mul ((hfst (hhi h rfl)).sub hl))

end Cont

theorem sa_str {n : ℕ} {lo hi : Option ((Fin n → ℝ) → ℝ)} (hlo : ∀ l ∈ lo, SA U l)
    (hhi : ∀ h ∈ hi, SA U h) : SA U fun p : (Fin n → ℝ) × ℝ => str lo hi p.1 p.2 := by
  cases lo with
  | none =>
    cases hi with
    | none => simp only [str]; sadef
    | some h => have := hhi h rfl; simp only [str]; sadef
  | some l =>
    have := hlo l rfl
    cases hi with
    | none => simp only [str]; sadef
    | some h => have := hhi h rfl; simp only [str]; sadef

theorem sa_unstr {n : ℕ} {lo hi : Option ((Fin n → ℝ) → ℝ)} (hlo : ∀ l ∈ lo, SA U l)
    (hhi : ∀ h ∈ hi, SA U h) : SA U fun p : (Fin n → ℝ) × ℝ => unstr lo hi p.1 p.2 := by
  cases lo with
  | none =>
    cases hi with
    | none => simp only [unstr]; sadef
    | some h => have := hhi h rfl; simp only [unstr]; sadef
  | some l =>
    have := hlo l rfl
    cases hi with
    | none => simp only [unstr]; sadef
    | some h => have := hhi h rfl; simp only [unstr]; sadef

/-- **Every `d`-cell is semialgebraically homeomorphic to the open cube `(0,1)ᵈ`.** -/
theorem IsCell.box {n d : ℕ} {C : Set (Fin n → ℝ)} (hC : IsCell n d C) :
    ∃ (φ : (Fin n → ℝ) → (Fin d → ℝ)) (ψ : (Fin d → ℝ) → (Fin n → ℝ)),
      SA U φ ∧ SA U ψ ∧ ContinuousOn φ C ∧ ContinuousOn ψ (cube d) ∧
      MapsTo φ C (cube d) ∧ MapsTo ψ (cube d) C ∧
      (∀ x ∈ C, ψ (φ x) = x) ∧ (∀ w ∈ cube d, φ (ψ w) = w) := by
  induction hC with
  | pt =>
    refine ⟨fun _ => Fin.elim0, fun _ => Fin.elim0, SA.const_univ, SA.const_univ,
      continuousOn_const, continuousOn_const, fun _ _ i => Fin.elim0 i, fun _ _ => trivial,
      fun x _ => Subsingleton.elim _ _, fun w _ => Subsingleton.elim _ _⟩
  | @graph n d C h hC hs hc ih =>
    obtain ⟨φ, ψ, hφ, hψ, hφc, hψc, hφm, hψm, hψφ, hφψ⟩ := ih
    refine ⟨φ ∘ Fin.init, fun w => Fin.snoc (ψ w) (h (ψ w)), hφ.comp (by sadef),
      sa_snoc hψ (hs.comp hψ), hφc.comp continuous_id.finInit.continuousOn fun z hz => hz.1,
      hψc.finSnoc (X := fun _ => ℝ) (hc.comp hψc hψm), fun z hz => hφm hz.1,
      fun w hw => ⟨by simpa using hψm hw, by simp⟩, fun z hz => ?_, fun w hw => by simp [hφψ w hw]⟩
    simp only [Function.comp_apply, hψφ _ hz.1]
    rw [← hz.2]; exact Fin.snoc_init_self z
  | @band n d C lo hi hC hlo hhi hlt ih =>
    obtain ⟨φ, ψ, hφ, hψ, hφc, hψc, hφm, hψm, hψφ, hφψ⟩ := ih
    have hlt' : ∀ x ∈ C, ∀ l ∈ lo, ∀ h ∈ hi, l x < h x := fun x hx l hl h hh => hlt l hl h hh x hx
    set φ' : (Fin (n + 1) → ℝ) → (Fin (d + 1) → ℝ) :=
      fun z => Fin.snoc (φ (Fin.init z)) (str lo hi (Fin.init z) (z (Fin.last n)))
    set ψ' : (Fin (d + 1) → ℝ) → (Fin (n + 1) → ℝ) :=
      fun w => Fin.snoc (ψ (Fin.init w)) (unstr lo hi (ψ (Fin.init w)) (w (Fin.last d)))
    have hloc : ∀ l ∈ lo, ContinuousOn l C := fun l hl => (hlo l hl).2
    have hhic : ∀ h ∈ hi, ContinuousOn h C := fun h hh => (hhi h hh).2
    have hcube : ∀ w : Fin (d + 1) → ℝ, w ∈ cube (d + 1) ↔
        Fin.init w ∈ cube d ∧ w (Fin.last d) ∈ Ioo (0 : ℝ) 1 := fun w => by
      constructor
      · intro hw; exact ⟨fun i => hw _, hw _⟩
      · rintro ⟨h1, h2⟩ i
        induction i using Fin.lastCases with
        | last => exact h2
        | cast i => exact h1 i
    refine ⟨φ', ψ', sa_snoc (hφ.comp (by sadef)) ((sa_str (fun l hl => (hlo l hl).1)
      (fun h hh => (hhi h hh).1)).comp (SA.prod_mk (by sadef) (by sadef))),
      sa_snoc (hψ.comp (by sadef)) ((sa_unstr (fun l hl => (hlo l hl).1)
      (fun h hh => (hhi h hh).1)).comp (SA.prod_mk (hψ.comp (by sadef)) (by sadef))),
      ?_, ?_, ?_, ?_, ?_, ?_⟩
    · refine (hφc.comp continuous_id.finInit.continuousOn fun z hz => hz.1).finSnoc
        (X := fun _ => ℝ) ?_
      have hpair : ContinuousOn (fun z : Fin (n + 1) → ℝ => (Fin.init z, z (Fin.last n)))
          (bandSet C lo hi) := (continuous_id.finInit.prodMk (continuous_apply _)).continuousOn
      exact (continuousOn_str hloc hhic hlt).comp hpair fun z hz => ⟨hz.1, hz.2⟩
    · refine (hψc.comp continuous_id.finInit.continuousOn fun w hw => ((hcube w).1 hw).1).finSnoc
        (X := fun _ => ℝ) ?_
      exact (continuousOn_unstr hloc hhic).comp
        ((hψc.comp continuous_id.finInit.continuousOn fun w hw => ((hcube w).1 hw).1).prodMk
          (continuous_apply _).continuousOn)
        fun w hw => ⟨hψm ((hcube w).1 hw).1, ((hcube w).1 hw).2⟩
    · intro z hz
      rw [hcube]
      simp only [φ', Fin.init_snoc, Fin.snoc_last]
      exact ⟨hφm hz.1, ((str_props (hlt' _ hz.1)).1 _ hz.2).1⟩
    · intro w hw
      obtain ⟨h1, h2⟩ := (hcube w).1 hw
      refine ⟨by simpa [ψ'] using hψm h1, ?_⟩
      simp only [ψ', Fin.init_snoc, Fin.snoc_last]
      exact ((str_props (hlt' _ (hψm h1))).2 _ h2).1
    · intro z hz
      simp only [φ', ψ', Fin.init_snoc, Fin.snoc_last, hψφ _ hz.1,
        ((str_props (hlt' _ hz.1)).1 _ hz.2).2]
      exact Fin.snoc_init_self z
    · intro w hw
      obtain ⟨h1, h2⟩ := (hcube w).1 hw
      simp only [φ', ψ', Fin.init_snoc, Fin.snoc_last, hφψ _ h1,
        ((str_props (hlt' _ (hψm h1))).2 _ h2).2]
      exact Fin.snoc_init_self w

end SemialgMoments.Families.OMin
