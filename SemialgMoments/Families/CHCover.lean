module

public import SemialgMoments.Families.CHMV
public import Mathlib.Data.Finset.Functor
public import Mathlib.Data.FunLike.Fintype
public import Mathlib.RingTheory.RegularLocalRing.Defs

/-!
# Normalised cubical homology over `ℤ`, V: open covers and spaces of finite type

For an open cover `X = s ∪ t` and a cycle `z` of `X`, a subdivision `Sd^m z = a + b` with `a` in
`s`, `b` in `t` gives the Mayer–Vietoris boundary `w ∈ Z_{n}(s ∩ t)`, `∂a ≡ w` (`MVRel`).

* `mvRel_exists`, `MVRel.shift`, linearity, and `MVRel.ker`: if `w` is a boundary then `z` comes
  from `s` and `t`.
* **`fg_cover_succ`**, `fg_cover_zero`: finite generation passes to the union.
* **`fg_of_mvFinite`**: `MVFinite X → ∀ n, FG n X`.
-/

@[expose] public section
noncomputable section

open Set unitInterval
open scoped Classical
open OAI.NumberTheory.Transcendence.Betti

namespace SemialgMoments.CubHom

variable {X : Type*} [TopologicalSpace X] {s t : Set X} {n : ℕ}

/-! ## Iterated subdivision as a linear map -/

theorem Sd_iter_eq (k : ℕ) {q : ℕ} (z : Ch q X) :
    Sd^[k] z = ((Sd : Ch q X →ₗ[ℤ] Ch q X) ^ k) z := by
  rw [Module.End.pow_apply]

theorem Sd_iter_add (k : ℕ) {q : ℕ} (z w : Ch q X) : Sd^[k] (z + w) = Sd^[k] z + Sd^[k] w := by
  simp only [Sd_iter_eq, map_add]

theorem Sd_iter_sub (k : ℕ) {q : ℕ} (z w : Ch q X) : Sd^[k] (z - w) = Sd^[k] z - Sd^[k] w := by
  simp only [Sd_iter_eq, map_sub]

theorem Sd_iter_smul (k : ℕ) {q : ℕ} (r : ℤ) (z : Ch q X) : Sd^[k] (r • z) = r • Sd^[k] z := by
  simp only [Sd_iter_eq, map_smul]

theorem Sd_iter_sum (k : ℕ) {q : ℕ} {ι : Type*} (T : Finset ι) (z : ι → Ch q X) :
    Sd^[k] (∑ i ∈ T, z i) = ∑ i ∈ T, Sd^[k] (z i) := by
  simp only [Sd_iter_eq, map_sum]

theorem bd_Sd_iter (k : ℕ) {q : ℕ} (z : Ch (q + 1) X) : bd (Sd^[k] z) = Sd^[k] (bd z) := by
  induction k generalizing z with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih, bd_Sd]

theorem push_Sd_iter {Y : Type*} [TopologicalSpace Y] (f : C(X, Y)) (k : ℕ) {q : ℕ} (z : Ch q X) :
    push f (Sd^[k] z) = Sd^[k] (push f z) := by
  induction k generalizing z with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih, push_Sd]

theorem Sd_iter_Dg (k : ℕ) {q : ℕ} {z : Ch q X} (hz : z ∈ Dg q X) : Sd^[k] z ∈ Dg q X := by
  induction k generalizing z with
  | zero => exact hz
  | succ k ih => rw [Function.iterate_succ_apply]; exact ih (Sd_Dg hz)

theorem Sd_iter_cyc (k : ℕ) {q : ℕ} {z : Ch q X} (hz : z ∈ cyc X q) : Sd^[k] z ∈ cyc X q := by
  have := Submodule.sub_mem _ hz (bnd_le_cyc (sd_iter_sub_mem_bnd k hz))
  rwa [sub_sub_cancel] at this

/-! ## The Mayer–Vietoris relation -/

variable (s t) in
/-- `∂ a ≡ w` for a decomposition `Sd^m z = a + b`, `a` in `s`, `b` in `t`. -/
def MVRel (m : ℕ) (z : Ch (n + 1) X) (w : Ch n ↥(s ∩ t)) : Prop :=
  ∃ a b : Ch (n + 1) X, Sd^[m] z = a + b ∧ InS s a ∧ InS t b ∧
    bd a - push (incl (s ∩ t)) w ∈ Dg n X

theorem mvRel_exists (hs : IsOpen s) (ht : IsOpen t) (hst : s ∪ t = univ) {z : Ch (n + 1) X}
    (hz : z ∈ cyc X (n + 1)) : ∃ m w, w ∈ cyc ↥(s ∩ t) n ∧ MVRel s t m z w := by
  obtain ⟨m, hm⟩ := exists_small hs ht hst z
  set y := Sd^[m] z
  have hy : bd y ∈ Dg n X := Sd_iter_cyc m hz
  set a := y.filter fun c => ∀ x, c x ∈ s
  set b := y.filter fun c => ¬ ∀ x, c x ∈ s
  have hya : y = a + b := (Finsupp.filter_add_filter_not y _).symm
  have ha : InS s a := fun c hc => by
    rw [Finsupp.support_filter, Finset.mem_filter] at hc; exact hc.2
  have hb : InS t b := fun c hc => by
    rw [Finsupp.support_filter, Finset.mem_filter] at hc
    exact (hm c hc.1).resolve_left hc.2
  set u := (bd a).filter fun c => ∀ x, c x ∈ s ∩ t
  set v := (bd a).filter fun c => ¬ ∀ x, c x ∈ s ∩ t
  have huv : bd a = u + v := (Finsupp.filter_add_filter_not _ _).symm
  have hu : InS (s ∩ t) u := fun c hc => by
    rw [Finsupp.support_filter, Finset.mem_filter] at hc; exact hc.2
  have hv : v ∈ Dg n X := by
    refine mem_Dg_iff.2 fun c hc => ?_
    rw [Finsupp.support_filter, Finset.mem_filter] at hc
    have hcs : ∀ x, c x ∈ s := ha.bdry c hc.1
    have hct : ¬ ∀ x, c x ∈ t := fun h => hc.2 fun x => ⟨hcs x, h x⟩
    have hcb : c ∉ (bd b).support := fun h => hct (hb.bdry c h)
    have hcy : c ∈ (bd y).support := by
      rw [Finsupp.mem_support_iff, hya, map_add, Finsupp.add_apply,
        Finsupp.notMem_support_iff.1 hcb, add_zero]
      exact Finsupp.mem_support_iff.1 hc.1
    exact mem_Dg_iff.1 hy c hcy
  obtain ⟨w, hw⟩ := hu.lift
  refine ⟨m, w, ?_, a, b, hya, ha, hb, ?_⟩
  · rw [← push_mem_cyc_iff (incl_injective (s ∩ t)), hw]
    cases n with
    | zero => trivial
    | succ n =>
      show bd u ∈ Dg n X
      have : bd u = -bd v := by
        have := congrArg bd huv
        rw [bd_bd, map_add] at this
        exact eq_neg_of_add_eq_zero_left this.symm
      rw [this]; exact Submodule.neg_mem _ (bd_Dg hv)
  · rw [hw, huv, add_sub_cancel_left]; exact hv

theorem MVRel.shift {m : ℕ} {z : Ch (n + 1) X} {w : Ch n ↥(s ∩ t)} (h : MVRel s t m z w)
    (k : ℕ) : MVRel s t (m + k) z (Sd^[k] w) := by
  obtain ⟨a, b, hab, ha, hb, hd⟩ := h
  refine ⟨Sd^[k] a, Sd^[k] b, ?_, ha.subd_iter k, hb.subd_iter k, ?_⟩
  · rw [show m + k = k + m from Nat.add_comm m k, Function.iterate_add_apply, hab, Sd_iter_add]
  · rw [bd_Sd_iter, push_Sd_iter, ← Sd_iter_sub]; exact Sd_iter_Dg k hd

theorem MVRel.add {m : ℕ} {z z' : Ch (n + 1) X} {w w' : Ch n ↥(s ∩ t)} (h : MVRel s t m z w)
    (h' : MVRel s t m z' w') : MVRel s t m (z + z') (w + w') := by
  obtain ⟨a, b, hab, ha, hb, hd⟩ := h
  obtain ⟨a', b', hab', ha', hb', hd'⟩ := h'
  refine ⟨a + a', b + b', by rw [Sd_iter_add, hab, hab']; abel, ha.add ha', hb.add hb', ?_⟩
  have : bd (a + a') - push (incl (s ∩ t)) (w + w') =
      (bd a - push (incl (s ∩ t)) w) + (bd a' - push (incl (s ∩ t)) w') := by
    simp only [map_add]; abel
  rw [this]; exact Submodule.add_mem _ hd hd'

theorem MVRel.smul {m : ℕ} {z : Ch (n + 1) X} {w : Ch n ↥(s ∩ t)} (h : MVRel s t m z w) (r : ℤ) :
    MVRel s t m (r • z) (r • w) := by
  obtain ⟨a, b, hab, ha, hb, hd⟩ := h
  refine ⟨r • a, r • b, by rw [Sd_iter_smul, hab, smul_add], ha.smul r, hb.smul r, ?_⟩
  rw [map_smul, map_smul, ← smul_sub]; exact Submodule.smul_mem _ _ hd

theorem MVRel.zero (m : ℕ) : MVRel s t m (0 : Ch (n + 1) X) 0 :=
  ⟨0, 0, by simp [Sd_iter_eq], InS.zero, InS.zero, by simp⟩

theorem MVRel.sum {m : ℕ} {ι : Type*} (T : Finset ι) {z : ι → Ch (n + 1) X}
    {w : ι → Ch n ↥(s ∩ t)} (h : ∀ i ∈ T, MVRel s t m (z i) (w i)) :
    MVRel s t m (∑ i ∈ T, z i) (∑ i ∈ T, w i) := by
  induction T using Finset.induction_on with
  | empty => simpa using MVRel.zero m
  | insert a T ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- **The kernel of the Mayer–Vietoris boundary.** -/
theorem MVRel.ker {m : ℕ} {z : Ch (n + 1) X} {w : Ch n ↥(s ∩ t)} (h : MVRel s t m z w)
    (hz : z ∈ cyc X (n + 1)) (hw : w ∈ bnd n ↥(s ∩ t)) :
    z ∈ (cyc ↥s (n + 1)).map (push (incl s)) ⊔ (cyc ↥t (n + 1)).map (push (incl t)) ⊔
      bnd (n + 1) X := by
  obtain ⟨a, b, hab, ha, hb, hd⟩ := h
  obtain ⟨_, ⟨f, rfl⟩, g, hg, hfg⟩ := Submodule.mem_sup.1 hw
  set F := push (incl (s ∩ t)) f
  have hF : InS (s ∩ t) F := push_incl_InS f
  have hpw : push (incl (s ∩ t)) w = bd F + push (incl (s ∩ t)) g := by
    rw [← hfg, map_add, push_bd]
  have hdF : bd (a - F) ∈ Dg n X := by
    have : bd (a - F) = (bd a - push (incl (s ∩ t)) w) + push (incl (s ∩ t)) g := by
      rw [hpw, map_sub]; abel
    rw [this]; exact Submodule.add_mem _ hd (push_Dg _ hg)
  have hy : bd (a + b) ∈ Dg n X := by rw [← hab]; exact Sd_iter_cyc m hz
  have hdF' : bd (b + F) ∈ Dg n X := by
    have : bd (b + F) = bd (a + b) - bd (a - F) := by simp only [map_add, map_sub]; abel
    rw [this]; exact Submodule.sub_mem _ hy hdF
  obtain ⟨α, hα⟩ := (ha.sub (hF.mono inter_subset_left)).lift
  obtain ⟨β, hβ⟩ := (hb.add (hF.mono inter_subset_right)).lift
  have hαc : α ∈ cyc ↥s (n + 1) := by
    rw [← push_mem_cyc_iff (incl_injective s), hα]; exact hdF
  have hβc : β ∈ cyc ↥t (n + 1) := by
    rw [← push_mem_cyc_iff (incl_injective t), hβ]; exact hdF'
  have hzz : z = (a - F) + (b + F) + (z - Sd^[m] z) := by rw [hab]; abel
  rw [hzz]
  refine Submodule.add_mem _ (Submodule.mem_sup_left (Submodule.add_mem_sup
    ⟨α, hαc, hα⟩ ⟨β, hβc, hβ⟩)) (Submodule.mem_sup_right (sd_iter_sub_mem_bnd m hz))

/-! ## Finite generation of a union -/

/-- Choosing finitely many elements of a set to span it modulo `B`. -/
theorem fg_select {R : Type*} [CommRing R] [IsNoetherianRing R] {V : Type*} [AddCommGroup V]
    [Module R V] {B : Submodule R V} {S : Finset V}
    {M₀ : Set V} (hM : M₀ ⊆ ((Submodule.span R ↑S ⊔ B : Submodule R V) : Set V)) :
    ∃ T : Finset V, ↑T ⊆ M₀ ∧ M₀ ⊆ ((Submodule.span R ↑T ⊔ B : Submodule R V) : Set V) := by
  obtain ⟨T, hTM, hT⟩ := fg_between (M := Submodule.span R M₀ ⊔ B) (s := S) le_sup_right
    (sup_le (Submodule.span_le.2 hM) le_sup_right)
  have hτ : ∀ τ ∈ T, ∃ U : Finset V, ↑U ⊆ M₀ ∧ τ ∈ Submodule.span R ↑U ⊔ B := fun τ hτ => by
    obtain ⟨y, hy, β, hβ, rfl⟩ := Submodule.mem_sup.1 (hTM hτ)
    obtain ⟨U, hU, hyU⟩ := Submodule.mem_span_finite_of_mem_span hy
    exact ⟨U, hU, Submodule.add_mem_sup hyU hβ⟩
  choose! U hU hτU using hτ
  refine ⟨T.biUnion U, ?_, fun x hx => ?_⟩
  · intro y hy
    obtain ⟨τ, hτ, hyτ⟩ := Finset.mem_biUnion.1 hy
    exact hU τ hτ hyτ
  · have hle : Submodule.span R ↑T ⊔ B ≤ Submodule.span R ↑(T.biUnion U) ⊔ B := by
      refine sup_le (Submodule.span_le.2 fun τ hτ => ?_) le_sup_right
      have hsub : Submodule.span R (↑(U τ) : Set V) ≤ Submodule.span R ↑(T.biUnion U) :=
        Submodule.span_mono (fun y hy => Finset.mem_biUnion.2 ⟨τ, hτ, hy⟩)
      exact (sup_le_sup_right hsub B) (hτU τ hτ)
    exact hle (hT (Submodule.mem_sup_left (Submodule.subset_span hx)))

/-- The image of the cycles of `A`, from a finite generating set. -/
theorem map_cyc_le {A : Set X} {q : ℕ} {S : Finset (Ch q A)}
    (hS : cyc A q ≤ Submodule.span ℤ ↑S ⊔ bnd q A) :
    (cyc A q).map (push (incl A)) ≤ Submodule.span ℤ (push (incl A) '' ↑S) ⊔ bnd q X := by
  rintro _ ⟨α, hα, rfl⟩
  obtain ⟨y, hy, β, hβ, rfl⟩ := Submodule.mem_sup.1 (hS hα)
  rw [map_add]
  refine Submodule.add_mem_sup ?_ (push_bnd _ hβ)
  rw [← Submodule.map_span]; exact ⟨y, hy, rfl⟩

theorem fg_cover_zero (hs : IsOpen s) (ht : IsOpen t) (hst : s ∪ t = univ) (hfs : FG 0 ↥s)
    (hft : FG 0 ↥t) : FG 0 X := by
  obtain ⟨Ss, -, hSs⟩ := hfs
  obtain ⟨St, -, hSt⟩ := hft
  refine ⟨Ss.image (push (incl s)) ∪ St.image (push (incl t)), fun _ _ => trivial, fun z _ => ?_⟩
  have hzm : ∀ k, Sd^[k] z = z := fun k => by
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', ih, Sd_zero]
  obtain ⟨m, hm⟩ := exists_small hs ht hst z
  rw [hzm] at hm
  set a := z.filter fun c => ∀ x, c x ∈ s
  set b := z.filter fun c => ¬ ∀ x, c x ∈ s
  have ha : InS s a := fun c hc => by
    rw [Finsupp.support_filter, Finset.mem_filter] at hc; exact hc.2
  have hb : InS t b := fun c hc => by
    rw [Finsupp.support_filter, Finset.mem_filter] at hc
    exact (hm c hc.1).resolve_left hc.2
  obtain ⟨α, hα⟩ := ha.lift
  obtain ⟨β, hβ⟩ := hb.lift
  have hz : z = a + b := (Finsupp.filter_add_filter_not z _).symm
  have h1 := map_cyc_le hSs ⟨α, trivial, hα⟩
  have h2 := map_cyc_le hSt ⟨β, trivial, hβ⟩
  rw [Finset.coe_union, Finset.coe_image, Finset.coe_image, Submodule.span_union]
  rw [hz]
  obtain ⟨y₁, hy₁, b₁, hb₁, e₁⟩ := Submodule.mem_sup.1 h1
  obtain ⟨y₂, hy₂, b₂, hb₂, e₂⟩ := Submodule.mem_sup.1 h2
  rw [← e₁, ← e₂, show y₁ + b₁ + (y₂ + b₂) = (y₁ + y₂) + (b₁ + b₂) by abel]
  exact Submodule.add_mem_sup (Submodule.add_mem_sup hy₁ hy₂) (Submodule.add_mem _ hb₁ hb₂)

/-- **Mayer–Vietoris finite generation.** -/
theorem fg_cover_succ (hs : IsOpen s) (ht : IsOpen t) (hst : s ∪ t = univ)
    (hfs : FG (n + 1) ↥s) (hft : FG (n + 1) ↥t) (hfst : FG n ↥(s ∩ t)) : FG (n + 1) X := by
  obtain ⟨Ss, hSs', hSs⟩ := hfs
  obtain ⟨St, hSt', hSt⟩ := hft
  obtain ⟨Sst, -, hSst⟩ := hfst
  set M₀ : Set (Ch n ↥(s ∩ t)) :=
    {w | w ∈ cyc ↥(s ∩ t) n ∧ ∃ z ∈ cyc X (n + 1), ∃ m, MVRel s t m z w}
  obtain ⟨T, hTM, hT⟩ := fg_select (B := bnd n ↥(s ∩ t)) (S := Sst) (M₀ := M₀)
    (fun w hw => hSst hw.1)
  have hlift : ∀ τ ∈ T, ∃ z ∈ cyc X (n + 1), ∃ m, MVRel s t m z τ := fun τ hτ => (hTM hτ).2
  choose! zτ hzτ mτ hmτ using hlift
  refine ⟨Ss.image (push (incl s)) ∪ St.image (push (incl t)) ∪ T.image zτ, ?_, fun z hz => ?_⟩
  · intro x hx
    simp only [Finset.coe_union, Finset.coe_image, mem_union, mem_image, Finset.mem_coe] at hx
    rcases hx with (⟨α, hα, rfl⟩ | ⟨α, hα, rfl⟩) | ⟨τ, hτ, rfl⟩
    · exact (push_mem_cyc_iff (incl_injective s)).2 (hSs' hα)
    · exact (push_mem_cyc_iff (incl_injective t)).2 (hSt' hα)
    · exact hzτ τ hτ
  obtain ⟨m₀, w, hwc, hw⟩ := mvRel_exists hs ht hst hz
  obtain ⟨y, hy, β, hβ, hyβ⟩ := Submodule.mem_sup.1 (hT ⟨hwc, z, hz, m₀, hw⟩)
  obtain ⟨r, -, hr⟩ := (Submodule.mem_span_finset).1 hy
  set M := max m₀ (T.sup mτ)
  have hτM : ∀ τ ∈ T, mτ τ ≤ M := fun τ hτ => le_max_of_le_right (Finset.le_sup hτ)
  have hw' := hw.shift (M - m₀)
  rw [Nat.add_sub_cancel' (le_max_left _ _)] at hw'
  have hτ' : ∀ τ ∈ T, MVRel s t M ((r τ) • zτ τ) ((r τ) • Sd^[M - mτ τ] τ) := fun τ hτ => by
    have := (hmτ τ hτ).shift (M - mτ τ)
    rw [Nat.add_sub_cancel' (hτM τ hτ)] at this
    exact this.smul _
  have hrel := hw'.add ((MVRel.sum T hτ').smul (-1))
  have hcyc : z + (-1 : ℤ) • ∑ τ ∈ T, r τ • zτ τ ∈ cyc X (n + 1) :=
    Submodule.add_mem _ hz (Submodule.smul_mem _ _ (Submodule.sum_mem _ fun τ hτ =>
      Submodule.smul_mem _ _ (hzτ τ hτ)))
  have hτcyc : ∀ τ ∈ T, τ ∈ cyc ↥(s ∩ t) n := fun τ hτ => (hTM hτ).1
  have hbnd : Sd^[M - m₀] w + (-1 : ℤ) • ∑ τ ∈ T, r τ • Sd^[M - mτ τ] τ ∈ bnd n ↥(s ∩ t) := by
    have e : Sd^[M - m₀] w + (-1 : ℤ) • ∑ τ ∈ T, r τ • Sd^[M - mτ τ] τ =
        β - (w - Sd^[M - m₀] w) + ∑ τ ∈ T, r τ • (τ - Sd^[M - mτ τ] τ) := by
      rw [← hyβ, ← hr]
      simp only [smul_sub, Finset.sum_sub_distrib, neg_one_smul]
      abel
    rw [e]
    exact Submodule.add_mem _ (Submodule.sub_mem _ hβ (sd_iter_sub_mem_bnd _ hwc))
      (Submodule.sum_mem _ fun τ hτ => Submodule.smul_mem _ _
        (sd_iter_sub_mem_bnd _ (hτcyc τ hτ)))
  have hker := hrel.ker hcyc hbnd
  have hle : (cyc ↥s (n + 1)).map (push (incl s)) ⊔ (cyc ↥t (n + 1)).map (push (incl t)) ⊔
      bnd (n + 1) X ≤ Submodule.span ℤ ↑(Ss.image (push (incl s)) ∪ St.image (push (incl t)) ∪
        T.image zτ) ⊔ bnd (n + 1) X := by
    simp only [Finset.coe_union, Finset.coe_image]
    refine sup_le (sup_le ((map_cyc_le hSs).trans (sup_le_sup_right (Submodule.span_mono ?_) _))
      ((map_cyc_le hSt).trans (sup_le_sup_right (Submodule.span_mono ?_) _))) le_sup_right
    · intro x hx; exact Or.inl (Or.inl hx)
    · intro x hx; exact Or.inl (Or.inr hx)
  have hzτmem : ∑ τ ∈ T, r τ • zτ τ ∈ Submodule.span ℤ ↑(Ss.image (push (incl s)) ∪
      St.image (push (incl t)) ∪ T.image zτ) :=
    Submodule.sum_mem _ fun τ hτ => Submodule.smul_mem _ _ (Submodule.subset_span (by
      simp only [Finset.coe_union, Finset.coe_image, mem_union, mem_image, Finset.mem_coe]
      exact Or.inr ⟨τ, hτ, rfl⟩))
  have hz' : z = (z + (-1 : ℤ) • ∑ τ ∈ T, r τ • zτ τ) + ∑ τ ∈ T, r τ • zτ τ := by
    rw [neg_one_smul]; abel
  rw [hz']
  exact Submodule.add_mem _ (hle hker) (Submodule.mem_sup_left hzτmem)

/-- **Spaces of Mayer–Vietoris finite type have finitely generated normalised cubical homology
over `ℤ`.** -/
theorem fg_of_mvFinite {X : Type} [TopologicalSpace X] (h : MVFinite X) : ∀ n, FG n X := by
  induction h with
  | empty => exact fg_empty
  | unit => exact fg_unit
  | homotopyEquiv _ e ih => exact fun n => (ih n).of_hequiv e
  | cover hs ht st _ _ _ ihs iht ihst =>
    intro n
    cases n with
    | zero => exact fg_cover_zero hs ht st (ihs 0) (iht 0)
    | succ n => exact fg_cover_succ hs ht st (ihs (n + 1)) (iht (n + 1)) (ihst n)

end SemialgMoments.CubHom
