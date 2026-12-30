module

public import SemialgMoments.Families.SATransfer

/-!
# Hardt triviality for non-compact semialgebraic sets

Stage S11. The level-preserving semialgebraic homeomorphism
`cpt : ℝⁿ⁺¹ → ℝ × (-1, 1)ⁿ`, `x_i ↦ x_i / (1 + |x_i|)` for `i ≥ 1`, reduces Hardt triviality of an
arbitrary semialgebraic `S` to the compact set `closure (cpt '' S) ∩ {|u₀| ≤ 1}`, with `cpt '' S`
among the preserved sets. **`hardt_alg_nc`**: for `S` and `T i` semialgebraic without parameters
(not necessarily compact or closed), the trivialisation over `(0, q)` has `q` rational and is
semialgebraic without parameters. The same holds over any set of parameters `k`.
-/

@[expose] public section
noncomputable section

open Set Topology

namespace SemialgMoments.Families.OMin

open OAI.NumberTheory.Transcendence.Geo OAI.NumberTheory.Transcendence.Geo.SA

variable {n : ℕ} {k : Set ℝ}

/-- `x ↦ x / (1 + |x|)`. -/
def gc (x : ℝ) : ℝ := x / (1 + |x|)

/-- `u ↦ u / (1 - |u|)`. -/
def hc (u : ℝ) : ℝ := u / (1 - |u|)

theorem one_add_abs_pos (x : ℝ) : 0 < 1 + |x| := by positivity

theorem abs_gc (x : ℝ) : |gc x| = |x| / (1 + |x|) := by
  rw [gc, abs_div, abs_of_pos (one_add_abs_pos x)]

theorem abs_gc_lt (x : ℝ) : |gc x| < 1 := by
  rw [abs_gc, div_lt_one (one_add_abs_pos x)]; linarith

theorem hc_gc (x : ℝ) : hc (gc x) = x := by
  have h1 := one_add_abs_pos x
  have h2 : 1 - |gc x| = 1 / (1 + |x|) := by
    rw [abs_gc]; field_simp; ring
  rw [hc, h2, gc]; field_simp

theorem gc_hc {u : ℝ} (hu : |u| < 1) : gc (hc u) = u := by
  have h1 : 0 < 1 - |u| := by linarith
  have h2 : |hc u| = |u| / (1 - |u|) := by rw [hc, abs_div, abs_of_pos h1]
  have h3 : 1 + |hc u| = 1 / (1 - |u|) := by rw [h2]; field_simp; ring
  rw [gc, h3, hc]; field_simp

/-- The level-preserving compactification of the fibres. -/
def cpt (y : Fin (n + 1) → ℝ) : Fin (n + 1) → ℝ := Fin.cons (y 0) fun i => gc (y i.succ)

/-- Its inverse on `ℝ × (-1, 1)ⁿ`. -/
def dcp (u : Fin (n + 1) → ℝ) : Fin (n + 1) → ℝ := Fin.cons (u 0) fun i => hc (u i.succ)

/-- `ℝ × (-1, 1)ⁿ`. -/
def Bx : Set (Fin (n + 1) → ℝ) := {u | ∀ i : Fin n, |u i.succ| < 1}

@[simp] theorem cpt_zero (y : Fin (n + 1) → ℝ) : cpt y 0 = y 0 := rfl
@[simp] theorem dcp_zero (u : Fin (n + 1) → ℝ) : dcp u 0 = u 0 := rfl
@[simp] theorem cpt_succ (y : Fin (n + 1) → ℝ) (i : Fin n) : cpt y i.succ = gc (y i.succ) := rfl
@[simp] theorem dcp_succ (u : Fin (n + 1) → ℝ) (i : Fin n) : dcp u i.succ = hc (u i.succ) := rfl

theorem cpt_mem_Bx (y : Fin (n + 1) → ℝ) : cpt y ∈ Bx := fun i => by
  rw [cpt_succ]; exact abs_gc_lt _

theorem dcp_cpt (y : Fin (n + 1) → ℝ) : dcp (cpt y) = y := by
  ext i; refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  · rw [dcp_succ, cpt_succ, hc_gc]

theorem cpt_dcp {u : Fin (n + 1) → ℝ} (hu : u ∈ Bx) : cpt (dcp u) = u := by
  ext i; refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  · rw [cpt_succ, dcp_succ, gc_hc (hu j)]

theorem cpt_injective : Function.Injective (cpt (n := n)) := fun a b h => by
  rw [← dcp_cpt a, h, dcp_cpt]

theorem continuous_cpt : Continuous (cpt (n := n)) := by
  refine continuous_pi fun i => Fin.cases ?_ (fun j => ?_) i
  · exact continuous_apply 0
  · show Continuous fun y : Fin (n + 1) → ℝ => gc (y j.succ)
    unfold gc
    exact (continuous_apply _).div (continuous_const.add (continuous_apply _).abs)
      fun y => (one_add_abs_pos _).ne'

theorem continuousOn_dcp : ContinuousOn (dcp (n := n)) Bx := by
  refine continuousOn_pi.2 fun i => Fin.cases ?_ (fun j => ?_) i
  · exact (continuous_apply 0).continuousOn
  · show ContinuousOn (fun u : Fin (n + 1) → ℝ => hc (u j.succ)) Bx
    unfold hc
    exact (continuous_apply _).continuousOn.div
      (continuous_const.sub (continuous_apply _).abs).continuousOn fun u hu => by
        have := hu j; linarith

theorem sa_cpt : SA k (cpt (n := n)) := by unfold cpt gc; sadef
theorem sa_dcp : SA k (dcp (n := n)) := by unfold dcp hc; sadef
theorem sa_Bx : SA k fun u : Fin (n + 1) → ℝ => u ∈ Bx := by unfold Bx; sadef

theorem mem_image_cpt {A : Set (Fin (n + 1) → ℝ)} {u : Fin (n + 1) → ℝ} :
    u ∈ cpt '' A ↔ u ∈ Bx ∧ dcp u ∈ A := by
  constructor
  · rintro ⟨y, hy, rfl⟩; exact ⟨cpt_mem_Bx y, by rw [dcp_cpt]; exact hy⟩
  · rintro ⟨hu, hA⟩; exact ⟨dcp u, hA, cpt_dcp hu⟩

theorem sa_image_cpt {A : Set (Fin (n + 1) → ℝ)} (hA : SA k fun y => y ∈ A) :
    SA k fun u => u ∈ cpt '' A := by
  have h1 := sa_Bx (n := n) (k := k)
  have h2 := sa_dcp (n := n) (k := k)
  have : (fun u => u ∈ cpt '' A) = fun u => u ∈ Bx ∧ dcp u ∈ A :=
    funext fun u => propext mem_image_cpt
  rw [this]; sadef

theorem sa_closure_fin {m : ℕ} {A : Set (Fin m → ℝ)} (hA : SA k fun x => x ∈ A) :
    SA k fun x => x ∈ closure A := by
  have : (fun x => x ∈ closure A) = fun x => ∀ δ : ℝ, δ > 0 → ∃ x', x' ∈ A ∧
      ∀ i, |x' i - x i| < δ := funext fun x => propext mem_closure_box'
  rw [this]; sadef

/-- **Hardt triviality over the real algebraic numbers, without compactness.** -/
theorem hardt_alg_nc {S : Set (Fin (n + 1) → ℝ)} {ι : Type} [Finite ι]
    {T : ι → Set (Fin (n + 1) → ℝ)} (hSsa : SA k fun x => x ∈ S)
    (hT : ∀ i, SA k fun x => x ∈ T i) :
    ∃ q : ℚ, 0 < q ∧ ∃ H : ℝ → (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ),
      TrivOn S T 0 q H ∧
        SA k fun p : (ℝ × (Fin (n + 1) → ℝ)) × (Fin (n + 1) → ℝ) =>
          p.1 ∈ dTr S 0 q ∧ H p.1.1 p.1.2 = p.2 := by
  classical
  set S' := cpt '' S
  set K := closure S' ∩ {u : Fin (n + 1) → ℝ | |u 0| ≤ 1}
  set T' : Option ι → Set (Fin (n + 1) → ℝ) := fun o => o.elim S' fun i => cpt '' T i
  have hS'sa : SA k fun u => u ∈ S' := sa_image_cpt hSsa
  have hKsa : SA k fun u => u ∈ K := by
    have := sa_closure_fin hS'sa
    show SA k fun u => u ∈ closure S' ∧ |u 0| ≤ 1; sadef
  have hT'sa : ∀ o, SA k fun u => u ∈ T' o := by
    rintro (_ | i)
    · exact hS'sa
    · exact sa_image_cpt (hT i)
  have hK : IsCompact K := by
    have hcl : IsClosed K := isClosed_closure.inter (isClosed_le (continuous_apply 0).abs
      continuous_const)
    refine Metric.isCompact_of_isClosed_isBounded hcl
      ((Metric.isBounded_closedBall (x := (0 : Fin (n + 1) → ℝ)) (r := 1)).subset ?_)
    have hbox : closure S' ⊆ {u : Fin (n + 1) → ℝ | ∀ j : Fin n, |u j.succ| ≤ 1} := by
      refine closure_minimal (fun u hu j => ((mem_image_cpt.1 hu).1 j).le) ?_
      have he : {u : Fin (n + 1) → ℝ | ∀ j : Fin n, |u j.succ| ≤ 1} =
          ⋂ j : Fin n, {u | |u j.succ| ≤ 1} := by ext; simp
      rw [he]
      exact isClosed_iInter fun j => isClosed_le (continuous_apply _).abs continuous_const
    intro u hu
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    rw [Real.norm_eq_abs]
    refine Fin.cases hu.2 (fun j => hbox hu.1 j) i
  obtain ⟨q₀, hq₀, H, hTr, hG⟩ := hardt_k hK hKsa hT'sa
  set q : ℚ := min q₀ 1
  have hq : 0 < q := lt_min hq₀ one_pos
  have hqq : (q : ℝ) ≤ q₀ := by exact_mod_cast min_le_left q₀ 1
  have hq1 : (q : ℝ) ≤ 1 := by exact_mod_cast min_le_right q₀ 1
  have hTr' := hTr.mono le_rfl hqq
  -- points of `S` over `(0, q)` map into `K`
  have hK' : ∀ y ∈ S, 0 < y 0 → y 0 < q → cpt y ∈ K := fun y hy h1 h2 =>
    ⟨subset_closure ⟨y, hy, rfl⟩, by show |y 0| ≤ 1; rw [abs_of_pos h1]; linarith⟩
  -- the transported trivialisation
  have hw : ∀ y ∈ S, ∀ (h1 : 0 < y 0) (h2 : y 0 < q), ∀ t : ℝ, 0 < t → t < q →
      H t (cpt y) ∈ S' := fun y hy h1 h2 t ht1 ht2 =>
    (hTr'.pres (cpt y) (hK' y hy h1 h2) h1 h2 t ht1 ht2 none).2 ⟨y, hy, rfl⟩
  refine ⟨q, hq, fun t y => dcp (H t (cpt y)), ⟨?_, fun y hy h1 h2 => ?_,
    fun y hy h1 h2 t ht1 ht2 => ?_, fun y hy h1 h2 t ht1 ht2 => ?_,
    fun y hy h1 h2 t ht1 ht2 => ?_, fun y hy h1 h2 t ht1 ht2 i => ?_⟩, ?_⟩
  · -- continuity
    have hin : ContinuousOn (fun z : ℝ × (Fin (n + 1) → ℝ) => (z.1, cpt z.2)) (dTr S 0 q) :=
      (continuous_fst.prodMk (continuous_cpt.comp continuous_snd)).continuousOn
    have hmaps : MapsTo (fun z : ℝ × (Fin (n + 1) → ℝ) => (z.1, cpt z.2)) (dTr S 0 q)
        {z | 0 < z.1 ∧ z.1 < q ∧ z.2 ∈ K ∧ 0 < z.2 0 ∧ z.2 0 < q} := fun z hz =>
      ⟨hz.1, hz.2.1, hK' z.2 hz.2.2.1 hz.2.2.2.1 hz.2.2.2.2, hz.2.2.2.1, hz.2.2.2.2⟩
    have hH := hTr'.cont.comp hin hmaps
    refine continuousOn_dcp.comp hH fun z hz => ?_
    exact (mem_image_cpt.1 (hw z.2 hz.2.2.1 hz.2.2.2.1 hz.2.2.2.2 z.1 hz.1 hz.2.1)).1
  · have := hTr'.self (cpt y) (hK' y hy h1 h2) h1 h2
    simp only [cpt_zero] at this
    rw [this, dcp_cpt]
  · exact (mem_image_cpt.1 (hw y hy h1 h2 t ht1 ht2)).2
  · rw [dcp_zero]; exact hTr'.lev (cpt y) (hK' y hy h1 h2) h1 h2 t ht1 ht2
  · have hwB := (mem_image_cpt.1 (hw y hy h1 h2 t ht1 ht2)).1
    have hl : dcp (H t (cpt y)) 0 = y 0 → True := fun _ => trivial
    show dcp (H (y 0) (cpt (dcp (H t (cpt y))))) = y
    rw [cpt_dcp hwB]
    have := hTr'.inv (cpt y) (hK' y hy h1 h2) h1 h2 t ht1 ht2
    simp only [cpt_zero] at this
    rw [this, dcp_cpt]
  · have hwB := (mem_image_cpt.1 (hw y hy h1 h2 t ht1 ht2)).1
    have hp : H t (cpt y) ∈ cpt '' T i ↔ cpt y ∈ cpt '' T i :=
      hTr'.pres (cpt y) (hK' y hy h1 h2) h1 h2 t ht1 ht2 (some i)
    have e1 : dcp (H t (cpt y)) ∈ T i ↔ H t (cpt y) ∈ cpt '' T i := by
      rw [mem_image_cpt]; exact ⟨fun h => ⟨hwB, h⟩, fun h => h.2⟩
    have e2 : y ∈ T i ↔ cpt y ∈ cpt '' T i :=
      ⟨fun h => ⟨y, h, rfl⟩, fun ⟨z, hz, he⟩ => cpt_injective he ▸ hz⟩
    show dcp (H t (cpt y)) ∈ T i ↔ y ∈ T i
    rw [e1, e2]; exact hp
  · -- semialgebraicity
    have hc := sa_cpt (n := n) (k := k)
    have hd := sa_dcp (n := n) (k := k)
    have hD : SA k fun z : ℝ × (Fin (n + 1) → ℝ) => z ∈ dTr S 0 q := by
      have hqc : SA k fun _ : ℝ × (Fin (n + 1) → ℝ) => ((q : ℚ) : ℝ) := by sadef
      unfold dTr; sadef
    refine SA.congr' (p := fun p : (ℝ × (Fin (n + 1) → ℝ)) × (Fin (n + 1) → ℝ) =>
      p.1 ∈ dTr S 0 q ∧ ∃ v, (((p.1.1, cpt p.1.2), v).1 ∈ dTr K 0 q₀ ∧
        H ((p.1.1, cpt p.1.2), v).1.1 ((p.1.1, cpt p.1.2), v).1.2 = ((p.1.1, cpt p.1.2), v).2) ∧
        dcp v = p.2) (by sadef) fun p => ?_
    constructor
    · rintro ⟨hp, v, ⟨-, hHv⟩, hv⟩
      refine ⟨hp, ?_⟩
      show dcp (H p.1.1 (cpt p.1.2)) = p.2
      rw [hHv]; exact hv
    · rintro ⟨hp, hpe⟩
      refine ⟨hp, H p.1.1 (cpt p.1.2), ⟨⟨hp.1, hp.2.1.trans_le hqq,
        hK' p.1.2 hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2, hp.2.2.2.1, hp.2.2.2.2.trans_le hqq⟩, rfl⟩, hpe⟩

end SemialgMoments.Families.OMin
