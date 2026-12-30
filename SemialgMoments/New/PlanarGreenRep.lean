module

public import SemialgMoments.New.BranchClaimOneVarFinal

/-!
# Moment sequences of one-variable semialgebraic pairs

`OneVarRep M`: the sequence `M : ℕ → ℂ` is the moment sequence of a `SemialgPair` all of whose
terms have dimension `≤ 1`.  The class is closed under `0`, `+`, finite sums and multiplication by
algebraic constants, and contains `m ↦ ∫ f^m g` for semialgebraic `f, g : ℝ → ℂ`.
-/

open MeasureTheory Set Filter Topology
open OAI.NumberTheory.Transcendence

@[expose] public section
noncomputable section

namespace SemialgMoments.Planar

open Problem26

/-- A single term of dimension `≤ 1` of a semialgebraic pair. -/
structure Term where
  /-- dimension -/
  n : ℕ
  /-- observable -/
  f : (Fin n → ℝ) → ℂ
  /-- density -/
  g : (Fin n → ℝ) → ℂ
  hn : n ≤ 1
  hf : SemialgFun f
  hg : SemialgFun g
  hint : ∀ m : ℕ, Integrable (fun x => f x ^ m * g x)

/-- The moments of a term. -/
def Term.moment (T : Term) (m : ℕ) : ℂ := ∫ x, T.f x ^ m * T.g x

/-- `M` is the moment sequence of a semialgebraic pair with all dimensions `≤ 1`. -/
def OneVarRep (M : ℕ → ℂ) : Prop := ∃ P : SemialgPair, (∀ i, P.N i ≤ 1) ∧ P.moment = M

theorem oneVarRep_iff {M : ℕ → ℂ} :
    OneVarRep M ↔ ∃ (r : ℕ) (T : Fin r → Term), M = fun m => ∑ i, (T i).moment m := by
  constructor
  · rintro ⟨P, hN, rfl⟩
    exact ⟨P.r, fun i => ⟨P.N i, P.f i, P.g i, hN i, P.semialg_f i, P.semialg_g i,
      P.integrable i⟩, rfl⟩
  · rintro ⟨r, T, rfl⟩
    exact ⟨⟨r, fun i => (T i).n, fun i => (T i).f, fun i => (T i).g, fun i => (T i).hf,
      fun i => (T i).hg, fun i => (T i).hint⟩, fun i => (T i).hn, rfl⟩

theorem OneVarRep.of_term (T : Term) : OneVarRep T.moment :=
  oneVarRep_iff.2 ⟨1, fun _ => T, by funext m; simp⟩

theorem OneVarRep.zero : OneVarRep (fun _ => 0) :=
  oneVarRep_iff.2 ⟨0, Fin.elim0, by funext m; simp⟩

theorem OneVarRep.add {M M' : ℕ → ℂ} (h : OneVarRep M) (h' : OneVarRep M') :
    OneVarRep (fun m => M m + M' m) := by
  obtain ⟨r, T, rfl⟩ := oneVarRep_iff.1 h
  obtain ⟨r', T', rfl⟩ := oneVarRep_iff.1 h'
  refine oneVarRep_iff.2 ⟨r + r', Fin.append T T', ?_⟩
  funext m
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right]

theorem OneVarRep.congr {M M' : ℕ → ℂ} (h : OneVarRep M) (e : ∀ m, M m = M' m) :
    OneVarRep M' := by
  have : M = M' := funext e
  rwa [← this]

theorem OneVarRep.sum {ι : Type*} (s : Finset ι) {M : ι → ℕ → ℂ}
    (h : ∀ i ∈ s, OneVarRep (M i)) : OneVarRep (fun m => ∑ i ∈ s, M i m) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using OneVarRep.zero
  | insert a s ha ih =>
    refine ((h a (Finset.mem_insert_self a s)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))).congr fun m => ?_
    rw [Finset.sum_insert ha]

/-- Multiplication by an algebraic constant. -/
def Term.smul (T : Term) {c : ℂ} (hc : c ∈ KZ.Qbar) : Term where
  n := T.n
  f := T.f
  g := fun x => c * T.g x
  hn := T.hn
  hf := T.hf
  hg := by
    have h1 := semialgFun_iff.1 T.hg
    have h2 : Geo.SA ∅ (fun _ : Fin T.n → ℝ => c) := sa_qbar hc
    rw [semialgFun_iff]
    sadef
  hint := fun m => by
    have := (T.hint m).const_mul c
    refine this.congr (Eventually.of_forall fun x => ?_)
    simp only; ring

theorem OneVarRep.const_mul {M : ℕ → ℂ} (h : OneVarRep M) {c : ℂ} (hc : c ∈ KZ.Qbar) :
    OneVarRep (fun m => c * M m) := by
  obtain ⟨r, T, rfl⟩ := oneVarRep_iff.1 h
  refine oneVarRep_iff.2 ⟨r, fun i => (T i).smul hc, ?_⟩
  funext m
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Term.moment, Term.smul]
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only; ring

theorem OneVarRep.neg {M : ℕ → ℂ} (h : OneVarRep M) : OneVarRep (fun m => -M m) :=
  (h.const_mul (c := -1) (neg_mem (one_mem _))).congr fun m => by ring

theorem OneVarRep.sub {M M' : ℕ → ℂ} (h : OneVarRep M) (h' : OneVarRep M') :
    OneVarRep (fun m => M m - M' m) :=
  (h.add h'.neg).congr fun m => by ring

/-- The moments of a semialgebraic pair on the line. -/
theorem OneVarRep.real {f g : ℝ → ℂ} (hf : Geo.SA ∅ f) (hg : Geo.SA ∅ g)
    (hint : ∀ m : ℕ, Integrable (fun x => f x ^ m * g x)) :
    OneVarRep (fun m => ∫ x, f x ^ m * g x) := by
  have mp := volume_preserving_funUnique (Fin 1) ℝ
  set e := MeasurableEquiv.funUnique (Fin 1) ℝ with he
  have hsa : ∀ {h : ℝ → ℂ}, Geo.SA ∅ h → SemialgFun (fun v : Fin 1 → ℝ => h (e v)) := by
    intro h hh
    rw [semialgFun_iff]
    exact hh.comp (Geo.SA.self.app _)
  refine (OneVarRep.of_term ⟨1, fun v => f (e v), fun v => g (e v), le_rfl, hsa hf, hsa hg,
    fun m => ?_⟩).congr fun m => ?_
  · exact (mp.integrable_comp_emb e.measurableEmbedding).2 (hint m)
  · exact mp.integral_comp' (fun y => f y ^ m * g y)

/-- A term of dimension `≤ 1` of a semialgebraic pair. -/
theorem OneVarRep.of_pair (P : SemialgPair) (i : Fin P.r) (h : P.N i ≤ 1) :
    OneVarRep (fun m => ∫ x, P.f i x ^ m * P.g i x) :=
  OneVarRep.of_term ⟨P.N i, P.f i, P.g i, h, P.semialg_f i, P.semialg_g i, P.integrable i⟩

end SemialgMoments.Planar

end
end
