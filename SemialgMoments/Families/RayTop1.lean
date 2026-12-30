module

public import SemialgMoments.Families.WKOS4

/-!
# Transport on rays, I: continuous relative homology

Continuous cubical chains and continuous relative homology `HomC S T Z Z'`
(`Z - Z' = ∂e + d`, `e` continuous in `S`, `d` continuous in `T`). It is reflexive, symmetric
and transitive, it is preserved by push-forward along continuous maps (`HomC.push`), and maps
homotopic through maps preserving `(S, T)` push a relative cycle to homologous ones
(`homC_homotopy`, via the prism formula `bdry_prism`).
-/

@[expose] public section
noncomputable section

open Set Filter Topology

namespace SemialgMoments.ArithVar.VarN.RayTop

open TrivChains

variable {q N : ℕ}

/-- All cubes of `Z` are continuous on `[0,1]^q` and map it into `S`. -/
def SuppInC (Z : Chain q N) (S : Set (Fin N → ℂ)) : Prop :=
  ∀ c ∈ Z.support, ContinuousOn c (cube q) ∧ ∀ x ∈ cube q, c x ∈ S

/-- `Z` is a continuous relative cycle of `(S, T)`. -/
def RelCycC : (q : ℕ) → Chain q N → Set (Fin N → ℂ) → Set (Fin N → ℂ) → Prop
  | 0, Z, S, _ => SuppInC Z S
  | _ + 1, Z, S, T => SuppInC Z S ∧ SuppInC (bdry Z) T

/-- Continuous relative homology in `(S, T)`. -/
def HomC (S T : Set (Fin N → ℂ)) (Z Z' : Chain q N) : Prop :=
  ∃ (e : Chain (q + 1) N) (d : Chain q N), SuppInC e S ∧ SuppInC d T ∧ Z - Z' = bdry e + d

theorem suppInC_zero (S : Set (Fin N → ℂ)) : SuppInC (0 : Chain q N) S := by
  intro c hc; simp at hc

theorem suppInC_add {Z Z' : Chain q N} {S : Set (Fin N → ℂ)} (h : SuppInC Z S)
    (h' : SuppInC Z' S) : SuppInC (Z + Z') S := by
  classical
  intro c hc
  rcases Finset.mem_union.1 (Finsupp.support_add hc) with hc | hc
  exacts [h c hc, h' c hc]

theorem suppInC_neg {Z : Chain q N} {S : Set (Fin N → ℂ)} (h : SuppInC Z S) :
    SuppInC (-Z) S := by
  intro c hc; rw [Finsupp.support_neg] at hc; exact h c hc

theorem suppInC_sub {Z Z' : Chain q N} {S : Set (Fin N → ℂ)} (h : SuppInC Z S)
    (h' : SuppInC Z' S) : SuppInC (Z - Z') S := by
  rw [sub_eq_add_neg]; exact suppInC_add h (suppInC_neg h')

theorem suppInC_mono {Z : Chain q N} {S T : Set (Fin N → ℂ)} (h : SuppInC Z S) (hST : S ⊆ T) :
    SuppInC Z T := fun c hc => ⟨(h c hc).1, fun x hx => hST ((h c hc).2 x hx)⟩

theorem suppInC_of_suppIn {Z : Chain q N} {S : Set (Fin N → ℂ)} (h : SuppIn Z S) :
    SuppInC Z S := fun c hc => ⟨(h c hc).1.continuous.continuousOn, (h c hc).2⟩

theorem suppInC_single {c : Cub q N} {n : ℤ} {S : Set (Fin N → ℂ)}
    (hc : ContinuousOn c (cube q)) (hS : ∀ x ∈ cube q, c x ∈ S) :
    SuppInC (Finsupp.single c n) S := by
  intro c' hc'
  have := Finsupp.support_single_subset hc'
  rw [Finset.mem_singleton] at this
  subst this; exact ⟨hc, hS⟩

theorem suppInC_sum {ι : Type*} (s : Finset ι) {Z : ι → Chain q N} {S : Set (Fin N → ℂ)}
    (h : ∀ i ∈ s, SuppInC (Z i) S) : SuppInC (∑ i ∈ s, Z i) S := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using suppInC_zero S
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact suppInC_add (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem suppInC_zsmul {Z : Chain q N} {S : Set (Fin N → ℂ)} (h : SuppInC Z S) (n : ℤ) :
    SuppInC (n • Z) S := fun c hc => h c (Finsupp.support_smul hc)

theorem continuousOn_face {c : Cub (q + 1) N} (hc : ContinuousOn c (cube (q + 1)))
    (i : Fin (q + 1)) {ε : ℝ} (hε : ε ∈ Icc (0 : ℝ) 1) : ContinuousOn (face i ε c) (cube q) := by
  have hl : Continuous fun x : Fin q → ℝ => (Fin.insertNth i ε x : Fin (q + 1) → ℝ) := by
    refine continuous_pi fun m => ?_
    rcases Fin.eq_self_or_eq_succAbove i m with rfl | ⟨m₁, rfl⟩
    · simp only [Fin.insertNth_apply_same]; exact continuous_const
    · simp only [Fin.insertNth_apply_succAbove]; exact continuous_apply m₁
  exact hc.comp hl.continuousOn fun x hx => insertNth_mem_cube i hε hx

/-- The boundary of a continuous chain in `S` is continuous in `S`. -/
theorem suppInC_bdry {Z : Chain (q + 1) N} {S : Set (Fin N → ℂ)} (h : SuppInC Z S) :
    SuppInC (bdry Z) S := by
  intro c' hc'
  obtain ⟨c, hc, i, b, rfl⟩ := mem_support_bdry hc'
  exact ⟨continuousOn_face (h c hc).1 i (ev_mem b),
    fun x hx => (h c hc).2 _ (insertNth_mem_cube i (ev_mem b) hx)⟩

theorem HomC.refl (S T : Set (Fin N → ℂ)) (Z : Chain q N) : HomC S T Z Z :=
  ⟨0, 0, suppInC_zero S, suppInC_zero T, by simp⟩

theorem HomC.symm {S T : Set (Fin N → ℂ)} {Z Z' : Chain q N} (h : HomC S T Z Z') :
    HomC S T Z' Z := by
  obtain ⟨e, d, he, hd, h⟩ := h
  refine ⟨-e, -d, suppInC_neg he, suppInC_neg hd, ?_⟩
  rw [map_neg, ← neg_add, ← h, neg_sub]

theorem HomC.trans {S T : Set (Fin N → ℂ)} {Z Z' Z'' : Chain q N} (h : HomC S T Z Z')
    (h' : HomC S T Z' Z'') : HomC S T Z Z'' := by
  obtain ⟨e, d, he, hd, h⟩ := h
  obtain ⟨e', d', he', hd', h'⟩ := h'
  refine ⟨e + e', d + d', suppInC_add he he', suppInC_add hd hd', ?_⟩
  rw [map_add, show Z - Z'' = (Z - Z') + (Z' - Z'') by abel, h, h']; abel

theorem HomC.mono {S T S' T' : Set (Fin N → ℂ)} {Z Z' : Chain q N} (h : HomC S T Z Z')
    (hS : S ⊆ S') (hT : T ⊆ T') : HomC S' T' Z Z' := by
  obtain ⟨e, d, he, hd, h⟩ := h
  exact ⟨e, d, suppInC_mono he hS, suppInC_mono hd hT, h⟩

theorem suppInC_push {Z : Chain q N} {S T : Set (Fin N → ℂ)} (h : SuppInC Z S)
    {f : (Fin N → ℂ) → (Fin N → ℂ)} (hf : ContinuousOn f S) (hfST : ∀ y ∈ S, f y ∈ T) :
    SuppInC (push f Z) T := by
  intro c' hc'
  obtain ⟨c, hc, rfl⟩ := mem_support_push hc'
  exact ⟨hf.comp (h c hc).1 (h c hc).2, fun x hx => hfST _ ((h c hc).2 x hx)⟩

/-- Push-forward along a continuous map of pairs preserves continuous relative homology. -/
theorem HomC.push {S T S' T' : Set (Fin N → ℂ)} {Z Z' : Chain q N} (h : HomC S T Z Z')
    {f : (Fin N → ℂ) → (Fin N → ℂ)} (hf : ContinuousOn f S) (hTS : T ⊆ S)
    (hfS : ∀ y ∈ S, f y ∈ S') (hfT : ∀ y ∈ T, f y ∈ T') :
    HomC S' T' (TrivChains.push f Z) (TrivChains.push f Z') := by
  obtain ⟨e, d, he, hd, h⟩ := h
  refine ⟨TrivChains.push f e, TrivChains.push f d, suppInC_push he hf hfS,
    suppInC_push hd (hf.mono hTS) hfT, ?_⟩
  rw [← map_sub, h, map_add, push_bdry]

theorem suppInC_prism {Z : Chain q N} {S T : Set (Fin N → ℂ)} (h : SuppInC Z S)
    {H : ℝ → (Fin N → ℂ) → (Fin N → ℂ)}
    (hH : ContinuousOn (fun p : ℝ × (Fin N → ℂ) => H p.1 p.2) (Icc (0 : ℝ) 1 ×ˢ S))
    (hHST : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ S, H t y ∈ T) : SuppInC (prism H Z) T := by
  intro c' hc'
  obtain ⟨c, hc, rfl⟩ := mem_support_prism hc'
  refine ⟨?_, fun v hv => hHST _ (zero_mem_Icc_of_cube hv) _ ((h c hc).2 _ (tail_mem_cube hv))⟩
  have h1 : Continuous fun v : Fin (q + 1) → ℝ => v 0 := continuous_apply 0
  have h2 : Continuous fun v : Fin (q + 1) → ℝ => Fin.tail v :=
    continuous_pi fun m => continuous_apply m.succ
  have hc2 : ContinuousOn (fun v : Fin (q + 1) → ℝ => c (Fin.tail v)) (cube (q + 1)) :=
    (h c hc).1.comp h2.continuousOn fun v hv => tail_mem_cube hv
  exact hH.comp (h1.continuousOn.prodMk hc2) fun v hv =>
    ⟨zero_mem_Icc_of_cube hv, (h c hc).2 _ (tail_mem_cube hv)⟩

/-- **Homotopy invariance.** A homotopy `H` through maps of pairs `(S, T) → (S', T')` pushes a
continuous relative cycle to homologous relative cycles. -/
theorem homC_homotopy {Z : Chain (q + 1) N} {S T S' T' : Set (Fin N → ℂ)} (hZ : SuppInC Z S)
    (hbZ : SuppInC (bdry Z) T) (hTS : T ⊆ S) {H : ℝ → (Fin N → ℂ) → (Fin N → ℂ)}
    (hH : ContinuousOn (fun p : ℝ × (Fin N → ℂ) => H p.1 p.2) (Icc (0 : ℝ) 1 ×ˢ S))
    (hHS : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ S, H t y ∈ S')
    (hHT : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ T, H t y ∈ T') :
    HomC S' T' (TrivChains.push (H 0) Z) (TrivChains.push (H 1) Z) := by
  refine ⟨prism H Z, prism H (bdry Z), suppInC_prism hZ hH hHS,
    suppInC_prism hbZ (hH.mono (prod_mono subset_rfl hTS)) hHT, ?_⟩
  rw [bdry_prism]; abel

end SemialgMoments.ArithVar.VarN.RayTop
