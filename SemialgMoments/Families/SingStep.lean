module

public import SemialgMoments.Families.SingSmooth
public import SemialgMoments.Families.SingTools

/-!
# One homotopy step, modulo degenerate chains

Relative cycles of `(S, D ∩ S)` modulo degenerate chains (`RelD`): the boundary is `d + δ` with `d`
in `D ∩ S` and `δ` degenerate. For an operator `G` on cubes commuting with faces and a retraction
`R : PRetr 𝔇 S V`, the straight-line homotopy from `c` to `G c`, followed by `R.π`, gives

**`homStep_succ`**, **`homStep_zero`**: `[Z] = [π (G Z)]` in `H_q(S, D ∩ S)`, and `π (G Z)` is again
a relative cycle modulo degenerate chains, with boundary `π (G d) + π (G δ)`.
-/

@[expose] public section
noncomputable section

open Set Filter Topology Metric

namespace SemialgMoments.ArithVar.VarN.RayTop.Sing

open CubeDatum TrivChains SemialgMoments.Families.Bern CubHom

variable {N q : ℕ}

/-- `c` and `c'` are degenerate in the same coordinate. -/
def DegenSame (c c' : Cub q N) : Prop :=
  ∃ j : Fin q, (∀ x t, c (Function.update x j t) = c x) ∧ (∀ x t, c' (Function.update x j t) = c' x)

/-- Continuous degenerate chains in `S`. -/
def DgC (S : Set (Fin N → ℂ)) (δ : Chain q N) : Prop := ∀ c ∈ δ.support, GoodS S c ∧ Degen c

theorem dgC_zero (S : Set (Fin N → ℂ)) : DgC S (0 : Chain q N) := fun c hc => by simp at hc

variable {𝔇 : CubeDatum}

variable (𝔇) in
/-- **Continuous relative cycles of `(S, D ∩ S)` modulo degenerate chains.** -/
def RelD : (q : ℕ) → Chain q 𝔇.N → Set (Fin 𝔇.N → ℂ) → Prop
  | 0, Z, S => SuppInC Z S
  | _ + 1, Z, S => SuppInC Z S ∧ ∃ d δ, bdry Z = d + δ ∧ SuppInC d (𝔇.D ∩ S) ∧ DgC S δ

theorem RelD.supp {Z : Chain q 𝔇.N} {S : Set (Fin 𝔇.N → ℂ)} (h : RelD 𝔇 q Z S) : SuppInC Z S := by
  cases q with
  | zero => exact h
  | succ q => exact h.1

theorem goodS_inter_comm {S T : Set (Fin N → ℂ)} {c : Cub q N} (h : GoodS (T ∩ S) c) :
    GoodS (S ∩ T) c := ⟨h.1, fun x hx => (h.2 x hx).symm⟩

/-- **Restriction of a relative cycle modulo degenerate chains.** -/
theorem ΦS_relD {Z : Chain q 𝔇.N} {S : Set (Fin 𝔇.N → ℂ)} (h : RelD 𝔇 q Z S) :
    ΦS S Z ∈ ZS S 𝔇.D q := by
  cases q with
  | zero => exact Submodule.mem_top
  | succ q =>
    obtain ⟨hZ, d, δ, hbd, hd, hδ⟩ := h
    show bd (ΦS S Z) ∈ chA (Tsub S 𝔇.D) q ⊔ Dg q ↥S
    rw [← ΦS_bdry hZ, hbd, map_add]
    exact Submodule.add_mem_sup (ΦS_mem_chA fun c hc => goodS_inter_comm (hd c hc))
      (ΦS_mem_Dg hδ)

/-- Push-forward by a map which is the identity on the values of the cubes. -/
theorem ΦS_push_of_eqOn' {S : Set (Fin N → ℂ)} {Z : Chain q N} {f : (Fin N → ℂ) → (Fin N → ℂ)}
    (hf : ∀ c ∈ Z.support, ∀ x ∈ cube q, f (c x) = c x) :
    ΦS S (TrivChains.push f Z) = ΦS S Z := by
  rw [show ΦS S (TrivChains.push f Z) = ((ΦS S).comp (TrivChains.push f)) Z from rfl,
    sum_single_supportS Z, sum_single_supportS Z (ΦS S)]
  refine Finset.sum_congr rfl fun c hc => ?_
  rw [AddMonoidHom.comp_apply, TrivChains.push_single, ΦS_single, ΦS_single]
  congr 1
  exact resQS_congr fun x hx => hf c hc x hx

/-! ## The homotopy cubes -/

variable {S V : Set (Fin 𝔇.N → ℂ)}

theorem continuousOn_homCube {G : Cub q 𝔇.N → Cub q 𝔇.N} (π : (Fin 𝔇.N → ℂ) → (Fin 𝔇.N → ℂ))
    (hπ : Continuous π) {c : Cub q 𝔇.N} (hc : ContinuousOn c (cube q))
    (hGc : ContinuousOn (G c) (cube q)) : ContinuousOn (homCube G π c) (cube (q + 1)) := by
  have h1 : Continuous fun v : Fin (q + 1) → ℝ => v 0 := continuous_apply 0
  have h2 : Continuous fun v : Fin (q + 1) → ℝ => Fin.tail v :=
    continuous_pi fun m => continuous_apply m.succ
  have hc2 : ContinuousOn (fun v : Fin (q + 1) → ℝ => c (Fin.tail v)) (cube (q + 1)) :=
    hc.comp h2.continuousOn fun v hv => tail_mem_cube hv
  have hb2 : ContinuousOn (fun v : Fin (q + 1) → ℝ => G c (Fin.tail v)) (cube (q + 1)) :=
    hGc.comp h2.continuousOn fun v hv => tail_mem_cube hv
  exact hπ.comp_continuousOn
    (((continuous_const.sub h1).continuousOn.smul hc2).add (h1.continuousOn.smul hb2))

theorem homCube_apply (G : Cub q 𝔇.N → Cub q 𝔇.N) (π : (Fin 𝔇.N → ℂ) → (Fin 𝔇.N → ℂ))
    (c : Cub q 𝔇.N) (v : Fin (q + 1) → ℝ) :
    homCube G π c v = π ((1 - v 0) • c (Fin.tail v) + v 0 • G c (Fin.tail v)) := rfl

theorem degen_homCube {G : Cub q 𝔇.N → Cub q 𝔇.N} (π : (Fin 𝔇.N → ℂ) → (Fin 𝔇.N → ℂ))
    {c : Cub q 𝔇.N} (h : DegenSame c (G c)) : Degen (homCube G π c) := by
  obtain ⟨j, hc, hG⟩ := h
  refine ⟨j.succ, fun v t => ?_⟩
  have h0 : (Function.update v j.succ t) 0 = v 0 := by
    rw [Function.update_of_ne (Fin.succ_ne_zero j).symm]
  have ht : Fin.tail (Function.update v j.succ t) = Function.update (Fin.tail v) j t := by
    funext m
    simp only [Fin.tail]
    by_cases hm : m = j
    · subst hm; simp
    · rw [Function.update_of_ne (fun h => hm (Fin.succ_injective _ h)),
        Function.update_of_ne hm]
      rfl
  rw [homCube_apply, homCube_apply, h0, ht, hc, hG]

theorem degen_comp {c : Cub q N} (f : (Fin N → ℂ) → (Fin N → ℂ)) (h : Degen c) : Degen (f ∘ c) := by
  obtain ⟨j, hj⟩ := h
  exact ⟨j, fun x t => by simp only [Function.comp_apply, hj]⟩

theorem degenSame_left {c c' : Cub q N} (h : DegenSame c c') : Degen c' := by
  obtain ⟨j, -, h'⟩ := h; exact ⟨j, h'⟩

/-! ## The step -/

/-- **One homotopy step in positive degree.** -/
theorem homStep_succ (R : PRetr 𝔇 S V) (hSY : S ⊆ 𝔇.Y)
    (G : ∀ {p : ℕ}, Cub p 𝔇.N → Cub p 𝔇.N)
    (hG : ∀ {p : ℕ} (c : Cub (p + 1) 𝔇.N) (i : Fin (p + 1)) (b : Bool),
      face i (TrivChains.ev b) (G c) = G (face i (TrivChains.ev b) c))
    {p : ℕ} {W : Chain (p + 1) 𝔇.N} {d δ : Chain p 𝔇.N}
    (hW : SuppInC W S) (hbd : bdry W = d + δ) (hd : SuppInC d (𝔇.D ∩ S)) (hδ : DgC S δ)
    (hcont : ∀ {r : ℕ} (c : Cub r 𝔇.N), ContinuousOn c (cube r) → ContinuousOn (G c) (cube r))
    (hsegW : ∀ c ∈ W.support, ∀ x ∈ cube (p + 1), ∀ t ∈ Icc (0 : ℝ) 1,
      (1 - t) • c x + t • G c x ∈ V)
    (hsegd : ∀ c ∈ d.support, ∀ x ∈ cube p, ∀ t ∈ Icc (0 : ℝ) 1,
      (1 - t) • c x + t • G c x ∈ V ∧
        ∃ j ε, (ε = 0 ∨ ε = 1) ∧ 𝔇.z ((1 - t) • c x + t • G c x) j = ε)
    (hsegδ : ∀ c ∈ δ.support, (∀ x ∈ cube p, ∀ t ∈ Icc (0 : ℝ) 1,
      (1 - t) • c x + t • G c x ∈ V) ∧ DegenSame c (G c)) :
    ΦS S W - ΦS S (TrivChains.push R.π (opC G W)) ∈ relBnd (Tsub S 𝔇.D) (p + 1) ∧
    SuppInC (TrivChains.push R.π (opC G W)) S ∧
    bdry (TrivChains.push R.π (opC G W)) =
      TrivChains.push R.π (opC G d) + TrivChains.push R.π (opC G δ) ∧
    SuppInC (TrivChains.push R.π (opC G d)) (𝔇.D ∩ S) ∧
    DgC S (TrivChains.push R.π (opC G δ)) := by
  classical
  have hπc := R.smooth.continuous
  have hmemS : ∀ y ∈ V, R.π y ∈ S := R.mem
  have hface : ∀ y ∈ V, (∃ j ε, (ε = 0 ∨ ε = 1) ∧ 𝔇.z y j = ε) → R.π y ∈ 𝔇.D ∩ S := by
    rintro y hy ⟨j, ε, hε, hz⟩
    exact ⟨mem_D_of_face (hSY (hmemS y hy)) hε (R.face y hy j ε hε hz), hmemS y hy⟩
  have h1 : ∀ {r : ℕ} (c : Cub r 𝔇.N) (x : Fin r → ℝ), (1 - (1 : ℝ)) • c x + (1 : ℝ) • G c x = G c x :=
    fun c x => by simp
  have h0 : ∀ {r : ℕ} (c : Cub r 𝔇.N) (x : Fin r → ℝ), (1 - (0 : ℝ)) • c x + (0 : ℝ) • G c x = c x :=
    fun c x => by simp
  have hI1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hI0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- the homotopy
    have hP : ΦS S (TrivChains.push R.π W) = ΦS S W := ΦS_push_of_eqOn' fun c hc x hx => by
      have hV := hsegW c hc x hx 0 hI0
      rw [h0] at hV
      exact R.id _ hV ((hW c hc).2 x hx)
    have hrel := bdry_homChain G hG R.π W
    have heq : TrivChains.push R.π W - TrivChains.push R.π (opC G W) =
        bdry (homChain G R.π W) + homChain G R.π d + homChain G R.π δ := by
      rw [hrel, hbd, map_add]; abel
    rw [← hP, ← map_sub, heq]
    refine ΦS_relBnd ?_ ?_ ?_
    · intro c' hc'
      obtain ⟨c, hc, rfl⟩ := mem_support_homChain hc'
      exact ⟨continuousOn_homCube R.π hπc (hW c hc).1 (hcont c (hW c hc).1), fun v hv =>
        hmemS _ (hsegW c hc _ (tail_mem_cube hv) _ (zero_mem_Icc_of_cube hv))⟩
    · intro c' hc'
      obtain ⟨c, hc, rfl⟩ := mem_support_homChain hc'
      refine ⟨continuousOn_homCube R.π hπc (hd c hc).1 (hcont c (hd c hc).1), fun v hv => ?_⟩
      have := hsegd c hc _ (tail_mem_cube hv) _ (zero_mem_Icc_of_cube hv)
      exact (hface _ this.1 this.2).symm
    · intro c' hc'
      obtain ⟨c, hc, rfl⟩ := mem_support_homChain hc'
      refine ⟨⟨continuousOn_homCube R.π hπc (hδ c hc).1.1 (hcont c (hδ c hc).1.1), fun v hv =>
        hmemS _ ((hsegδ c hc).1 _ (tail_mem_cube hv) _ (zero_mem_Icc_of_cube hv))⟩,
        degen_homCube R.π (hsegδ c hc).2⟩
  · intro c' hc'
    obtain ⟨c₁, hc₁, rfl⟩ := mem_support_push hc'
    obtain ⟨c, hc, rfl⟩ := mem_support_opC hc₁
    refine ⟨hπc.comp_continuousOn (hcont c (hW c hc).1), fun x hx => hmemS _ ?_⟩
    simpa [h1] using hsegW c hc x hx 1 hI1
  · rw [← push_bdry, bdry_opC G hG, hbd, map_add, map_add]
  · intro c' hc'
    obtain ⟨c₁, hc₁, rfl⟩ := mem_support_push hc'
    obtain ⟨c, hc, rfl⟩ := mem_support_opC hc₁
    refine ⟨hπc.comp_continuousOn (hcont c (hd c hc).1), fun x hx => ?_⟩
    have := hsegd c hc x hx 1 hI1
    rw [h1] at this
    exact hface _ this.1 this.2
  · intro c' hc'
    obtain ⟨c₁, hc₁, rfl⟩ := mem_support_push hc'
    obtain ⟨c, hc, rfl⟩ := mem_support_opC hc₁
    refine ⟨⟨hπc.comp_continuousOn (hcont c (hδ c hc).1.1), fun x hx => hmemS _ ?_⟩,
      degen_comp R.π (degenSame_left (hsegδ c hc).2)⟩
    have := (hsegδ c hc).1 x hx 1 hI1
    rwa [h1] at this

/-- **One homotopy step in degree `0`.** -/
theorem homStep_zero (R : PRetr 𝔇 S V) (G : Cub 0 𝔇.N → Cub 0 𝔇.N) {W : Chain 0 𝔇.N}
    (hW : SuppInC W S)
    (hcont : ∀ (c : Cub 0 𝔇.N), ContinuousOn c (cube 0) → ContinuousOn (G c) (cube 0))
    (hsegW : ∀ c ∈ W.support, ∀ x ∈ cube 0, ∀ t ∈ Icc (0 : ℝ) 1,
      (1 - t) • c x + t • G c x ∈ V) :
    ΦS S W - ΦS S (TrivChains.push R.π (opC G W)) ∈ relBnd (Tsub S 𝔇.D) 0 ∧
    SuppInC (TrivChains.push R.π (opC G W)) S := by
  classical
  have hπc := R.smooth.continuous
  have hI1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hI0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  refine ⟨?_, ?_⟩
  · have hP : ΦS S (TrivChains.push R.π W) = ΦS S W := ΦS_push_of_eqOn' fun c hc x hx => by
      have hV := hsegW c hc x hx 0 hI0
      simp only [sub_zero, one_smul, zero_smul, add_zero] at hV
      exact R.id _ hV ((hW c hc).2 x hx)
    have heq : TrivChains.push R.π W - TrivChains.push R.π (opC G W) =
        bdry (homChain G R.π W) + 0 + 0 := by
      rw [bdry_homChain0, add_zero, add_zero]
    rw [← hP, ← map_sub, heq]
    refine ΦS_relBnd ?_ (fun c hc => by simp at hc) (fun c hc => by simp at hc)
    intro c' hc'
    obtain ⟨c, hc, rfl⟩ := mem_support_homChain hc'
    exact ⟨continuousOn_homCube R.π hπc (hW c hc).1 (hcont c (hW c hc).1), fun v hv =>
      R.mem _ (hsegW c hc _ (tail_mem_cube hv) _ (zero_mem_Icc_of_cube hv))⟩
  · intro c' hc'
    obtain ⟨c₁, hc₁, rfl⟩ := mem_support_push hc'
    obtain ⟨c, hc, rfl⟩ := mem_support_opC hc₁
    refine ⟨hπc.comp_continuousOn (hcont c (hW c hc).1), fun x hx => R.mem _ ?_⟩
    simpa using hsegW c hc x hx 1 hI1

end SemialgMoments.ArithVar.VarN.RayTop.Sing
