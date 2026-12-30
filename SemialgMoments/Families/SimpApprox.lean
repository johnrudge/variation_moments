module

public import SemialgMoments.Families.FaceCollapse

/-!
# Simplicial approximation through a semialgebraic chart

A `Chart 𝔇 S V` of a set `S ⊆ ℂ^N` is a continuous `L : S → Δ_V` with a semialgebraic left inverse
`Ψ` (continuous on `L(S)`) such that `L(S)` and each `L(S ∩ {z_i = ε})` are closed under passing to
points of the simplex with smaller support (the *carrier property*; it holds for a triangulation).

**`approx_chart`**: a smooth relative cycle `Z₁` in `S ⊆ F_s` whose boundary is grid face-adapted at
level `k` is `HomCFK k`-homologous to the semialgebraic (over `∅`) relative cycle
`Z₃ = Ψ ∘ hint(vtx ∘ Z₁)`, whose boundary is again grid face-adapted at level `k`. Here `hint` is
the piecewise multilinear interpolation of the vertex map `vtx` chosen by a Lebesgue number, so that
`hint` lies in the closed carrier of `L ∘ c` (the star condition `Star`).
-/

@[expose] public section
noncomputable section

open Set Filter Topology Metric
open OAI.NumberTheory.Transcendence.Geo OAI.NumberTheory.Transcendence.Geo.SA

namespace SemialgMoments.ArithVar.VarN.RayTop

open CubeDatum TrivChains TrivHyp SemialgMoments.Families.Bern

/-- The standard simplex in `V → ℝ`. -/
def StdSimplex (V : Type) [Fintype V] : Set (V → ℝ) := {w | (∀ v, 0 ≤ w v) ∧ ∑ v, w v = 1}

/-- A semialgebraic chart of `S` by a simplex with the carrier property. -/
structure Chart (𝔇 : CubeDatum) (S : Set (Fin 𝔇.N → ℂ)) (V : Type) [Fintype V] (k : Set ℝ := ∅) where
  L : (Fin 𝔇.N → ℂ) → V → ℝ
  Ψ : (V → ℝ) → Fin 𝔇.N → ℂ
  contL : ContinuousOn L S
  contΨ : ContinuousOn Ψ (L '' S)
  inv : ∀ y ∈ S, Ψ (L y) = y
  simplex : ∀ y ∈ S, L y ∈ StdSimplex V
  carrier : ∀ y ∈ S, ∀ w ∈ StdSimplex V, (∀ v, 0 < w v → 0 < L y v) → w ∈ L '' S
  carrierF : ∀ (i : Fin (𝔇.q + 1)) (ε : ℂ), (ε = 0 ∨ ε = 1) → ∀ y ∈ S, 𝔇.z y i = ε →
    ∀ w ∈ StdSimplex V, (∀ v, 0 < w v → 0 < L y v) → ∃ y' ∈ S, 𝔇.z y' i = ε ∧ L y' = w
  sa : SA k Ψ

variable {𝔇 : CubeDatum} {S : Set (Fin 𝔇.N → ℂ)} {V : Type} [Fintype V] {kp : Set ℝ} (C : Chart 𝔇 S V kp)

/-- Points of the simplex with support in that of `L y` map back into `S`, keeping faces. -/
theorem Chart.mem_of_supp {y : Fin 𝔇.N → ℂ} (hy : y ∈ S) {w : V → ℝ} (hw : w ∈ StdSimplex V)
    (hsupp : ∀ v, 0 < w v → 0 < C.L y v) :
    w ∈ C.L '' S ∧ C.Ψ w ∈ S ∧ ∀ (i : Fin (𝔇.q + 1)) (ε : ℂ), (ε = 0 ∨ ε = 1) → 𝔇.z y i = ε →
      𝔇.z (C.Ψ w) i = ε := by
  obtain ⟨y', hy', rfl⟩ := C.carrier y hy w hw hsupp
  refine ⟨⟨y', hy', rfl⟩, by rw [C.inv y' hy']; exact hy', fun i ε hε hi => ?_⟩
  obtain ⟨y'', hy'', hz, he⟩ := C.carrierF i ε hε y hy hi _ hw hsupp
  rw [← he, C.inv y'' hy'']; exact hz

/-! ## The interpolated vertex map -/

open Classical in
/-- Interpolation of the vertices `vtx (c (k / n))`. -/
def Gh (n : ℕ) (vtx : (Fin 𝔇.N → ℂ) → V) {p : ℕ} (c : Cub p 𝔇.N) : (Fin p → ℝ) → V → ℝ :=
  hint n (fun P => (Pi.single (vtx P) (1 : ℝ) : V → ℝ)) c

open Classical in
theorem Gh_apply (n : ℕ) (vtx : (Fin 𝔇.N → ℂ) → V) {p : ℕ} (c : Cub p 𝔇.N) (x : Fin p → ℝ)
    (v : V) : Gh n vtx c x v = ∑ k, Wh n k x * (if v = vtx (c (gp n k)) then 1 else 0) := by
  simp [Gh, hint, Finset.sum_apply, Pi.single_apply]

theorem face_Gh (n : ℕ) (hn : 0 < n) (vtx : (Fin 𝔇.N → ℂ) → V) {p : ℕ} (c : Cub (p + 1) 𝔇.N)
    (i : Fin (p + 1)) (b : Bool) :
    (fun x => Gh n vtx c (Fin.insertNth i (ev b) x)) = Gh n vtx (face i (ev b) c) :=
  face_hint n hn _ c i b

theorem continuous_Gh (n : ℕ) (vtx : (Fin 𝔇.N → ℂ) → V) {p : ℕ} (c : Cub p 𝔇.N) :
    Continuous (Gh n vtx c) :=
  continuous_hint n _ c

theorem sa_Wh {p : ℕ} (n : ℕ) (k : Fin p → Fin (n + 1)) : SA ∅ (Wh n k) := by
  unfold Wh hat; sadef

theorem sa_Gh (n : ℕ) (vtx : (Fin 𝔇.N → ℂ) → V) {p : ℕ} (c : Cub p 𝔇.N) :
    SA ∅ (Gh n vtx c) := by
  classical
  refine SA.pi fun v => ?_
  have h : (fun x => Gh n vtx c x v) =
      fun x => ∑ k, Wh n k x * (if v = vtx (c (gp n k)) then 1 else 0) := by
    funext x; exact Gh_apply n vtx c x v
  rw [h]
  refine SA.sum fun k _ => SA.mul (sa_Wh n k) ?_
  split_ifs
  · exact SA.one
  · exact SA.zero

/-! ## The star condition -/

/-- The star condition: `L(c x)` charges the vertex of every grid point near `x`. -/
def Star (n : ℕ) (vtx : (Fin 𝔇.N → ℂ) → V) {p : ℕ} (c : Cub p 𝔇.N) : Prop :=
  ContinuousOn c (cube p) ∧ (∀ x ∈ cube p, c x ∈ S) ∧
    ∀ x ∈ cube p, ∀ k, Wh n k x ≠ 0 → 0 < C.L (c x) (vtx (c (gp n k)))

variable {C}

theorem Star.face {n : ℕ} (hn : 0 < n) {vtx : (Fin 𝔇.N → ℂ) → V} {p : ℕ} {c : Cub (p + 1) 𝔇.N}
    (h : Star C n vtx c) (i : Fin (p + 1)) (b : Bool) : Star C n vtx (face i (ev b) c) := by
  obtain ⟨hc, hS, hst⟩ := h
  refine ⟨continuousOn_face hc i (ev_mem b),
    fun x hx => hS _ (insertNth_mem_cube i (ev_mem b) hx), fun x hx k hk => ?_⟩
  set ν : Fin (n + 1) := if b then Fin.last n else 0 with hν
  have hhat : hat n ν (ev b) = 1 := by
    cases b
    · simp [hν, ev, hat_zero]
    · simp [hν, ev, hat_one]
  have hgp : gp n (Fin.insertNth i ν k) = Fin.insertNth i (ev b) (gp n k) := by
    rw [gp_insertNth]
    congr 1
    cases b
    · simp [hν, ev]
    · simp [hν, ev, (Nat.cast_pos.2 hn).ne']
  have := hst _ (insertNth_mem_cube i (ev_mem b) hx) (Fin.insertNth i ν k) (by
    rw [Wh_insertNth, hhat, one_mul]; exact hk)
  simpa [VarN.face, hgp] using this

theorem Gh_mem {n : ℕ} (hn : 0 < n) {vtx : (Fin 𝔇.N → ℂ) → V} {p : ℕ} {c : Cub p 𝔇.N}
    (h : Star C n vtx c) {x : Fin p → ℝ} (hx : x ∈ cube p) :
    Gh n vtx c x ∈ StdSimplex V ∧ ∀ v, 0 < Gh n vtx c x v → 0 < C.L (c x) v := by
  classical
  refine ⟨⟨fun v => ?_, ?_⟩, fun v hv => ?_⟩
  · rw [Gh_apply]
    exact Finset.sum_nonneg fun k _ => mul_nonneg (Wh_nonneg _ _ _) (by split_ifs <;> norm_num)
  · simp only [Gh_apply]
    rw [Finset.sum_comm]
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    exact sum_Wh n hn hx
  · rw [Gh_apply] at hv
    by_contra hne
    refine hv.ne' (Finset.sum_eq_zero fun k _ => ?_)
    by_cases hk : Wh n k x = 0
    · simp [hk]
    · have := h.2.2 x hx k hk
      by_cases hvk : v = vtx (c (gp n k))
      · exact absurd (hvk ▸ this) hne
      · simp [hvk]

/-- The straight-line combination of `L ∘ c` and the interpolation. -/
theorem comb_mem {n : ℕ} (hn : 0 < n) {vtx : (Fin 𝔇.N → ℂ) → V} {p : ℕ} {c : Cub p 𝔇.N}
    (h : Star C n vtx c) {x : Fin p → ℝ} (hx : x ∈ cube p) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (1 - t) • C.L (c x) + t • Gh n vtx c x ∈ C.L '' S ∧
      C.Ψ ((1 - t) • C.L (c x) + t • Gh n vtx c x) ∈ S ∧
      ∀ (i : Fin (𝔇.q + 1)) (ε : ℂ), (ε = 0 ∨ ε = 1) → 𝔇.z (c x) i = ε →
        𝔇.z (C.Ψ ((1 - t) • C.L (c x) + t • Gh n vtx c x)) i = ε := by
  obtain ⟨⟨hG0, hG1⟩, hGs⟩ := Gh_mem hn h hx
  obtain ⟨hL0, hL1⟩ := C.simplex _ (h.2.1 x hx)
  have h1t : 0 ≤ 1 - t := by linarith [ht.2]
  refine C.mem_of_supp (h.2.1 x hx) ⟨fun v => ?_, ?_⟩ fun v hv => ?_
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg h1t (hL0 v)) (mul_nonneg ht.1 (hG0 v))
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hL1, hG1]
    ring
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hv
    by_contra hne
    have hLv : C.L (c x) v = 0 := le_antisymm (not_lt.1 hne) (hL0 v)
    have hGv : Gh n vtx c x v ≤ 0 := not_lt.1 fun hp => hne (hGs v hp)
    rw [hLv, mul_zero, zero_add] at hv
    nlinarith [ht.1]

/-! ## Existence of a vertex map with the star condition -/

theorem exists_starC [Nonempty V] {q : ℕ} {Z : Chain q 𝔇.N} (hZ : SuppInC Z S) :
    ∃ (n : ℕ) (vtx : (Fin 𝔇.N → ℂ) → V), 0 < n ∧ ∀ c ∈ Z.support, Star C n vtx c := by
  set K := chainImg Z with hK
  have hKc : IsCompact K := isCompact_chainImg (hZ)
  have hKS : K ⊆ S := chainImg_sub (hZ)
  have hO : ∀ v : V, ∃ O : Set (Fin 𝔇.N → ℂ), IsOpen O ∧
      (fun y => C.L y v) ⁻¹' Ioi 0 ∩ S = O ∩ S := fun v =>
    (_root_.continuousOn_iff'.1 ((continuous_apply v).comp_continuousOn C.contL)) _ isOpen_Ioi
  choose O hOo hOeq using hO
  have hcov : K ⊆ ⋃ v, O v := by
    intro y hy
    obtain ⟨h0, h1⟩ := C.simplex y (hKS hy)
    obtain ⟨v, hv⟩ : ∃ v, 0 < C.L y v := by
      by_contra hne
      push Not at hne
      have : ∑ v, C.L y v = 0 := Finset.sum_eq_zero fun v _ => le_antisymm (hne v) (h0 v)
      rw [h1] at this; exact one_ne_zero this
    have : y ∈ O v ∩ S := by rw [← hOeq]; exact ⟨hv, hKS hy⟩
    exact mem_iUnion.2 ⟨v, this.1⟩
  obtain ⟨δ, hδ, hball⟩ := lebesgue_number_lemma_of_metric hKc hOo hcov
  choose! vtx hvtx using hball
  -- uniform continuity of the finitely many cubes
  have hev : ∀ᶠ η in 𝓝[>] (0 : ℝ), 0 < η ∧ ∀ c ∈ Z.support, ∀ x ∈ cube q, ∀ x' ∈ cube q,
      dist x x' ≤ η → dist (c x) (c x') < δ := by
    refine (eventually_mem_nhdsWithin.mono fun η hη => hη).and ?_
    refine (Filter.eventually_all_finset _).2 fun c hc => ?_
    have hcc : ContinuousOn c (cube q) := (hZ c hc).1
    obtain ⟨ε, hε, hU⟩ := Metric.uniformContinuousOn_iff.1
      ((isCompact_Icc : IsCompact (cube q)).uniformContinuousOn_of_continuous hcc) δ hδ
    filter_upwards [Ioo_mem_nhdsGT hε] with η hη x hx x' hx' hd
    exact hU x hx x' hx' (lt_of_le_of_lt hd hη.2)
  obtain ⟨η, hη, hηc⟩ := hev.exists
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hη
  refine ⟨m + 1, vtx, Nat.succ_pos m, fun c hc => ⟨(hZ c hc).1,
    fun x hx => hKS (mem_chainImg hc hx), fun x hx k hk => ?_⟩⟩
  have hgp := gp_mem_cube (m + 1) (Nat.succ_pos m) k
  have hd : dist x (gp (m + 1) k) ≤ η := by
    refine (dist_gp_le (Nat.succ_pos m) hk).trans ?_
    push_cast; exact hm.le
  have hin : c x ∈ O (vtx (c (gp (m + 1) k))) :=
    hvtx _ (mem_chainImg hc hgp) (mem_ball.2 (hηc c hc x hx _ hgp hd))
  have : c x ∈ (fun y => C.L y (vtx (c (gp (m + 1) k)))) ⁻¹' Ioi 0 ∩ S := by
    rw [hOeq]; exact ⟨hin, hKS (mem_chainImg hc hx)⟩
  exact this.1

theorem exists_star [Nonempty V] {q : ℕ} {Z : Chain q 𝔇.N} (hZ : SuppIn Z S) :
    ∃ (n : ℕ) (vtx : (Fin 𝔇.N → ℂ) → V), 0 < n ∧ ∀ c ∈ Z.support, Star C n vtx c :=
  exists_starC (suppInC_of_suppIn hZ)

end SemialgMoments.ArithVar.VarN.RayTop
