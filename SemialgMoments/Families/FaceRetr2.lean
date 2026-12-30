module

public import SemialgMoments.Families.FaceRetr1

/-!
# Face-preserving retractions onto the fibres, II: gluing the local graphs

**`exists_retrY`**: near a compact `K ⊆ Y` there is a smooth map `p`, defined on an open `V ⊇ K`,
with `p(y) ∈ Y`, `z(p(y)) = z(y)`, and `p = id` on `Y ∩ V`. The local graphs `w = g(z)` are glued
by uniqueness: two points of `Y` near `K`, close to each other and with the same `z`, lie in one
local graph (a Lebesgue number of the cover of `K` by graph charts), hence coincide.
-/

@[expose] public section
noncomputable section

open Set Filter Topology Metric
open scoped ContDiff

namespace SemialgMoments.ArithVar.VarN.RayTop

open CubeDatum LerayCalc

variable (𝔇 : CubeDatum)

/-- **A smooth retraction onto `Y` keeping `z`, near a compact subset of `Y`.** -/
theorem exists_retrY {K : Set (Fin 𝔇.N → ℂ)} (hK : IsCompact K) (hKY : K ⊆ 𝔇.Y) :
    ∃ V : Set (Fin 𝔇.N → ℂ), IsOpen V ∧ K ⊆ V ∧ ∃ p : (Fin 𝔇.N → ℂ) → (Fin 𝔇.N → ℂ),
      (∀ y ∈ V, ContDiffAt ℝ (⊤ : ℕ∞) p y) ∧ (∀ y ∈ V, p y ∈ 𝔇.Y) ∧
      (∀ y ∈ V, zv (p y) = zv y) ∧ (∀ y ∈ V, y ∈ 𝔇.Y → p y = y) := by
  classical
  choose! ε hε g hg0 hgs hgY using fun k (hk : k ∈ K) => exists_local_graph 𝔇 (hKY hk)
  obtain ⟨lam, hlam, hL⟩ := lebesgue_number_lemma_of_metric (s := K) (ι := K)
    (c := fun k => ball (k : Fin 𝔇.N → ℂ) (ε k)) hK (fun _ => isOpen_ball) fun k hk => mem_iUnion.2 ⟨⟨k, hk⟩, mem_ball_self (hε k hk)⟩
  set δ := lam / 3 with hδ
  have hδ0 : 0 < δ := by positivity
  -- uniqueness
  have huniq : ∀ y' y'', y' ∈ 𝔇.Y → y'' ∈ 𝔇.Y → zv y' = zv y'' → dist y' y'' < 2 * δ →
      ∀ k ∈ K, dist y' k < δ → y' = y'' := by
    intro y' y'' h' h'' hz hd k hk hk'
    obtain ⟨⟨k₀, hk₀⟩, hb⟩ := hL k hk
    have m' : y' ∈ ball k₀ (ε k₀) := hb (mem_ball.2 (by linarith))
    have m'' : y'' ∈ ball k₀ (ε k₀) := hb (mem_ball.2 (by
      linarith [dist_triangle y'' y' k, dist_comm y' y'']))
    have e' := (hgY k₀ hk₀ y' m').1 h'
    have e'' := (hgY k₀ hk₀ y'' m'').1 h''
    rw [← append_zv_wv y', ← append_zv_wv y'', ← e', ← e'', hz]
  -- the local radii
  have hη : ∀ k ∈ K, ∃ η > 0, η ≤ δ / 2 ∧ η ≤ ε k / 2 ∧ ∀ z, dist z (zv k) < η →
      dist (g k z) (wv k) < min (δ / 2) (ε k / 2) := fun k hk => by
    have hc := (hgs k hk (zv k) (by simpa using hε k hk)).continuousAt
    obtain ⟨η₁, hη₁, h1⟩ := Metric.continuousAt_iff.1 hc _ (lt_min (half_pos hδ0)
      (half_pos (hε k hk)))
    refine ⟨min η₁ (min (δ / 2) (ε k / 2)), lt_min hη₁ (lt_min (half_pos hδ0)
      (half_pos (hε k hk))), (min_le_right _ _).trans (min_le_left _ _),
      (min_le_right _ _).trans (min_le_right _ _), fun z hz => ?_⟩
    have := h1 (lt_of_lt_of_le hz (min_le_left _ _))
    rwa [hg0 k hk] at this
  choose! η hη0 hηδ hηε hηg using hη
  set V : Set (Fin 𝔇.N → ℂ) := ⋃ k ∈ K, ball k (η k) with hV
  set Cand : (Fin 𝔇.N → ℂ) → (Fin 𝔇.N → ℂ) → Prop := fun y y' =>
    y' ∈ 𝔇.Y ∧ zv y' = zv y ∧ dist y' y < δ ∧ ∃ k ∈ K, dist y' k < δ with hCand
  set p : (Fin 𝔇.N → ℂ) → (Fin 𝔇.N → ℂ) := fun y =>
    if h : ∃ y', Cand y y' then h.choose else y with hp
  -- the local formula
  have hstar : ∀ k ∈ K, ∀ y, dist y k < η k →
      Cand y (Fin.append (zv y) (g k (zv y))) := fun k hk y hy => by
    set ys : Fin 𝔇.N → ℂ := Fin.append (zv y) (g k (zv y))
    have hzk : dist (zv y) (zv k) < η k := lt_of_le_of_lt (dist_zv_le y k) hy
    have hgk := hηg k hk _ hzk
    have hdk : dist ys k < min (δ / 2) (ε k / 2) := by
      calc dist ys k = dist ys (Fin.append (zv k) (wv k)) := by rw [append_zv_wv]
        _ ≤ max (dist (zv y) (zv k)) (dist (g k (zv y)) (wv k)) := dist_append_le _ _ _ _
        _ < min (δ / 2) (ε k / 2) := max_lt (lt_of_lt_of_le hzk (le_min (hηδ k hk) (hηε k hk)))
            hgk
    have hYs : ys ∈ 𝔇.Y := (hgY k hk ys (mem_ball.2 (lt_of_lt_of_le hdk
      ((min_le_right _ _).trans (by linarith [hε k hk]))))).2 (by rw [zv_append, wv_append])
    refine ⟨hYs, zv_append _ _, ?_, k, hk, lt_of_lt_of_le hdk ((min_le_left _ _).trans
      (by linarith))⟩
    calc dist ys y = dist ys (Fin.append (zv y) (wv y)) := by rw [append_zv_wv]
      _ ≤ max (dist (zv y) (zv y)) (dist (g k (zv y)) (wv y)) := dist_append_le _ _ _ _
      _ ≤ max 0 (dist (g k (zv y)) (wv k) + dist (wv k) (wv y)) :=
          max_le_max (by simp) (dist_triangle _ _ _)
      _ < δ := by
          have h2 : dist (wv k) (wv y) < δ / 2 := lt_of_le_of_lt (dist_wv_le k y)
            (by rw [dist_comm]; exact lt_of_lt_of_le hy (hηδ k hk))
          have h1 : dist (g k (zv y)) (wv k) < δ / 2 := lt_of_lt_of_le hgk (min_le_left _ _)
          exact max_lt hδ0 (by linarith)
  have hloc : ∀ k ∈ K, ∀ y, dist y k < η k → p y = Fin.append (zv y) (g k (zv y)) :=
    fun k hk y hy => by
    have hc := hstar k hk y hy
    have hex : ∃ y', Cand y y' := ⟨_, hc⟩
    have hspec := hex.choose_spec
    simp only [hp, dite_eq_left hex]
    obtain ⟨h1, h2, h3, k', hk', h4⟩ := hspec
    refine huniq _ _ h1 hc.1 (h2.trans hc.2.1.symm) ?_ k' hk' h4
    calc dist hex.choose _ ≤ dist hex.choose y + dist y (Fin.append (zv y) (g k (zv y))) :=
          dist_triangle _ _ _
      _ < δ + δ := add_lt_add h3 (by rw [dist_comm]; exact hc.2.2.1)
      _ = 2 * δ := by ring
  have hmemV : ∀ y ∈ V, ∃ k ∈ K, dist y k < η k := fun y hy => by
    simp only [hV, mem_iUnion, mem_ball] at hy
    obtain ⟨k, hk, h⟩ := hy
    exact ⟨k, hk, h⟩
  refine ⟨V, isOpen_biUnion fun k _ => isOpen_ball, fun k hk => mem_biUnion hk
    (mem_ball_self (hη0 k hk)), p, fun y hy => ?_, fun y hy => ?_, fun y hy => ?_,
    fun y hy hyY => ?_⟩
  · obtain ⟨k, hk, hyk⟩ := hmemV y hy
    have hev : p =ᶠ[𝓝 y] fun y' => Fin.append (zv y') (g k (zv y')) := by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball.2 hyk)] with y' hy'
      exact hloc k hk y' hy'
    refine ContDiffAt.congr_of_eventuallyEq ?_ hev
    have hzk : dist (zv y) (zv k) < ε k :=
      lt_of_le_of_lt (dist_zv_le y k) (lt_of_lt_of_le hyk ((hηε k hk).trans (by
        linarith [hε k hk])))
    have hz : ContDiffAt ℝ (⊤ : ℕ∞) (zv : (Fin 𝔇.N → ℂ) → _) y := contDiff_zv.contDiffAt
    exact contDiff_appendR.contDiffAt.comp y (hz.prodMk ((hgs k hk _ hzk).comp y hz))
  · obtain ⟨k, hk, hyk⟩ := hmemV y hy
    rw [hloc k hk y hyk]; exact (hstar k hk y hyk).1
  · obtain ⟨k, hk, hyk⟩ := hmemV y hy
    rw [hloc k hk y hyk]; exact zv_append _ _
  · obtain ⟨k, hk, hyk⟩ := hmemV y hy
    have hc := hstar k hk y hyk
    rw [hloc k hk y hyk]
    refine (huniq y _ hyY hc.1 hc.2.1.symm ?_ k hk ?_).symm
    · rw [dist_comm]; linarith [hc.2.2.1]
    · exact lt_of_lt_of_le hyk ((hηδ k hk).trans (by linarith))

end SemialgMoments.ArithVar.VarN.RayTop
