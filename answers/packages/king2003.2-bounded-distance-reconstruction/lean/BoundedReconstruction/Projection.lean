import BoundedReconstruction.Geometry

namespace BoundedReconstruction

variable {V : Type*} [SemilatticeInf V] [OrderBot V]

theorem projection_exists (T : RootedTree V) (C : Finset V)
    (hC : C.Nonempty) (s : V) : ∃ p, Projection C s p := by
  classical
  obtain ⟨x, hx, hmax⟩ := Finset.exists_max_image C
    (fun c => T.depth (s ⊓ c)) hC
  refine ⟨s ⊓ x, inf_le_left, ⟨x, hx, rfl⟩, ?_⟩
  intro c hc
  exact T.ancestor_of_depth_le inf_le_left inf_le_left (hmax c hc)

theorem projection_in_hull {C : Finset V} {s p : V}
    (hp : Projection C s p) : InHull C p := by
  obtain ⟨c, hc, heq⟩ := hp.2.1
  exact ⟨c, hc, by rw [heq]; exact inf_le_right⟩

theorem projection_meet_hull {C : Finset V} {s p x : V}
    (hp : Projection C s p) (hx : InHull C x) : s ⊓ x = p ⊓ x := by
  obtain ⟨c, hc, hxc⟩ := hx
  have hlow : s ⊓ x ≤ p :=
    le_trans (inf_le_inf_left s hxc) (hp.2.2 c hc)
  apply le_antisymm
  · exact le_inf hlow inf_le_right
  · exact inf_le_inf_right x hp.1

/-- The computed LCA maximum is the metric gate to the entire center hull. -/
theorem projection_gate (T : RootedTree V) {C : Finset V} {s p x : V}
    (hp : Projection C s p) (hx : InHull C x) :
    T.dist s x = height T s p + T.dist p x := by
  have hm := projection_meet_hull hp hx
  dsimp [RootedTree.dist, height]
  rw [hm]
  ring

theorem height_nonneg (T : RootedTree V) {C : Finset V} {s p : V}
    (hp : Projection C s p) : 0 ≤ height T s p := by
  have := T.depth_mono hp.1
  dsimp [height]
  linarith

theorem height_le_of_near_center (T : RootedTree V) {C : Finset V}
    {s p c : V} {r : ℝ} (hp : Projection C s p) (hc : c ∈ C)
    (hsc : T.dist s c ≤ r) : height T s p ≤ r := by
  have hg := projection_gate T hp (show InHull C c from ⟨c, hc, le_rfl⟩)
  have hn := T.dist_nonneg p c
  linarith

theorem score_eq (T : RootedTree V) (s x : V) :
    score T s x = T.depth s - T.depth (s ⊓ x) := by
  simp only [score, RootedTree.dist, inf_bot_eq, bot_inf_eq, T.depth_bot]
  ring

theorem score_lower (T : RootedTree V) {C : Finset V} {s p x : V}
    (hp : Projection C s p) (hx : x ∈ C) : height T s p ≤ score T s x := by
  have hh := T.depth_mono (hp.2.2 x hx)
  rw [score_eq]
  dsimp [height]
  linarith

/-- Any minimizing score determines the exact gate, not only its height. -/
theorem minimizing_score_recovers (T : RootedTree V) {C : Finset V}
    {s p x : V} (hp : Projection C s p) (hx : x ∈ C)
    (he : score T s x = height T s p) :
    p = s ⊓ x ∧ p ≤ x ∧ T.depth p = T.dist s ⊥ - height T s p := by
  have hm : s ⊓ x = p := T.eq_of_le_of_depth_eq (hp.2.2 x hx) (by
    rw [score_eq] at he
    dsimp [height] at he
    linarith)
  refine ⟨hm.symm, ?_, ?_⟩
  · rw [← hm]
    exact inf_le_right
  · simp only [T.dist_to_bot, height]
    ring

variable [Fintype V]

/-- At least one exact minimizing score is visible to the bounded oracle.
The root is the assigned covering center, so depth(s)≤r. -/
theorem visible_projection_witness (T : RootedTree V) (L : Set V)
    (C : Finset V) {g r : ℝ} (hg : 0 ≤ g) (hr : 0 ≤ r)
    (hd : DepthBound T L g) (hcover : Covers T L C r)
    {s p : V} (hp : Projection C s p) (hs : T.depth s ≤ r) :
    ∃ x ∈ C, T.dist s x ≤ g + 3 * r ∧ score T s x = height T s p := by
  classical
  obtain ⟨x, hxC, hpx⟩ := hp.2.1
  have hple : p ≤ x := by rw [hpx]; exact inf_le_right
  have hh : height T s p ≤ r := by
    have := T.depth_nonneg p
    dsimp [height]
    linarith
  by_cases heq : p = x
  · refine ⟨x, hxC, ?_, ?_⟩
    · have hdist : T.dist s x = height T s p := by
        rw [← heq, T.dist_symm, T.dist_of_le hp.1]
        rfl
      rw [hdist]
      linarith
    · rw [score_eq, ← hpx]
      rfl
  · obtain ⟨b, hpb, hbx⟩ := child_on_path T (lt_of_le_of_ne hple heq)
    have hnbs : ¬ b ≤ s := by
      intro hbs
      have hbp : b ≤ p := by rw [hpx]; exact le_inf hbs hbx
      exact (not_le_of_gt hpb.1) hbp
    obtain ⟨y, hyC, hby, hybound⟩ :=
      net_child_bound T L C hg hr hd hcover hpb ⟨x, hxC, hbx⟩
    have hmeet : s ⊓ y = p := by
      apply le_antisymm
      · rw [inf_comm]
        exact T.meet_outside_le hpb hby hnbs
      · exact le_inf hp.1 (le_trans hpb.1.le hby)
    refine ⟨y, hyC, ?_, ?_⟩
    · dsimp [RootedTree.dist]
      rw [hmeet]
      dsimp [height] at hh
      linarith
    · rw [score_eq, hmeet]
      rfl

/-- Exact finite-query projection certificate.  Every visible score is a
lower bound, and a visible center attains the true height. -/
theorem bounded_projection_minimum (T : RootedTree V) (L : Set V)
    (C : Finset V) {g r τ : ℝ} (hg : 0 ≤ g) (hr : 0 ≤ r)
    (hd : DepthBound T L g) (hcover : Covers T L C r)
    (hτ : g + 3 * r ≤ τ) {s p : V}
    (hp : Projection C s p) (hs : T.depth s ≤ r) :
    (∃ x ∈ C, boundedOracle T τ s x = some (T.dist s x) ∧
      score T s x = height T s p) ∧
    (∀ x ∈ C, height T s p ≤ score T s x) := by
  obtain ⟨x, hx, hdvis, hsco⟩ :=
    visible_projection_witness T L C hg hr hd hcover hp hs
  refine ⟨⟨x, hx, ?_, hsco⟩, fun x hx => score_lower T hp hx⟩
  simp only [boundedOracle, if_pos (le_trans hdvis hτ)]

end BoundedReconstruction
