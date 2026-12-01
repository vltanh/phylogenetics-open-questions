import BoundedReconstruction.Projection

namespace BoundedReconstruction

variable {V : Type*} [SemilatticeInf V] [OrderBot V]

theorem same_bucket_distance (T : RootedTree V) {C : Finset V}
    {s t p : V} {r : ℝ} (hs : Projection C s p) (ht : Projection C t p)
    (hsr : height T s p ≤ r) (htr : height T t p ≤ r) :
    T.dist s t ≤ 2 * r := by
  have hm := T.depth_mono (le_inf hs.1 ht.1)
  dsimp [RootedTree.dist, height] at *
  linarith

theorem different_bucket_meet (T : RootedTree V) {C : Finset V}
    {s t p q : V} (hs : Projection C s p) (ht : Projection C t q)
    (hne : p ≠ q) : s ⊓ t = p ⊓ q := by
  have hps : p ≤ s := hs.1
  have hqt : q ≤ t := ht.1
  have hsp : s ⊓ q = p ⊓ q :=
    projection_meet_hull hs (projection_in_hull ht)
  have htp : t ⊓ p = q ⊓ p :=
    projection_meet_hull ht (projection_in_hull hs)
  apply le_antisymm
  · rcases T.ancestors_linear (inf_le_left : s ⊓ t ≤ s) hps with h | h
    · have hv : s ⊓ t ≤ t ⊓ p := le_inf inf_le_right h
      rw [htp, inf_comm q p] at hv
      exact hv
    · rcases T.ancestors_linear (inf_le_right : s ⊓ t ≤ t) hqt with k | k
      · have hv : s ⊓ t ≤ s ⊓ q := le_inf inf_le_left k
        rw [hsp] at hv
        exact hv
      · have hpq : p ≤ q := by
          have hh : p ≤ t ⊓ p := le_inf (le_trans h inf_le_right) le_rfl
          rw [htp] at hh
          exact le_trans hh inf_le_left
        have hqp : q ≤ p := by
          have hh : q ≤ s ⊓ q := le_inf (le_trans k inf_le_left) le_rfl
          rw [hsp] at hh
          exact le_trans hh inf_le_left
        exact False.elim (hne (le_antisymm hpq hqp))
  · exact inf_le_inf hps hqt

/-- Different projection fibers interact only through the known skeleton. -/
theorem different_bucket_distance (T : RootedTree V) {C : Finset V}
    {s t p q : V} (hs : Projection C s p) (ht : Projection C t q)
    (hne : p ≠ q) :
    T.dist s t = height T s p + T.dist p q + height T t q := by
  have hm := different_bucket_meet T hs ht hne
  dsimp [RootedTree.dist, height]
  rw [hm]
  ring

/-- Exact distance-level reassembly.  The inside matrix is needed only on
individual fibers, where the preceding theorem makes every query visible. -/
theorem reconstruction_metric (T : RootedTree V) (C : Finset V)
    (P : V → V) (inside : V → V → ℝ)
    (hp : ∀ s, Projection C s (P s))
    (hi : ∀ s t, P s = P t → inside s t = T.dist s t) :
    ∀ s t, reassembledDistance T P inside s t = T.dist s t := by
  intro s t
  by_cases h : P s = P t
  · simp only [reassembledDistance, if_pos h]
    exact hi s t h
  · simp only [reassembledDistance, if_neg h]
    exact (different_bucket_distance T (hp s) (hp t) h).symm

theorem bucket_oracle_exact (T : RootedTree V) {C : Finset V}
    {s t p : V} {r τ : ℝ} (hs : Projection C s p) (ht : Projection C t p)
    (hsr : height T s p ≤ r) (htr : height T t p ≤ r) (hτ : 2 * r ≤ τ) :
    boundedOracle T τ s t = some (T.dist s t) := by
  have h := le_trans (same_bucket_distance T hs ht hsr htr) hτ
  simp only [boundedOracle, if_pos h]

end BoundedReconstruction
