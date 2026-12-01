import BinaryViterbi.Defs

namespace BinaryViterbi

open Tree Counts

@[simp] theorem nodes_pos (t : Tree) : 0 < t.nodes := by
  cases t <;> simp [Tree.nodes]

@[simp] theorem leaves_pos (t : Tree) : 0 < t.leaves := by
  induction t with
  | leaf => simp [Tree.leaves]
  | fork a b ha hb => simp [Tree.leaves]; omega

theorem complete_nodes (t : Tree) : t.complete.nodes = 2 * t.nodes + 1 := by
  induction t with
  | leaf => rfl
  | fork a b ha hb => simp only [Tree.complete, Tree.nodes, ha, hb]; omega

theorem complete_leaves (t : Tree) : t.complete.leaves = t.nodes + 1 := by
  induction t with
  | leaf => rfl
  | fork a b ha hb => simp only [Tree.complete, Tree.leaves, Tree.nodes, ha, hb]; omega

theorem realizes_total {t : Tree} {p : Bool} {x : Counts} (h : Realizes t p x) :
    x.total + 1 = t.nodes := by
  induction h with
  | leaf p => rfl
  | @fork a b p i j x y hx hy ihx ihy =>
      cases p <;> cases i <;> cases j <;>
        simp_all [Counts.total, Counts.join, Counts.add, Counts.edge, Tree.nodes] <;> omega

theorem supports_total {t : Tree} {x : Counts} (h : Supports t x) :
    x.total + 1 = t.nodes := by
  obtain ⟨p, hp⟩ := h
  exact realizes_total hp

@[simp] theorem score_zero (q : ℝ) : Counts.zero.faceScore q = 0 := by
  simp [Counts.faceScore, Counts.zero]

@[simp] theorem score_add (q : ℝ) (x y : Counts) :
    (x.add y).faceScore q = x.faceScore q + y.faceScore q := by
  simp [Counts.faceScore, Counts.add, Nat.cast_add]
  ring

theorem score_join (q : ℝ) (p i j : Bool) (x y : Counts) :
    (Counts.join p i j x y).faceScore q =
      x.faceScore q + y.faceScore q +
      (Counts.edge p i).faceScore q + (Counts.edge p j).faceScore q := by
  simp [Counts.join, score_add]
  ring

theorem join_face {p i j : Bool} {x y : Counts}
    (h : (Counts.join p i j x y).b11 = 0) :
    x.b11 = 0 ∧ y.b11 = 0 ∧ (Counts.edge p i).b11 = 0 ∧
      (Counts.edge p j).b11 = 0 := by
  simp only [Counts.join, Counts.add] at h
  omega

/-- Both the universal upper bound and an actual maximizing labeling. -/
theorem faceBest_correct (t : Tree) (p : Bool) (q : ℝ) :
    (∀ x, Realizes t p x → x.b11 = 0 → x.faceScore q ≤ faceBest t p q) ∧
    ∃ x, Realizes t p x ∧ x.b11 = 0 ∧ x.faceScore q = faceBest t p q := by
  induction t generalizing p with
  | leaf =>
      constructor
      · intro x hx hzero
        cases hx
        simp [faceBest]
      · exact ⟨Counts.zero, Realizes.leaf p, rfl, by simp [faceBest]⟩
  | fork a b ha hb =>
      constructor
      · intro x hx hzero
        cases hx with
        | @fork _ _ _ i j u v hu hv =>
            obtain ⟨hu0, hv0, hei, hej⟩ := join_face hzero
            have hua := (ha i).1 u hu hu0
            have hvb := (hb j).1 v hv hv0
            rw [score_join]
            simp only [Counts.faceScore] at hua hvb
            cases p <;> cases i <;> cases j <;>
              norm_num [Counts.edge] at hei <;> norm_num [Counts.edge] at hej <;>
              norm_num [faceBest, Counts.edge, Counts.faceScore]
              <;> linarith [le_max_left (faceBest a false q) (1 + faceBest a true q),
                    le_max_right (faceBest a false q) (1 + faceBest a true q),
                    le_max_left (faceBest b false q) (1 + faceBest b true q),
                    le_max_right (faceBest b false q) (1 + faceBest b true q)]
      · obtain ⟨x0, hx0, hz0, hs0⟩ := (ha false).2
        obtain ⟨x1, hx1, hz1, hs1⟩ := (ha true).2
        obtain ⟨y0, hy0, ht0, hr0⟩ := (hb false).2
        obtain ⟨y1, hy1, ht1, hr1⟩ := (hb true).2
        cases p with
        | true =>
            refine ⟨Counts.join true false false x0 y0, Realizes.fork hx0 hy0, ?_, ?_⟩
            · simp [Counts.join, Counts.add, Counts.edge, hz0, ht0]
            · rw [score_join, hs0, hr0]
              simp [Counts.faceScore, Counts.edge, faceBest]
              ring
        | false =>
            rcases le_total (faceBest a false q) (1 + faceBest a true q) with hxa | hxa
            · rcases le_total (faceBest b false q) (1 + faceBest b true q) with hyb | hyb
              · refine ⟨Counts.join false true true x1 y1, Realizes.fork hx1 hy1, ?_, ?_⟩
                · simp [Counts.join, Counts.add, Counts.edge, hz1, ht1]
                · rw [score_join, hs1, hr1]
                  simp [faceBest, max_eq_right hxa, max_eq_right hyb, Counts.faceScore, Counts.edge]
                  ring
              · refine ⟨Counts.join false true false x1 y0, Realizes.fork hx1 hy0, ?_, ?_⟩
                · simp [Counts.join, Counts.add, Counts.edge, hz1, ht0]
                · rw [score_join, hs1, hr0]
                  simp [faceBest, max_eq_right hxa, max_eq_left hyb, Counts.faceScore, Counts.edge]
                  ring
            · rcases le_total (faceBest b false q) (1 + faceBest b true q) with hyb | hyb
              · refine ⟨Counts.join false false true x0 y1, Realizes.fork hx0 hy1, ?_, ?_⟩
                · simp [Counts.join, Counts.add, Counts.edge, hz0, ht1]
                · rw [score_join, hs0, hr1]
                  simp [faceBest, max_eq_left hxa, max_eq_right hyb, Counts.faceScore, Counts.edge]
                  ring
              · refine ⟨Counts.join false false false x0 y0, Realizes.fork hx0 hy0, ?_, ?_⟩
                · simp [Counts.join, Counts.add, Counts.edge, hz0, ht0]
                · rw [score_join, hs0, hr0]
                  simp [faceBest, max_eq_left hxa, max_eq_left hyb, Counts.faceScore, Counts.edge]

/-- Adding a common affine part commutes with taking the maximum. -/
theorem max_shift (a b c : ℝ) : max (a + b) (a + c) = a + max b c := by
  rcases le_total b c with h | h
  · rw [max_eq_right h, max_eq_right (by linarith)]
  · rw [max_eq_left h, max_eq_left (by linarith)]

/-- Direct bridge from literal observed-tree labelings to the attached recursion. -/
theorem complete_faceBest (t : Tree) (q : ℝ) :
    faceBest t.complete false q = (t.complete.leaves : ℝ) + (attached t q).1 ∧
    faceBest t.complete true q = (t.complete.leaves : ℝ) + (attached t q).2 - 1 := by
  induction t with
  | leaf =>
      norm_num [Tree.complete, Tree.leaves, faceBest, attached]
      ring
  | fork a b ha hb =>
      constructor
      · simp only [Tree.complete, faceBest, ha.1, ha.2, hb.1, hb.2,
          Tree.leaves, Nat.cast_add, attached]
        rw [show 1 + ((a.complete.leaves : ℝ) + (attached a q).2 - 1) =
            (a.complete.leaves : ℝ) + (attached a q).2 by ring]
        rw [show 1 + ((b.complete.leaves : ℝ) + (attached b q).2 - 1) =
            (b.complete.leaves : ℝ) + (attached b q).2 by ring]
        rw [max_shift, max_shift]
        ring
      · simp only [Tree.complete, faceBest, ha.1, hb.1, Tree.leaves,
          Nat.cast_add, attached]
        ring

theorem full_faceBest (t : Tree) (q : ℝ) :
    max (faceBest t.complete false q) (faceBest t.complete true q) =
      (t.complete.leaves : ℝ) + rootedBest t q := by
  rw [(complete_faceBest t q).1, (complete_faceBest t q).2]
  rw [show (t.complete.leaves : ℝ) + (attached t q).2 - 1 =
    (t.complete.leaves : ℝ) + ((attached t q).2 - 1) by ring]
  exact max_shift _ _ _

theorem full_faceBest_correct (t : Tree) (q : ℝ) :
    (∀ x, Supports t.complete x → x.b11 = 0 →
      x.faceScore q ≤ (t.complete.leaves : ℝ) + rootedBest t q) ∧
    ∃ x, Supports t.complete x ∧ x.b11 = 0 ∧
      x.faceScore q = (t.complete.leaves : ℝ) + rootedBest t q := by
  have h0 := faceBest_correct t.complete false q
  have h1 := faceBest_correct t.complete true q
  constructor
  · intro x hx hz
    obtain ⟨p, hp⟩ := hx
    rw [← full_faceBest]
    cases p
    · exact (h0.1 x hp hz).trans (le_max_left _ _)
    · exact (h1.1 x hp hz).trans (le_max_right _ _)
  · rw [← full_faceBest]
    rcases le_total (faceBest t.complete false q) (faceBest t.complete true q) with h | h
    · obtain ⟨x, hx, hz, hs⟩ := h1.2
      exact ⟨x, ⟨true, hx⟩, hz, by rwa [max_eq_right h]⟩
    · obtain ⟨x, hx, hz, hs⟩ := h0.2
      exact ⟨x, ⟨false, hx⟩, hz, by rwa [max_eq_left h]⟩

end BinaryViterbi
