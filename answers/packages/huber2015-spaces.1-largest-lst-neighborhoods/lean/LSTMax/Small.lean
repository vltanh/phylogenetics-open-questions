import LSTMax.Attainment

namespace LSTMax

private theorem leaves_positive (T : Block) : 1 ≤ T.counts.leaves := by
  cases T with
  | leaf => simp [Block.counts]
  | fork a b =>
    have ha := leaves_positive a
    have hb := leaves_positive b
    simp only [Block.counts, Counts.fork, Counts.add]
    omega
  | cycle a b f =>
    have ha := leaves_positive a
    have hb := leaves_positive b
    simp only [Block.counts, Counts.cycle, Counts.add]
    omega

private theorem one_leaf_iff (T : Block) : T.counts.leaves = 1 ↔ T = .leaf := by
  cases T with
  | leaf => simp [Block.counts]
  | fork a b =>
    have ha := leaves_positive a
    have hb := leaves_positive b
    simp only [Block.counts, Counts.fork, Counts.add]
    constructor
    · intro h; omega
    · intro h; cases h
  | cycle a b f =>
    have ha := leaves_positive a
    have hb := leaves_positive b
    simp only [Block.counts, Counts.cycle, Counts.add]
    constructor
    · intro h; omega
    · intro h; cases h

private theorem forest_no_leaves_iff (f : Forest) :
    f.counts.leaves = 0 ↔ f = .nil := by
  cases f with
  | nil => simp [Forest.counts]
  | cons a f =>
    have ha := leaves_positive a
    simp only [Forest.counts, Counts.add]
    constructor
    · intro h; omega
    · intro h; cases h

/-- Proposition 4.3(a): only the tripod and the triangle have three taxa. -/
theorem three_taxa_iff (T : Block) :
    T.taxa = 3 ↔ T = .fork .leaf .leaf ∨ T = .cycle .leaf .leaf .nil := by
  constructor
  · intro h
    cases T with
    | leaf => simp [Block.taxa, Block.counts] at h
    | fork a b =>
      have ha := leaves_positive a
      have hb := leaves_positive b
      simp only [Block.taxa, Block.counts, Counts.fork, Counts.add] at h
      have hae : a = .leaf := (one_leaf_iff a).1 (by omega)
      have hbe : b = .leaf := (one_leaf_iff b).1 (by omega)
      subst a; subst b; exact Or.inl rfl
    | cycle a b f =>
      have ha := leaves_positive a
      have hb := leaves_positive b
      simp only [Block.taxa, Block.counts, Counts.cycle, Counts.add] at h
      have hae : a = .leaf := (one_leaf_iff a).1 (by omega)
      have hbe : b = .leaf := (one_leaf_iff b).1 (by omega)
      have hfe : f = .nil := (forest_no_leaves_iff f).1 (by omega)
      subst a; subst b; subst f; exact Or.inr rfl
  · rintro (h | h) <;> subst T <;> decide

/-- Proposition 4.3(b): the maximum on three taxa is one and is attained
by both available block shapes. -/
theorem three_taxa_score (T : Block) (h : T.taxa = 3) : T.score = 1 := by
  rcases (three_taxa_iff T).1 h with h | h <;> subst T <;> decide

end LSTMax
