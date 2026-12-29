import LSTMax.Bounds

namespace LSTMax

def square : Block := .cycle .leaf .leaf (.cons .leaf .nil)

def pentagon : Block := .cycle .leaf .leaf (.cons .leaf (.cons .leaf .nil))

/-- Seven seeds, with respectively four through ten taxa. -/
def seed : Nat → Block
  | 0 => square
  | 1 => pentagon
  | 2 => .cycle (.fork .leaf .leaf) .leaf (.cons .leaf (.cons .leaf .nil))
  | 3 => .cycle (.fork square .leaf) .leaf (.cons .leaf .nil)
  | 4 => .cycle (.fork pentagon .leaf) .leaf (.cons .leaf .nil)
  | 5 => .cycle (.fork pentagon .leaf) .leaf (.cons .leaf (.cons .leaf .nil))
  | _ => .cycle (.fork square pentagon) .leaf (.cons .leaf .nil)

/-- Wrap a block in a new pentagon joined through one ordinary vertex to
the old block and one further pentagon.  This adds seven taxa. -/
def extend (T : Block) : Block :=
  .cycle (.fork T pentagon) .leaf (.cons .leaf (.cons .leaf .nil))

def grow : Nat → Block → Block
  | 0, T => T
  | k + 1, T => extend (grow k T)

/-- The explicit maximizer on `n ≥ 4` taxa. -/
def witness (n : Nat) : Block := grow ((n - 4) / 7) (seed ((n - 4) % 7))

private theorem seed_facts (r : Nat) (hr : r < 7) :
    (seed r).taxa = 4 + r ∧
    (seed r).counts.triangles = 0 ∧
    (seed r).counts.excess = 0 ∧
    (seed r).counts.links = 0 ∧
    (seed r).counts.ordinary = (r + 5) / 7 := by
  have h : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 := by omega
  rcases h with h | h | h | h | h | h | h <;> subst r <;> decide

private theorem extend_facts (T : Block) :
    (extend T).taxa = T.taxa + 7 ∧
    (extend T).counts.triangles = T.counts.triangles ∧
    (extend T).counts.excess = T.counts.excess ∧
    (extend T).counts.links = T.counts.links ∧
    (extend T).counts.ordinary = T.counts.ordinary + 1 := by
  simp [extend, pentagon, Block.counts, Forest.counts, Forest.length,
    Counts.cycle, Counts.fork, Counts.add, Block.taxa]

/-- Lemma 4.1: growth changes the leaf and ordinary-vertex counts only in
the specified way and creates no triangles, long cycles, or links. -/
theorem grow_facts (k : Nat) (T : Block) :
    (grow k T).taxa = T.taxa + 7 * k ∧
    (grow k T).counts.triangles = T.counts.triangles ∧
    (grow k T).counts.excess = T.counts.excess ∧
    (grow k T).counts.links = T.counts.links ∧
    (grow k T).counts.ordinary = T.counts.ordinary + k := by
  induction k with
  | zero => simp [grow]
  | succ k ih =>
    have h := extend_facts (grow k T)
    simp only [grow]
    omega

/-- Theorem 4.2(a): the construction has exactly the requested number of taxa. -/
theorem witness_taxa (n : Nat) (hn : 4 ≤ n) : (witness n).taxa = n := by
  have hm : (n - 4) % 7 < 7 := Nat.mod_lt _ (by decide)
  have hs := (seed_facts _ hm).1
  have hg := (grow_facts ((n - 4) / 7) (seed ((n - 4) % 7))).1
  simp only [witness]
  omega

/-- Theorem 4.2(b): the construction has the characterized extremal form. -/
theorem witness_extremal (n : Nat) (hn : 4 ≤ n) : (witness n).isExtremalForm := by
  have hm : (n - 4) % 7 < 7 := Nat.mod_lt _ (by decide)
  have hs := seed_facts _ hm
  have hg := grow_facts ((n - 4) / 7) (seed ((n - 4) % 7))
  have ht := witness_taxa n hn
  simp only [Block.isExtremalForm, goodCycles_iff, witness] at *
  omega

/-- Theorem 4.2(c): every bound is attained, for every `n ≥ 4`. -/
theorem witness_score (n : Nat) (hn : 4 ≤ n) : (witness n).score = bound n := by
  have h := (score_eq_bound_iff (witness n)).2 (witness_extremal n hn)
  simpa [witness_taxa n hn] using h

/-- Theorem 1.1: exact maximum and complete equality characterization,
with an explicit witness on every number of taxa at least four. -/
theorem maximum_and_characterization (n : Nat) (hn : 4 ≤ n) :
    (∀ T : Block, T.taxa = n → T.score ≤ bound n) ∧
    (witness n).taxa = n ∧ (witness n).score = bound n ∧
    (∀ T : Block, T.taxa = n →
      (T.score = bound n ↔
        T.goodCycles ∧ T.counts.links = 0 ∧ T.counts.ordinary = (n + 1) / 7)) := by
  refine ⟨?_, witness_taxa n hn, witness_score n hn, ?_⟩
  · intro T hT
    simpa [hT] using score_le_bound T
  · intro T hT
    simpa [Block.isExtremalForm, hT] using score_eq_bound_iff T

end LSTMax
