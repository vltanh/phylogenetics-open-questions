import LSTMax.Defs

namespace LSTMax

private def ValidCounts (s : Counts) (components : Nat) : Prop :=
  s.leaves + 2 * s.triangles + s.squares =
      s.ordinary + 3 * s.cycles + s.excess + components ∧
    s.cycles + s.debt = 2 * s.ordinary + s.links + s.roots ∧
    s.roots ≤ components

private theorem valid_add (x y : Counts) (i j : Nat)
    (hx : ValidCounts x i) (hy : ValidCounts y j) :
    ValidCounts (x.add y) (i + j) := by
  simp only [ValidCounts, Counts.add] at *
  omega

private theorem valid_fork (x y : Counts)
    (hx : ValidCounts x 1) (hy : ValidCounts y 1) :
    ValidCounts (Counts.fork x y) 1 := by
  simp only [ValidCounts, Counts.fork, Counts.add] at *
  omega

private theorem valid_cycle (r : Nat) (x : Counts)
    (hx : ValidCounts x (r + 2)) :
    ValidCounts (Counts.cycle r x) 1 := by
  simp only [ValidCounts, Counts.cycle] at *
  split <;> split <;> omega

mutual
private theorem block_valid (T : Block) : ValidCounts T.counts 1 := by
  cases T with
  | leaf => simp [Block.counts, ValidCounts]
  | fork a b => exact valid_fork _ _ (block_valid a) (block_valid b)
  | cycle a b f =>
    have h := valid_add _ _ 2 f.length
      (valid_add _ _ 1 1 (block_valid a) (block_valid b)) (forest_valid f)
    exact valid_cycle f.length _ (by simpa [Nat.add_comm] using h)
private theorem forest_valid (f : Forest) : ValidCounts f.counts f.length := by
  cases f with
  | nil => simp [Forest.counts, Forest.length, ValidCounts]
  | cons a f =>
    have h := valid_add _ _ 1 f.length (block_valid a) (forest_valid f)
    simpa [Forest.counts, Forest.length, Nat.add_comm] using h
end

/-- Lemma 2.1(a): the block degree identity, without subtraction. -/
theorem degree_identity (T : Block) :
    T.taxa + 2 * T.counts.triangles + T.counts.squares =
      T.counts.ordinary + 3 * T.counts.cycles + T.counts.excess + 2 := by
  have h := (block_valid T).1
  simp only [Block.taxa]
  omega

/-- Lemma 2.1(b): the cycle incidence identity. -/
theorem incidence_identity (T : Block) :
    T.counts.cycles + T.waste = 2 * T.counts.ordinary + T.counts.links + 1 := by
  have h := (block_valid T).2.1
  have hroot := (block_valid T).2.2
  simp only [Block.waste]
  omega

theorem cycle_incidence_bound (T : Block) :
    T.counts.cycles ≤ 2 * T.counts.ordinary + T.counts.links + 1 := by
  have h := incidence_identity T
  omega

mutual
/-- Lemma 2.2: zero triangle count and zero excess mean exactly that every
cycle has length four or five. -/
theorem goodCycles_iff (T : Block) :
    T.goodCycles ↔ T.counts.triangles = 0 ∧ T.counts.excess = 0 := by
  cases T with
  | leaf => simp [Block.goodCycles, Block.counts]
  | fork a b =>
    simp only [Block.goodCycles, Block.counts, Counts.fork, Counts.add,
      goodCycles_iff a, goodCycles_iff b]
    omega
  | cycle a b f =>
    simp only [Block.goodCycles, Block.counts, Counts.cycle, Counts.add,
      goodCycles_iff a, goodCycles_iff b, forest_goodCycles_iff f]
    split <;> omega
theorem forest_goodCycles_iff (f : Forest) :
    f.goodCycles ↔ f.counts.triangles = 0 ∧ f.counts.excess = 0 := by
  cases f with
  | nil => simp [Forest.goodCycles, Forest.counts]
  | cons a f =>
    simp only [Forest.goodCycles, Forest.counts, Counts.add,
      goodCycles_iff a, forest_goodCycles_iff f]
    omega
end

end LSTMax
