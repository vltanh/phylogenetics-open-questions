import TransversionCount.Automaton

noncomputable section
open scoped BigOperators

namespace TransversionCount

namespace Kind

theorem univ_eq : (Finset.univ : Finset Kind) = {.zero,.e,.r,.y,.full} := by
  ext k
  cases k <;> simp

theorem sum_eq {M : Type*} [AddCommMonoid M] (f : Kind → M) :
    (∑ k, f k) = f .zero + f .e + f .r + f .y + f .full := by
  simp [univ_eq, add_assoc]

end Kind

namespace Tree

theorem leaves_pos (t : Tree) : 0 < t.leaves := by
  induction t with
  | leaf => exact Nat.zero_lt_one
  | fork l r il ir => simp only [leaves]; omega

theorem card_words (t : Tree) : Fintype.card t.Word = 4 ^ t.leaves := by
  induction t with
  | leaf =>
      change Fintype.card Letter = 4
      simp
  | fork l r il ir =>
      change Fintype.card (l.Word × r.Word) = 4 ^ (l.leaves + r.leaves)
      rw [Fintype.card_prod, il, ir, pow_add]

theorem card_zeroWords (t : Tree) : Fintype.card t.zeroWords = t.stateCount .zero := by
  classical
  change Fintype.card {w : t.Word // t.state w = .zero} = t.stateCount .zero
  rw [Fintype.card_subtype, Finset.card_filter]
  rfl

theorem sum_by_state (t : Tree) (f : Kind → ℕ) :
    (∑ w : t.Word, f (t.state w)) = ∑ k, t.stateCount k * f k := by
  classical
  simp only [stateCount, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro w hw
  simp [ite_mul]

set_option maxHeartbeats 800000 in
theorem stateCount_fork (l r : Tree) (k : Kind) :
    (Tree.fork l r).stateCount k = ∑ a : Kind, ∑ b : Kind,
      if Kind.merge a b = k then l.stateCount a * r.stateCount b else 0 := by
  calc
    _ = ∑ u : l.Word, ∑ v : r.Word,
        if Kind.merge (l.state u) (r.state v) = k then 1 else 0 := by
      change (∑ w : l.Word × r.Word, if Kind.merge (l.state w.1) (r.state w.2) = k then 1 else 0) = _
      rw [Fintype.sum_prod_type]
    _ = ∑ u : l.Word, ∑ b : Kind, r.stateCount b *
        (if Kind.merge (l.state u) b = k then 1 else 0) := by
      apply Finset.sum_congr rfl
      intro u hu
      exact sum_by_state r (fun b : Kind => if Kind.merge (l.state u) b = k then 1 else 0)
    _ = ∑ a : Kind, l.stateCount a * (∑ b : Kind, r.stateCount b *
        (if Kind.merge a b = k then 1 else 0)) := by
      exact sum_by_state l (fun a : Kind => ∑ b : Kind, r.stateCount b *
        (if Kind.merge a b = k then 1 else 0))
    _ = _ := by
      simp_rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a ha
      apply Finset.sum_congr rfl
      intro b hb
      by_cases h : Kind.merge a b = k <;> simp [h]

theorem stateCount_leaf (k : Kind) :
    Tree.leaf.stateCount k = if k = .zero then 0 else 1 := by
  change (∑ w : Letter, if ![Kind.e, Kind.full, Kind.r, Kind.y] w = k then 1 else 0) = _
  cases k <;> decide +kernel

theorem singleton_counts (t : Tree) :
    t.stateCount .e = 1 ∧ t.stateCount .r = t.leaves ∧ t.stateCount .y = t.leaves := by
  induction t with
  | leaf => norm_num [stateCount_leaf, leaves]
  | fork l r il ir =>
      rcases il with ⟨ile,ilr,ily⟩
      rcases ir with ⟨ire,irr,iry⟩
      constructor
      · simp [stateCount_fork, Kind.sum_eq, Kind.merge, ile, ire]
      constructor <;>
        simp [stateCount_fork, Kind.sum_eq, Kind.merge, ile, ilr, ily, ire, irr, iry, leaves,
          Nat.add_comm]

theorem total_count (t : Tree) : t.stateCount .zero + t.survivors = 4 ^ t.leaves := by
  have hs : (∑ k : Kind, t.stateCount k) = 4 ^ t.leaves := by
    simp only [stateCount]
    rw [Finset.sum_comm]
    simp [card_words]
  simpa [Kind.sum_eq, survivors, add_assoc] using hs

theorem survivors_leaf : Tree.leaf.survivors = 4 := by
  norm_num [survivors, stateCount_leaf]

/-- The only forbidden product of two nonzero states is R/Y or Y/R. -/
theorem survivors_fork (l r : Tree) :
    (Tree.fork l r).survivors + 2*l.leaves*r.leaves = l.survivors*r.survivors := by
  have h : (Tree.fork l r).survivors + l.stateCount .r*r.stateCount .y +
      l.stateCount .y*r.stateCount .r = l.survivors*r.survivors := by
    simp [survivors, stateCount_fork, Kind.sum_eq, Kind.merge]
    ring
  rw [(singleton_counts l).2.1, (singleton_counts l).2.2,
    (singleton_counts r).2.1, (singleton_counts r).2.2] at h
  nlinarith [h]

theorem survivors_positive (t : Tree) : 0 < t.survivors := by
  have h := (singleton_counts t).1
  dsimp [survivors]
  omega

theorem survivors_eq_recursive (t : Tree) : t.survivors = t.recursiveSurvivors := by
  induction t with
  | leaf => exact survivors_leaf
  | fork l r il ir =>
      rw [recursiveSurvivors, ← il, ← ir]
      have h := survivors_fork l r
      omega

/-- The exact count of homogeneous linear invariants for the actual source model. -/
theorem dimension_compute (t : Tree) :
    Module.finrank ℝ t.InvariantSpace = 4 ^ t.leaves - t.recursiveSurvivors := by
  rw [invariant_dimension, card_zeroWords, ← survivors_eq_recursive]
  have h := total_count t
  omega

theorem dimension_survivors (t : Tree) :
    Module.finrank ℝ t.InvariantSpace + t.survivors = 4 ^ t.leaves := by
  rw [invariant_dimension, card_zeroWords]
  exact total_count t

/-- One bottom-up merge per internal node; each merge uses the displayed scalar
formula and does not enumerate any leaf words or invariant vectors. -/
theorem merge_count (t : Tree) : t.merges + 1 = t.leaves := by
  induction t with
  | leaf => rfl
  | fork l r il ir => simp only [merges, leaves]; omega

end Tree
end TransversionCount
