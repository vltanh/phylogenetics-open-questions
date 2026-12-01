import BinaryUltrametricDeletion.Defs

/-!
# A concrete positive binary tree for every normalized deletion

`HeightTree` is a finite full binary tree, rather than a predicate asserting
ultrametricity.  Its internal labels are twice the height above its leaves.
`WellFormed` requires every child to have strictly smaller height and requires
the two child leaf sets to be disjoint.  Thus every edge has positive length.
The rational path functions below verify the interpretation of those labels.

The caterpillar `coverTree` has exactly the retained labels and realizes the
unperturbed distance matrix.  No vertex-cover assumption is needed here; that
assumption is used separately to show the perturbed matrix is unperturbed on
these labels.
-/

namespace BinaryUltrametricDeletion

inductive HeightTree (α : Type*) where
  | leaf (label : α)
  | fork (height : ℕ) (left right : HeightTree α)

namespace HeightTree

variable {α : Type*} [DecidableEq α]

def rootHeight : HeightTree α → ℕ
  | .leaf _ => 0
  | .fork h _ _ => h

def leaves : HeightTree α → Finset α
  | .leaf a => {a}
  | .fork _ l r => l.leaves ∪ r.leaves

def WellFormed : HeightTree α → Prop
  | .leaf _ => True
  | .fork h l r =>
      l.WellFormed ∧ r.WellFormed ∧ l.rootHeight < h ∧
        r.rootHeight < h ∧ Disjoint l.leaves r.leaves

/-- The height of the least common ancestor, with the doubled-height
convention.  The function is used only on labels in the tree. -/
def pairDistance : HeightTree α → α → α → ℕ
  | .leaf _, _, _ => 0
  | .fork h l r, x, y =>
      if x ∈ l.leaves ∧ y ∈ l.leaves then l.pairDistance x y
      else if x ∈ r.leaves ∧ y ∈ r.leaves then r.pairDistance x y
      else h

theorem pair_fork_left (h : ℕ) (l r : HeightTree α) {x y : α}
    (hx : x ∈ l.leaves) (hy : y ∈ l.leaves) :
    (HeightTree.fork h l r).pairDistance x y = l.pairDistance x y := by
  rw [pairDistance, if_pos ⟨hx, hy⟩]

theorem pair_fork_right (h : ℕ) (l r : HeightTree α)
    (hd : Disjoint l.leaves r.leaves) {x y : α}
    (hx : x ∈ r.leaves) (hy : y ∈ r.leaves) :
    (HeightTree.fork h l r).pairDistance x y = r.pairDistance x y := by
  have hnot : ¬ (x ∈ l.leaves ∧ y ∈ l.leaves) := by
    intro hh
    exact Finset.disjoint_left.mp hd hh.1 hx
  rw [pairDistance, if_neg hnot, if_pos ⟨hx, hy⟩]

theorem pair_fork_left_right (h : ℕ) (l r : HeightTree α)
    (hd : Disjoint l.leaves r.leaves) {x y : α}
    (hx : x ∈ l.leaves) (hy : y ∈ r.leaves) :
    (HeightTree.fork h l r).pairDistance x y = h := by
  have hnotl : ¬ (x ∈ l.leaves ∧ y ∈ l.leaves) := by
    intro hh
    exact Finset.disjoint_left.mp hd hh.2 hy
  have hnotr : ¬ (x ∈ r.leaves ∧ y ∈ r.leaves) := by
    intro hh
    exact Finset.disjoint_left.mp hd hx hh.1
  rw [pairDistance, if_neg hnotl, if_neg hnotr]

theorem pair_fork_right_left (h : ℕ) (l r : HeightTree α)
    (hd : Disjoint l.leaves r.leaves) {x y : α}
    (hx : x ∈ r.leaves) (hy : y ∈ l.leaves) :
    (HeightTree.fork h l r).pairDistance x y = h := by
  have hnotl : ¬ (x ∈ l.leaves ∧ y ∈ l.leaves) := by
    intro hh
    exact Finset.disjoint_left.mp hd hh.1 hx
  have hnotr : ¬ (x ∈ r.leaves ∧ y ∈ r.leaves) := by
    intro hh
    exact Finset.disjoint_left.mp hd hy hh.2
  rw [pairDistance, if_neg hnotl, if_neg hnotr]

theorem pair_self (t : HeightTree α) (ht : t.WellFormed)
    {x : α} (hx : x ∈ t.leaves) : t.pairDistance x x = 0 := by
  revert ht hx
  induction t with
  | leaf a => intro _ _; rfl
  | fork h l r ihl ihr =>
      intro ht hx
      rcases Finset.mem_union.mp hx with hx | hx
      · rw [pair_fork_left h l r hx hx]
        exact ihl ht.1 hx
      · rw [pair_fork_right h l r ht.2.2.2.2 hx hx]
        exact ihr ht.2.1 hx

/-- Actual edge length, not merely an order comparison of node labels. -/
def edgeLength (parent child : ℕ) : ℚ :=
  ((parent : ℚ) - (child : ℚ)) / 2

theorem edgeLength_pos {parent child : ℕ} (h : child < parent) :
    0 < edgeLength parent child := by
  unfold edgeLength
  exact div_pos (sub_pos.mpr (by exact_mod_cast h)) (by norm_num)

/-- Sum of edge lengths on the unique root-to-label path. -/
def rootPathLength : HeightTree α → α → ℚ
  | .leaf _, _ => 0
  | .fork h l r, x =>
      if x ∈ l.leaves then edgeLength h l.rootHeight + l.rootPathLength x
      else edgeLength h r.rootHeight + r.rootPathLength x

theorem rootPathLength_eq (t : HeightTree α) (ht : t.WellFormed)
    {x : α} (hx : x ∈ t.leaves) :
    t.rootPathLength x = (t.rootHeight : ℚ) / 2 := by
  revert ht hx
  induction t with
  | leaf a => intro _ _; simp [rootPathLength, rootHeight]
  | fork h l r ihl ihr =>
      intro ht hx
      by_cases hxl : x ∈ l.leaves
      · rw [rootPathLength, if_pos hxl, ihl ht.1 hxl]
        simp only [rootHeight, edgeLength]
        ring
      · have hxr : x ∈ r.leaves := (Finset.mem_union.mp hx).resolve_left hxl
        rw [rootPathLength, if_neg hxl, ihr ht.2.1 hxr]
        simp only [rootHeight, edgeLength]
        ring

/-- Sum of edge lengths on the unique undirected leaf-to-leaf path. -/
def pairPathLength : HeightTree α → α → α → ℚ
  | .leaf _, _, _ => 0
  | .fork h l r, x, y =>
      if x ∈ l.leaves ∧ y ∈ l.leaves then l.pairPathLength x y
      else if x ∈ r.leaves ∧ y ∈ r.leaves then r.pairPathLength x y
      else (HeightTree.fork h l r).rootPathLength x + (HeightTree.fork h l r).rootPathLength y

theorem pairPathLength_eq (t : HeightTree α) (ht : t.WellFormed)
    {x y : α} (hx : x ∈ t.leaves) (hy : y ∈ t.leaves) :
    t.pairPathLength x y = (t.pairDistance x y : ℚ) := by
  revert ht hx hy
  induction t with
  | leaf a => intro _ _ _; simp [pairPathLength, pairDistance]
  | fork h l r ihl ihr =>
      intro ht hx hy
      simp only [pairPathLength, pairDistance]
      split_ifs with hl hr
      · exact ihl ht.1 hl.1 hl.2
      · exact ihr ht.2.1 hr.1 hr.2
      · rw [rootPathLength_eq (.fork h l r) ht hx,
          rootPathLength_eq (.fork h l r) ht hy]
        simp only [rootHeight]
        ring

end HeightTree

open HeightTree

/-- Exactly those labels not deleted by a normalized deletion. -/
def kept {n : ℕ} (C : Finset (Fin n)) (x : Label n) : Prop :=
  x.2 = false ∨ x.1 ∉ C

theorem mem_retained_cover {n : ℕ} (C : Finset (Fin n)) (x : Label n) :
    x ∈ retained (coverDeletions C) ↔ kept C x := by
  rcases x with ⟨i, b⟩
  cases b <;> simp [retained, coverDeletions, u, kept]

/-- A surviving pair is a cherry; a covered group keeps its anchor alone. -/
def groupTree {n : ℕ} (C : Finset (Fin n)) (i : Fin n) : HeightTree (Label n) :=
  if i ∈ C then .leaf (w i)
  else .fork (4 * n) (.leaf (u i)) (.leaf (w i))

theorem mem_groupTree {n : ℕ} (C : Finset (Fin n)) (i : Fin n) (x : Label n) :
    x ∈ (groupTree C i).leaves ↔ x.1 = i ∧ kept C x := by
  rcases x with ⟨j, b⟩
  by_cases hji : j = i
  · subst j
    cases b <;> by_cases hi : i ∈ C <;>
      simp [groupTree, leaves, kept, u, w, hi]
  · cases b <;> by_cases hi : i ∈ C <;>
      simp [groupTree, leaves, kept, u, w, hi, hji]

theorem groupTree_wellFormed {n : ℕ} (C : Finset (Fin n)) (i : Fin n) :
    (groupTree C i).WellFormed := by
  have hn : 0 < n := lt_of_le_of_lt (Nat.zero_le i.val) i.isLt
  by_cases hi : i ∈ C
  · simp [groupTree, hi, WellFormed]
  · simp [groupTree, hi, WellFormed, rootHeight, leaves, u, w] <;> omega

theorem groupTree_height_le {n : ℕ} (C : Finset (Fin n)) (i : Fin n) :
    (groupTree C i).rootHeight ≤ 4 * n := by
  by_cases hi : i ∈ C <;> simp [groupTree, hi, rootHeight]

theorem groupTree_pair {n : ℕ} (C : Finset (Fin n)) (i : Fin n)
    {x y : Label n} (hx : x ∈ (groupTree C i).leaves)
    (hy : y ∈ (groupTree C i).leaves) :
    (groupTree C i).pairDistance x y = canonicalDistance n x y := by
  by_cases hi : i ∈ C
  · simp only [groupTree, if_pos hi, leaves, Finset.mem_singleton] at hx hy
    subst x
    subst y
    simp [groupTree, hi, pairDistance, canonicalDistance]
  · simp only [groupTree, if_neg hi, leaves, Finset.mem_union,
      Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
      simp [groupTree, hi, pairDistance, leaves, canonicalDistance, u, w]

/-- The prefix through group `k`, with a strictly increasing merge height. -/
def prefixTree {n : ℕ} (C : Finset (Fin n)) (k : ℕ) (hk : k < n) :
    HeightTree (Label n) :=
  match k with
  | 0 => groupTree C ⟨0, hk⟩
  | k + 1 => .fork (4 * n + (k + 1) + 1)
      (prefixTree C k (by omega)) (groupTree C ⟨k + 1, hk⟩)

theorem prefixTree_height_le {n : ℕ} (C : Finset (Fin n)) (k : ℕ) (hk : k < n) :
    (prefixTree C k hk).rootHeight ≤ 4 * n + k + 1 := by
  cases k with
  | zero =>
      change (groupTree C ⟨0, hk⟩).rootHeight ≤ 4 * n + 0 + 1
      have hh := groupTree_height_le C ⟨0, hk⟩
      omega
  | succ k => simp [prefixTree, rootHeight]

theorem mem_prefixTree {n : ℕ} (C : Finset (Fin n)) (k : ℕ)
    (hk : k < n) (x : Label n) :
    x ∈ (prefixTree C k hk).leaves ↔ x.1.val ≤ k ∧ kept C x := by
  induction k with
  | zero =>
      rw [prefixTree, mem_groupTree]
      constructor
      · rintro ⟨hi, hkeep⟩
        have hv := congrArg Fin.val hi
        exact ⟨by simpa using hv.le, hkeep⟩
      · rintro ⟨hv, hkeep⟩
        refine ⟨Fin.ext ?_, hkeep⟩
        change x.1.val = 0
        omega
  | succ k ih =>
      change x ∈ (prefixTree C k (by omega)).leaves ∪
        (groupTree C ⟨k + 1, hk⟩).leaves ↔ _
      rw [Finset.mem_union, ih (by omega), mem_groupTree]
      constructor
      · rintro (⟨hv, hkeep⟩ | ⟨hi, hkeep⟩)
        · exact ⟨by omega, hkeep⟩
        · have hv := congrArg Fin.val hi
          exact ⟨by simpa using hv.le, hkeep⟩
      · rintro ⟨hv, hkeep⟩
        by_cases hprev : x.1.val ≤ k
        · exact Or.inl ⟨hprev, hkeep⟩
        · refine Or.inr ⟨Fin.ext ?_, hkeep⟩
          change x.1.val = k + 1
          omega

theorem prefixTree_wellFormed {n : ℕ} (C : Finset (Fin n)) (k : ℕ) (hk : k < n) :
    (prefixTree C k hk).WellFormed := by
  induction k with
  | zero => exact groupTree_wellFormed C ⟨0, hk⟩
  | succ k ih =>
      refine ⟨ih (by omega), groupTree_wellFormed C ⟨k + 1, hk⟩, ?_, ?_, ?_⟩
      · have hh := prefixTree_height_le C k (by omega)
        omega
      · have hh := groupTree_height_le C ⟨k + 1, hk⟩
        omega
      · apply Finset.disjoint_left.mpr
        intro x hx hy
        have hxv := ((mem_prefixTree C k (by omega) x).mp hx).1
        have hyi := ((mem_groupTree C ⟨k + 1, hk⟩ x).mp hy).1
        have hyv : x.1.val = k + 1 := congrArg Fin.val hyi
        omega

theorem prefixTree_pair {n : ℕ} (C : Finset (Fin n)) (k : ℕ) (hk : k < n)
    {x y : Label n} (hx : x ∈ (prefixTree C k hk).leaves)
    (hy : y ∈ (prefixTree C k hk).leaves) :
    (prefixTree C k hk).pairDistance x y = canonicalDistance n x y := by
  induction k generalizing x y with
  | zero => exact groupTree_pair C ⟨0, hk⟩ hx hy
  | succ k ih =>
      have hd : Disjoint (prefixTree C k (by omega)).leaves
          (groupTree C ⟨k + 1, hk⟩).leaves :=
        (prefixTree_wellFormed C (k + 1) hk).2.2.2.2
      change x ∈ (prefixTree C k (by omega)).leaves ∪
        (groupTree C ⟨k + 1, hk⟩).leaves at hx
      change y ∈ (prefixTree C k (by omega)).leaves ∪
        (groupTree C ⟨k + 1, hk⟩).leaves at hy
      change (HeightTree.fork (4 * n + (k + 1) + 1) (prefixTree C k (by omega))
        (groupTree C ⟨k + 1, hk⟩)).pairDistance x y = _
      rcases Finset.mem_union.mp hx with hx | hx <;>
        rcases Finset.mem_union.mp hy with hy | hy
      · rw [pair_fork_left _ _ _ hx hy]
        exact ih (by omega) hx hy
      · rw [pair_fork_left_right _ _ _ hd hx hy]
        have hxv := ((mem_prefixTree C k (by omega) x).mp hx).1
        have hyi := ((mem_groupTree C ⟨k + 1, hk⟩ y).mp hy).1
        have hyv : y.1.val = k + 1 := congrArg Fin.val hyi
        have hidx : x.1 ≠ y.1 := by
          intro heq
          have := congrArg Fin.val heq
          omega
        have hxy : x ≠ y := fun heq => hidx (congrArg Prod.fst heq)
        have hmax : max x.1.val y.1.val = y.1.val := max_eq_right (by omega)
        simp only [canonicalDistance, if_neg hxy, if_neg hidx, crossHeight, hmax]
        omega
      · rw [pair_fork_right_left _ _ _ hd hx hy]
        have hxi := ((mem_groupTree C ⟨k + 1, hk⟩ x).mp hx).1
        have hxv : x.1.val = k + 1 := congrArg Fin.val hxi
        have hyv := ((mem_prefixTree C k (by omega) y).mp hy).1
        have hidx : x.1 ≠ y.1 := by
          intro heq
          have := congrArg Fin.val heq
          omega
        have hxy : x ≠ y := fun heq => hidx (congrArg Prod.fst heq)
        have hmax : max x.1.val y.1.val = x.1.val := max_eq_left (by omega)
        simp only [canonicalDistance, if_neg hxy, if_neg hidx, crossHeight, hmax]
        omega
      · rw [pair_fork_right _ _ _ hd hx hy]
        exact groupTree_pair C ⟨k + 1, hk⟩ hx hy

def coverTree {n : ℕ} (hn : 0 < n) (C : Finset (Fin n)) : HeightTree (Label n) :=
  prefixTree C (n - 1) (by omega)

theorem coverTree_wellFormed {n : ℕ} (hn : 0 < n) (C : Finset (Fin n)) :
    (coverTree hn C).WellFormed :=
  prefixTree_wellFormed C (n - 1) (by omega)

theorem coverTree_leaves {n : ℕ} (hn : 0 < n) (C : Finset (Fin n)) :
    (coverTree hn C).leaves = retained (coverDeletions C) := by
  apply Finset.ext
  intro x
  rw [coverTree, mem_prefixTree, mem_retained_cover]
  have hx : x.1.val ≤ n - 1 := by have := x.1.isLt; omega
  simp [hx]

theorem coverTree_pair {n : ℕ} (hn : 0 < n) (C : Finset (Fin n))
    {x y : Label n} (hx : x ∈ retained (coverDeletions C))
    (hy : y ∈ retained (coverDeletions C)) :
    (coverTree hn C).pairDistance x y = canonicalDistance n x y := by
  have hxt : x ∈ (coverTree hn C).leaves := by rw [coverTree_leaves]; exact hx
  have hyt : y ∈ (coverTree hn C).leaves := by rw [coverTree_leaves]; exact hy
  exact prefixTree_pair C (n - 1) (by omega) hxt hyt

/-- Explicit full-binary, positive-edge witness, including the actual path sum. -/
theorem canonical_tree_witness {n : ℕ} (hn : 0 < n) (C : Finset (Fin n)) :
    ∃ t : HeightTree (Label n), t.WellFormed ∧
      t.leaves = retained (coverDeletions C) ∧
      (∀ x ∈ t.leaves, t.rootPathLength x = (t.rootHeight : ℚ) / 2) ∧
      (∀ x ∈ t.leaves, ∀ y ∈ t.leaves,
        t.pairPathLength x y = (canonicalDistance n x y : ℚ)) := by
  refine ⟨coverTree hn C, coverTree_wellFormed hn C, coverTree_leaves hn C, ?_, ?_⟩
  · intro x hx
    exact rootPathLength_eq _ (coverTree_wellFormed hn C) hx
  · intro x hx y hy
    rw [pairPathLength_eq _ (coverTree_wellFormed hn C) hx hy]
    have hxr : x ∈ retained (coverDeletions C) := by rw [← coverTree_leaves hn C]; exact hx
    have hyr : y ∈ retained (coverDeletions C) := by rw [← coverTree_leaves hn C]; exact hy
    rw [coverTree_pair hn C hxr hyr]

end BinaryUltrametricDeletion
