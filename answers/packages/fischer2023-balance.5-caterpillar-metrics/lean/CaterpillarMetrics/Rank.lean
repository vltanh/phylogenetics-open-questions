module
public import CaterpillarMetrics.Defs
public noncomputable section

namespace CaterpillarMetrics

open scoped BigOperators

theorem binary_induction {P : Tree → Prop} (base : P .leaf)
    (step : ∀ a b, binary a → binary b → P a → P b → P (fork a b))
    (t : Tree) (ht : binary t) : P t := by
  induction t with
  | leaf => exact base
  | node d children ih =>
    obtain ⟨hd, hchild⟩ := ht
    subst d
    have heq : Tree.node 2 children = fork (children 0) (children 1) := by
      unfold fork
      congr 1
      funext i
      fin_cases i <;> rfl
    rw [heq]
    exact step _ _ (hchild 0) (hchild 1) (ih 0 (hchild 0)) (ih 1 (hchild 1))

@[simp] theorem leaves_fork (a b : Tree) : leaves (fork a b) = leaves a + leaves b := by
  rw [fork, leaves, List.sum_ofFn, Fin.sum_univ_two]
  rfl

@[simp] theorem labels_fork (a b : Tree) :
    internalLabels (fork a b) = rank (fork a b) :: (internalLabels a ++ internalLabels b) := by
  unfold fork
  simp [internalLabels, List.ofFn_succ]

@[simp] theorem rank_fork (a b : Tree) :
    rank (fork a b) =
      (max (rank a) (rank b)).choose 2 + min (rank a) (rank b) + 1 := by
  unfold fork
  rw [rank]
  have hlist : (List.ofFn fun i : Fin 2 => rank (if i.val = 0 then a else b)) = [rank a, rank b] := by
    simp [List.ofFn_succ]
  rw [hlist]
  by_cases h : rank b ≤ rank a
  · simp [h]
  · have h' := (lt_of_not_ge h).le
    simp [h, max_eq_right h', min_eq_left h']

theorem fork_binary (a b : Tree) (ha : binary a) (hb : binary b) : binary (fork a b) := by
  refine ⟨rfl, ?_⟩
  intro i
  fin_cases i
  · exact ha
  · exact hb

theorem binary_leaves_pos (t : Tree) (ht : binary t) : 1 ≤ leaves t := by
  refine binary_induction (P := fun t => 1 ≤ leaves t) (by decide) ?_ t ht
  intro a b _ _ iha ihb
  rw [leaves_fork]
  omega

theorem rank_pos (t : Tree) : 1 ≤ rank t := by
  cases t with
  | leaf => decide
  | node d f => exact Nat.succ_le_succ (Nat.zero_le _)

private theorem choose_two_succ (x : ℕ) : (x+1).choose 2 = x.choose 2+x := by
  rw [show 2=1+1 by decide, Nat.choose_succ_succ', Nat.choose_one_right, add_comm]

private theorem choose_two_at_least (x : ℕ) : x ≤ x.choose 2+1 := by
  induction x with
  | zero => decide
  | succ x ih => rw [choose_two_succ]; omega

theorem rank_lt_parent_left (a b : Tree) : rank a < rank (fork a b) := by
  rw [rank_fork]
  have hmax := le_max_left (rank a) (rank b)
  have hchoose := choose_two_at_least (max (rank a) (rank b))
  have hmin := le_min (rank_pos a) (rank_pos b)
  omega

theorem rank_lt_parent_right (a b : Tree) : rank b < rank (fork a b) := by
  rw [rank_fork]
  have hmax := le_max_right (rank a) (rank b)
  have hchoose := choose_two_at_least (max (rank a) (rank b))
  have hmin := le_min (rank_pos a) (rank_pos b)
  omega

theorem binary_label_le_rank (t : Tree) (ht : binary t) (r : ℕ)
    (hr : r ∈ internalLabels t) : r ≤ rank t := by
  revert hr
  refine binary_induction (P := fun t => r ∈ internalLabels t → r ≤ rank t) ?_ ?_ t ht
  · simp [internalLabels]
  · intro a b _ _ iha ihb hr
    rw [labels_fork, List.mem_cons, List.mem_append] at hr
    rcases hr with h | h | h
    · exact h.le
    · exact (iha h).trans (rank_lt_parent_left a b).le
    · exact (ihb h).trans (rank_lt_parent_right a b).le

private theorem cat_rank_step (n : ℕ) (hn : 1 ≤ n) :
    rank (cat (n+1)) = (rank (cat n)).choose 2+2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  change rank (fork .leaf (cat (m+1))) = _
  rw [rank_fork]
  change (max 1 (rank (cat (m+1)))).choose 2 + min 1 (rank (cat (m+1))) + 1 = _
  rw [max_eq_right (rank_pos _), min_eq_left (rank_pos _)]

private theorem cat_rank_mono : Monotone (fun n => rank (cat n)) := by
  apply monotone_nat_of_le_succ
  intro n
  cases n with
  | zero => decide
  | succ n =>
      change rank (cat (n+1)) ≤ rank (fork .leaf (cat (n+1)))
      exact (rank_lt_parent_right _ _).le

theorem binary_one_leaf (t : Tree) (ht : binary t) (h : leaves t = 1) : t = .leaf := by
  revert h
  refine binary_induction (P := fun t => leaves t = 1 → t = .leaf) (fun _ => rfl) ?_ t ht
  · intro a b ha hb _ _ h
    have ha' := binary_leaves_pos a ha
    have hb' := binary_leaves_pos b hb
    simp only [leaves_fork] at h
    omega

/-- Among fixed-size binary trees, a caterpillar's root rank is maximal. -/
theorem rank_le_caterpillar (t : Tree) (ht : binary t) :
    rank t ≤ rank (cat (leaves t)) := by
  refine binary_induction (P := fun t => rank t ≤ rank (cat (leaves t))) (by decide) ?_ t ht
  · intro a b ha hb iha ihb
    let n := leaves a + leaves b
    have ha' := binary_leaves_pos a ha
    have hb' := binary_leaves_pos b hb
    have hn : 1 ≤ n-1 := by dsimp [n]; omega
    simp only [leaves_fork, rank_fork]
    change _ ≤ rank (cat n)
    rw [show n = (n-1)+1 by omega, cat_rank_step _ hn]
    by_cases hsmall : leaves a = 1 ∨ leaves b = 1
    · have branchA : rank a ≤ rank (cat (n-1)) :=
        iha.trans (cat_rank_mono (show leaves a ≤ n-1 by dsimp [n]; omega))
      have branchB : rank b ≤ rank (cat (n-1)) :=
        ihb.trans (cat_rank_mono (show leaves b ≤ n-1 by dsimp [n]; omega))
      have hchoose := Nat.choose_le_choose 2 (max_le branchA branchB)
      have hm : min (rank a) (rank b) ≤ 1 := by
        rcases hsmall with h | h
        · rw [binary_one_leaf a ha h]
          exact min_le_left _ _
        · rw [binary_one_leaf b hb h]
          exact min_le_right _ _
      omega
    · have branchA : rank a ≤ rank (cat (n-2)) :=
        iha.trans (cat_rank_mono (show leaves a ≤ n-2 by dsimp [n]; omega))
      have branchB : rank b ≤ rank (cat (n-2)) :=
        ihb.trans (cat_rank_mono (show leaves b ≤ n-2 by dsimp [n]; omega))
      have hchoose := Nat.choose_le_choose 2 (max_le branchA branchB)
      have hm := (min_le_left (rank a) (rank b)).trans branchA
      have hn' : 1 ≤ n-2 := by dsimp [n]; omega
      have hstep : rank (cat (n-2)) + 1 ≤ rank (cat (n-1)) := by
        rw [show n-1=(n-2)+1 by omega, cat_rank_step _ hn']
        have := choose_two_at_least (rank (cat (n-2)))
        omega
      have hinc := Nat.choose_le_choose 2 hstep
      rw [choose_two_succ] at hinc
      omega

/-- The absolute distance from the caterpillar rank is the rank deficit. -/
theorem rootRankIdentity (t : Tree) (ht : binary t) :
    Nat.dist (rank t) (rank (cat (leaves t))) = rank (cat (leaves t)) - rank t := by
  have h := rank_le_caterpillar t ht
  unfold Nat.dist
  omega

@[simp] theorem perfect_leaves (h : ℕ) : leaves (perfect h) = 2^h := by
  induction h with
  | zero => decide
  | succ h ih =>
      rw [perfect, leaves_fork, ih, pow_succ]
      omega

theorem perfect_binary (h : ℕ) : binary (perfect h) := by
  induction h with
  | zero => trivial
  | succ h ih => exact fork_binary _ _ ih ih

end CaterpillarMetrics
