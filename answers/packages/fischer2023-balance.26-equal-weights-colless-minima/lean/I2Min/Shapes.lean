module

public import I2Min.Defs

public noncomputable section

namespace I2Min

theorem Tree.size_pos (t : Tree) : 0 < t.size := by
  induction t with
  | leaf => decide
  | fork l r hl hr => change 0 < l.size + r.size; omega

theorem Tree.size_eq_one {t : Tree} (h : t.size = 1) : t = .leaf := by
  cases t with
  | leaf => rfl
  | fork l r =>
    have hl := l.size_pos
    have hr := r.size_pos
    simp only [Tree.size] at h
    omega

theorem toll_comm (i j : ℕ) : toll i j = toll j i := by
  simp only [toll, max_comm, min_comm, Nat.add_comm]

theorem toll_nonneg (i j : ℕ) : 0 ≤ toll i j := by
  unfold toll
  positivity

theorem Tree.raw_nonneg (t : Tree) : 0 ≤ t.raw := by
  induction t with
  | leaf => simp [Tree.raw]
  | fork l r hl hr =>
    simp only [Tree.raw]
    exact add_nonneg (add_nonneg hl hr) (toll_nonneg _ _)

/-- Select the child orientation encoded by the balanced-parentheses word. -/
@[expose] def Tree.canonical : Tree → Tree
  | .leaf => .leaf
  | .fork l r =>
    if l.code ≤ r.code then .fork l.canonical r.canonical else .fork r.canonical l.canonical

private def readSymbol (token : ℕ) (stack : List (Option Tree)) : List (Option Tree) :=
  match token, stack with
  | 0, stack => none :: stack
  | 1, none :: rest => some .leaf :: rest
  | 1, some l :: some r :: none :: rest => some (.fork l r) :: rest
  | _, _ => []

private theorem fold_code (t : Tree) (tail : List (Option Tree)) :
    t.code.foldr readSymbol tail = some t.canonical :: tail := by
  induction t generalizing tail with
  | leaf => rfl
  | fork l r hl hr =>
    by_cases h : l.code ≤ r.code
    · simp [Tree.code, Tree.canonical, h, List.foldr_append, hl, hr, readSymbol]
    · simp [Tree.code, Tree.canonical, h, List.foldr_append, hl, hr, readSymbol]

theorem Tree.canonical_size (t : Tree) : t.canonical.size = t.size := by
  induction t with
  | leaf => rfl
  | fork l r hl hr =>
    simp only [Tree.canonical, Tree.size]
    split <;> simp [Tree.size, hl, hr, Nat.add_comm]

theorem Tree.canonical_raw (t : Tree) : t.canonical.raw = t.raw := by
  induction t with
  | leaf => rfl
  | fork l r hl hr =>
    simp only [Tree.canonical, Tree.raw]
    split <;> simp [Tree.raw, hl, hr, Tree.canonical_size, toll_comm, add_comm]

theorem Tree.canonical_code (t : Tree) : t.canonical.code = t.code := by
  induction t with
  | leaf => rfl
  | fork l r hl hr =>
    by_cases h : l.code ≤ r.code
    · simp [Tree.canonical, Tree.code, h, hl, hr]
    · have h' : r.code ≤ l.code := le_of_not_ge h
      simp [Tree.canonical, Tree.code, h, h', hl, hr]

theorem Tree.code_fork_comm (l r : Tree) : (l.fork r).code = (r.fork l).code := by
  rcases lt_trichotomy l.code r.code with h | h | h
  · simp [Tree.code, h.le, not_le.mpr h]
  · simp [Tree.code, h]
  · simp [Tree.code, h.le, not_le.mpr h]

theorem Tree.code_eq_iff_canonical_eq (l r : Tree) :
    l.code = r.code ↔ l.canonical = r.canonical := by
  constructor
  · intro h
    have hf := congrArg (fun xs => xs.foldr readSymbol []) h
    simpa only [fold_code, List.cons.injEq, Option.some.injEq, and_true] using hf
  · intro h
    rw [← l.canonical_code, ← r.canonical_code, h]

theorem Tree.raw_of_code_eq {l r : Tree} (h : l.code = r.code) : l.raw = r.raw := by
  rw [← l.canonical_raw, ← r.canonical_raw, (l.code_eq_iff_canonical_eq r).mp h]

theorem Tree.size_of_code_eq {l r : Tree} (h : l.code = r.code) : l.size = r.size := by
  rw [← l.canonical_size, ← r.canonical_size, (l.code_eq_iff_canonical_eq r).mp h]

/- Enumeration lemmas adapted from IMoments.Branching (Apache-2.0). -/
theorem size_of_mem_allTrees {n : ℕ} {t : Tree} (ht : t ∈ allTrees n) : t.size = n := by
  induction n using Nat.strong_induction_on generalizing t with
  | ind n ih =>
      cases n with
      | zero => simp [allTrees] at ht
      | succ n =>
          cases n with
          | zero =>
              have he : t = Tree.leaf := by simpa [allTrees] using ht
              simp [he, Tree.size]
          | succ n =>
              rw [allTrees] at ht
              obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp ht
              obtain ⟨⟨l,r⟩, hlr, rfl⟩ := Finset.mem_image.mp hi
              have hpair := Finset.mem_product.mp hlr
              have hib := i.isLt
              rw [Tree.size, ih (i.val+1) (by omega) hpair.1,
                ih (n+1-i.val) (by omega) hpair.2]
              omega

theorem Tree.mem_allTrees (t : Tree) : t ∈ allTrees t.size := by
  induction t with
  | leaf => simp [Tree.size, allTrees]
  | fork l r hl hr =>
      have hL := l.size_pos
      have hR := r.size_pos
      let n := l.size+r.size-2
      have hsum : l.size+r.size = n+2 := by omega
      let i : Fin (n+1) := ⟨l.size-1, by omega⟩
      have hiL : i.val+1 = l.size := by dsimp [i]; omega
      have hiR : n+1-i.val = r.size := by dsimp [i, n]; omega
      rw [Tree.size, hsum, allTrees]
      apply Finset.mem_biUnion.mpr
      refine ⟨i, Finset.mem_univ _, Finset.mem_image.mpr ⟨(l,r), ?_, rfl⟩⟩
      exact Finset.mem_product.mpr ⟨by simpa only [hiL] using hl, by simpa only [hiR] using hr⟩

end I2Min
