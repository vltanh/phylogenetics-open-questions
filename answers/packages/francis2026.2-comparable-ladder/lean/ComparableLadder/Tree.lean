module

public import ComparableLadder.Projection

@[expose] public section

namespace ComparableLadder

namespace Tree

variable {t l r p q : Tree} {a b c : ℕ}

theorem witness (t : Tree) : ∃ i, i ∈ t.leaves := List.exists_mem_of_ne_nil _ (leaves_nonempty _)

theorem labels (h : t.displays a b c) :
    a ∈ t.leaves ∧ b ∈ t.leaves ∧ c ∈ t.leaves := by
  induction t with
  | leaf => contradiction
  | fork l r ih jh =>
    simp only [displays] at h
    simp only [leaves,List.mem_append]
    grind

theorem symm (h : t.displays a b c) : t.displays b a c := by
  induction t with
  | leaf => contradiction
  | fork l r ih jh =>
    simp only [displays] at *
    grind

theorem separate (h : (fork l r).leaves.Nodup) (ha : a ∈ l.leaves) (hb : b ∈ r.leaves) : a ≠ b :=
  (List.nodup_append.mp h).2.2 _ ha _ hb

theorem inside (h : (fork l r).leaves.Nodup) (ha : a ∈ l.leaves) :
    a ∉ r.leaves := fun hb => separate h ha hb rfl

theorem inside' (h : (fork l r).leaves.Nodup) (ha : a ∈ r.leaves) :
    a ∉ l.leaves := fun hb => separate h hb ha rfl

theorem split_false (h : (fork l r).leaves.Nodup) (ha : a ∈ l.leaves) (hb : b ∈ r.leaves) :
    ¬ (fork l r).displays a b c := by
  intro ht
  rw [displays] at ht
  rcases ht with d|d|d|d
  · exact inside' h hb d.2.1
  · exact inside h ha d.1
  · exact inside' h hb (labels d).2.1
  · exact inside h ha (labels d).1

private def Contains (t u : Tree) :=
  (∀ i, i ∈ t.leaves ↔ i ∈ u.leaves) ∧
   ∀ x y z, x ≠ y → z ≠ x → z ≠ y → t.displays x y z → u.displays x y z

private theorem swap_leaves (l r : Tree) (x : ℕ) :
    x ∈ (fork r l).leaves ↔ x ∈ (fork l r).leaves := by
  simp [leaves,or_comm]

private theorem swap_disp (l r : Tree) (x y z : ℕ) :
    (fork r l).displays x y z ↔ (fork l r).displays x y z := by
  simp only [displays]
  tauto

private theorem swapped (h : (fork l r).leaves.Nodup) : (fork r l).leaves.Nodup :=
  List.nodup_append.mpr ⟨(List.nodup_append.mp h).2.1,(List.nodup_append.mp h).1,
    fun _ hx _ hy => (separate h hy hx).symm⟩

private theorem Contains.flipLeft (h : Contains (fork l r) t) : Contains (fork r l) t :=
  ⟨fun i => (swap_leaves _ _ _).trans (h.1 i),
   fun x y z a b c d => h.2 x y z a b c ((swap_disp _ _ _ _ _).mp d)⟩

private theorem Contains.flipRight (h : Contains t (fork p q)) : Contains t (fork q p) :=
  ⟨fun i => (h.1 i).trans (swap_leaves _ _ _).symm,
   fun x y z a b c d => (swap_disp _ _ _ _ _).mpr (h.2 x y z a b c d)⟩

private theorem child (hl : (fork l r).leaves.Nodup) (hp : (fork p q).leaves.Nodup)
    (h : Contains (fork l r) (fork p q)) (ha : a ∈ l.leaves) (hx : a ∈ p.leaves)
    (hb : b ∈ l.leaves) : b ∈ p.leaves := by
  rcases List.mem_append.mp ((h.1 b).mp (List.mem_append_left _ hb)) with hi|hi
  · exact hi
  obtain ⟨c,hc⟩ := witness r
  have d := h.2 a b c (separate hp hx hi) (separate hl ha hc).symm (separate hl hb hc).symm
  apply False.elim
  apply split_false (c := c) hp hx hi
  apply d
  rw [displays]
  exact Or.inl ⟨ha,hb,hc⟩

private theorem sub_left (hl : (fork l r).leaves.Nodup) (hp : (fork p q).leaves.Nodup)
    (h : Contains (fork l r) (fork p q)) (ha : a ∈ l.leaves) (hx : a ∈ p.leaves) :
    Contains l p := by
  have hlp (i : ℕ) (hi : i ∈ l.leaves) := child hl hp h ha hx hi
  have hrq (i : ℕ) (hi : i ∈ r.leaves) : i ∈ q.leaves := by
    obtain ⟨j,hj⟩ := witness q
    rcases List.mem_append.mp ((h.1 j).mpr (List.mem_append_right _ hj)) with hj'|hj'
    · exact False.elim (inside' hp hj (hlp j hj'))
    exact child (swapped hl) (swapped hp) h.flipLeft.flipRight hj' hj hi
  constructor
  · intro i
    refine ⟨hlp i,fun hi => ?_⟩
    rcases List.mem_append.mp ((h.1 i).mpr (List.mem_append_left _ hi)) with hk|hk
    · exact hk
    exact False.elim (inside hp hi (hrq i hk))
  · intro x y z xy zx zy hd
    obtain ⟨h₁,_,h₃⟩ := labels hd
    have hz := inside hp (hlp z h₃)
    have hy := inside hp (hlp x h₁)
    have hh := h.2 x y z xy zx zy (by rw [displays];exact Or.inr (Or.inr (Or.inl hd)))
    rw [displays] at hh
    rcases hh with e|e|e|e
    · exact False.elim (hz e.2.2)
    · exact False.elim (hy e.1)
    · exact e
    exact False.elim (hy (labels e).1)

private theorem sub_right (hl : (fork l r).leaves.Nodup) (hp : (fork p q).leaves.Nodup)
    (h : Contains (fork l r) (fork p q)) (ha : a ∈ l.leaves) (hx : a ∈ p.leaves) :
    Contains r q := by
  obtain ⟨b,hb⟩ := witness r
  have hs := sub_left hl hp h ha hx
  refine sub_left (swapped hl) (swapped hp) h.flipLeft.flipRight hb ?_
  rcases List.mem_append.mp ((h.1 b).mp (List.mem_append_right _ hb)) with hi|hi
  · exact False.elim (inside' hl hb ((hs.1 b).mpr hi))
  exact hi

private theorem many (hl : (fork l r).leaves.Nodup) (a : ℕ)
    (h : ∀ x, x ∈ (fork l r).leaves → x ∈ (leaf a).leaves) : False := by
  obtain ⟨x,hx⟩ := witness l
  obtain ⟨y,hy⟩ := witness r
  have ex := h x (List.mem_append_left _ hx)
  have ey := h y (List.mem_append_right _ hy)
  simp only [leaves,List.mem_singleton] at ex ey
  exact separate hl hx hy (ex.trans ey.symm)

private theorem reconstruct {t u : Tree} (ht : t.leaves.Nodup)
    (hu : u.leaves.Nodup) (h : Contains t u) : Iso t u := by
  induction t generalizing u with
  | leaf x =>
    cases u with
    | leaf y =>
      have hy := (h.1 x).mp (by simp [leaves])
      simp only [leaves,List.mem_singleton] at hy
      subst y
      exact .leaf _
    | fork p q => exact False.elim (many hu x (fun i => (h.1 i).mpr))
  | fork l r il ir =>
    cases u with
    | leaf x => exact False.elim (many ht x (fun i => (h.1 i).mp))
    | fork p q =>
      obtain ⟨hl,hr,_⟩ := List.nodup_append.mp ht
      obtain ⟨hp,hq,_⟩ := List.nodup_append.mp hu
      obtain ⟨a,ha⟩ := witness l
      rcases List.mem_append.mp ((h.1 a).mp (List.mem_append_left _ ha)) with hx|hx
      · exact .fork (il hl hp (sub_left ht hu h ha hx))
          (ir hr hq (sub_right ht hu h ha hx))
      · exact .swap (il hl hq (sub_left ht (swapped hu) h.flipRight ha hx))
          (ir hr hp (sub_right ht (swapped hu) h.flipRight ha hx))

theorem triples_determine (t u : Tree) (ht : t.leaves.Nodup)
    (hu : u.leaves.Nodup) (same : ∀ i, i ∈ t.leaves ↔ i ∈ u.leaves)
    (incl : ∀ x y z, x < y → z ≠ x → z ≠ y → t.displays x y z → u.displays x y z) :
    Iso t u := by
  apply reconstruct ht hu
  refine ⟨same, ?_⟩
  intro x y z xy zx zy hd
  rcases xy.lt_or_gt with h|h
  · exact incl x y z h zx zy hd
  exact symm (incl y x z h zy zx (symm hd))

theorem iso_label {u : Tree} (h : Iso t u) (i : ℕ) : i ∈ t.leaves ↔ i ∈ u.leaves := by
  rw [← trace_x (b := i) (c := i), ← trace_x (b := i) (c := i), trace_iso h]

end Tree

def path (k : ℕ) : List Tree → Tree
  | [] => .leaf k
  | t :: ts => .fork t (path k ts)

theorem path_labels (k : ℕ) (ts : List Tree) :
    (path k ts).leaves = extra ts ++ [k] := by
  induction ts <;> simp_all [path,Tree.leaves,extra]

theorem path_trace (a b c k : ℕ) (ts : List Tree) :
    traceT a b c (path k ts) = paint a b c ts (atomT a b c k) := by
  induction ts <;> simp_all [path,paint,traceT]

theorem path_chunks {k : ℕ} {ts us : List Tree} (hk : k ∉ extra ts)
    (h : Tree.Iso (path k ts) (path k us)) : List.Forall₂ Tree.Iso ts us := by
  induction ts generalizing us with
  | nil =>
    cases us with
    | nil => exact .nil
    | cons => cases h
  | cons t ts ih =>
    cases us with
    | nil => cases h
    | cons u us =>
      have he : extra (t :: ts) = t.leaves ++ extra ts := by simp [extra]
      rw [he,List.mem_append,not_or] at hk
      rw [path,path] at h
      cases h with
      | fork h₁ h₂ => exact .cons h₁ (ih hk.2 h₂)
      | swap h₁ _ => exact False.elim (hk.1 ((Tree.iso_label h₁ k).mpr (by simp [path_labels])))

end ComparableLadder
