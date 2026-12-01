import ClonalMDMT.Defs

namespace ClonalMDMT

theorem prefix_refl (p : Path) : Prefix p p := ⟨[], by simp⟩

theorem prefix_trans {p q r : Path} (h : Prefix p q) (k : Prefix q r) : Prefix p r := by
  rcases h with ⟨x, rfl⟩
  rcases k with ⟨y, rfl⟩
  exact ⟨x ++ y, by simp [List.append_assoc]⟩

theorem prefix_length {p q : Path} (h : Prefix p q) : p.length ≤ q.length := by
  rcases h with ⟨x, rfl⟩
  simp

theorem prefix_eq_of_length {p q : Path} (h : Prefix p q)
    (he : p.length = q.length) : p = q := by
  rcases h with ⟨x, rfl⟩
  have hx : x.length = 0 := by
    simp only [List.length_append] at he
    omega
  have : x = [] := List.length_eq_zero_iff.mp hx
  simp [this]

theorem prefix_strict {p q : Path} (h : Prefix p q) (hne : p ≠ q) :
    p.length < q.length := by
  have hle := prefix_length h
  by_contra hn
  have he : p.length = q.length := by omega
  exact hne (prefix_eq_of_length h he)

theorem prefix_between {p q r : Path} (h : Prefix p q) (k : Prefix q r)
    (he : p = r) : p = q := by
  have h₁ := prefix_length h
  have h₂ := prefix_length k
  apply prefix_eq_of_length h
  simp only [← he] at h₂
  omega

@[simp] theorem branch_length (d : ℕ) : (branch d).length = d := by
  simp [branch]

theorem branch_prefix {i j : ℕ} (h : i ≤ j) : Prefix (branch i) (branch j) := by
  refine ⟨List.replicate (j - i) true, ?_⟩
  simp only [branch, ← List.replicate_add]
  congr 1
  omega

theorem side_prefix {d j : ℕ} (h : d ≤ j) :
    Prefix (branch d) (branch j ++ [false]) :=
  prefix_trans (branch_prefix h) ⟨[false], rfl⟩

theorem leaves_pos (S : Species α) : 1 ≤ S.leaves.length := by
  induction S with
  | leaf a => simp [Species.leaves]
  | fork L R ihL ihR => simp only [Species.leaves, List.length_append]; omega

theorem leaf_mem {S : Species α} {p : Path} {a : α} (h : LeafAt S p a) :
    a ∈ S.leaves := by
  induction h with
  | here a => simp [Species.leaves]
  | left h ih => simp [Species.leaves, ih]
  | right h ih => simp [Species.leaves, ih]

/-- A binary tree with n leaves has no root-to-leaf path longer than n−1. -/
theorem leaf_path_bound {S : Species α} {p : Path} {a : α} (h : LeafAt S p a) :
    p.length + 1 ≤ S.leaves.length := by
  induction h with
  | here a => simp [Species.leaves]
  | @left L R p a h ih =>
      have hp := leaves_pos R
      simp only [List.length_cons, Species.leaves, List.length_append]
      omega
  | @right L R p a h ih =>
      have hp := leaves_pos L
      simp only [List.length_cons, Species.leaves, List.length_append]
      omega

theorem leaf_path_unique {S : Species α} (hu : S.unique) {p q : Path} {a : α}
    (h : LeafAt S p a) (k : LeafAt S q a) : p = q := by
  induction h generalizing q with
  | here a => cases k; rfl
  | @left L R p a h ih =>
      cases k with
      | left k => exact congrArg (List.cons false) (ih hu.1 k)
      | right k => exact False.elim (hu.2.2 a (leaf_mem h) (leaf_mem k))
  | @right L R p a h ih =>
      cases k with
      | left k => exact False.elim (hu.2.2 a (leaf_mem k) (leaf_mem h))
      | right k => exact congrArg (List.cons true) (ih hu.2.1 k)

theorem clone_mem (a : α) (T : Shape) : a ∈ (clone a T).leaves := by
  induction T with
  | leaf => simp [clone, Gene.leaves]
  | fork w L R ihL ihR => simp [clone, Gene.leaves, ihL]

theorem pad_mem {a : α} (bs : List α) {G : Gene α} (h : a ∈ G.leaves) :
    a ∈ (pad bs G).leaves := by
  induction bs with
  | nil => exact h
  | cons b bs ih => simp [pad, Gene.leaves, ih]

theorem placement_leaf {S : Species α} {G : Gene α} {p : Path}
    (M : Placement S G p) {a : α} (ha : a ∈ G.leaves) :
    ∃ A, LeafAt S A a ∧ Prefix p A := by
  induction M with
  | @leaf b q hb =>
      have he : a = b := by simpa [Gene.leaves] using ha
      subst a
      exact ⟨q, hb, prefix_refl q⟩
  | @fork w L R p q r hl hr l rr ihL ihR =>
      simp only [Gene.leaves, List.mem_append] at ha
      rcases ha with ha | ha
      · obtain ⟨A, hA, hp⟩ := ihL ha
        exact ⟨A, hA, prefix_trans hl hp⟩
      · obtain ⟨A, hA, hp⟩ := ihR ha
        exact ⟨A, hA, prefix_trans hr hp⟩

def Placement.weaken : {G : Gene α} → {p : Path} → Placement S G p → WeakPlacement S G p
  | _, _, .leaf h => .leaf h (prefix_refl _)
  | _, _, .fork hl hr l r => .fork hl hr l.weaken r.weaken

@[simp] theorem weaken_cost {S : Species α} {G : Gene α} {p : Path}
    (M : Placement S G p) : M.weaken.cost = M.cost := by
  induction M <;> simp_all [Placement.weaken, Placement.cost, WeakPlacement.cost]

/-- Pushing leaves down to their labelled species cannot increase cost.
This proves the bridge from the paper's weak leaf convention, rather than
assuming that all permitted maps preserve leaves. -/
theorem normalize {S : Species α} {G : Gene α} {p : Path}
    (M : WeakPlacement S G p) :
    ∃ q, ∃ N : Placement S G q, Prefix p q ∧ N.cost ≤ M.cost := by
  induction M with
  | @leaf a p q h hp => exact ⟨q, .leaf h, hp, by simp [Placement.cost, WeakPlacement.cost]⟩
  | @fork w L R p q r hl hr l rr ihL ihR =>
      obtain ⟨q', l', hq, hcL⟩ := ihL
      obtain ⟨rp, rightN, hr', hcR⟩ := ihR
      let N : Placement S (.fork w L R) p :=
        .fork (prefix_trans hl hq) (prefix_trans hr hr') l' rightN
      refine ⟨p, N, prefix_refl p, ?_⟩
      have hdup : (p = q' ∨ p = rp) → (p = q ∨ p = r) := by
        intro he
        rcases he with he | he
        · exact Or.inl (prefix_between hl hq he)
        · exact Or.inr (prefix_between hr hr' he)
      simp only [N, Placement.cost, WeakPlacement.cost]
      split_ifs with hnew hold hold
      · omega
      · exact False.elim (hold (hdup hnew))
      · omega
      · omega

@[simp] theorem caterpillar_leaves (bs : List α) (a : α) :
    (caterpillar bs a).leaves = bs ++ [a] := by
  induction bs <;> simp_all [caterpillar, Species.leaves]

theorem caterpillar_unique {bs : List α} {a : α} (hn : (bs ++ [a]).Nodup) :
    (caterpillar bs a).unique := by
  revert hn
  induction bs with
  | nil => intro hn; trivial
  | cons b bs ih =>
      intro hn
      simp only [List.cons_append, List.nodup_cons] at hn
      refine ⟨trivial, ih hn.2, ?_⟩
      intro x hx hy
      have he : x = b := by simpa [Species.leaves] using hx
      subst x
      exact hn.1 (by simpa using hy)

theorem caterpillar_target {bs : List α} {a : α} (hn : (bs ++ [a]).Nodup) :
    Target (caterpillar bs a) bs a := by
  exact ⟨caterpillar_unique hn, by simp⟩

end ClonalMDMT
