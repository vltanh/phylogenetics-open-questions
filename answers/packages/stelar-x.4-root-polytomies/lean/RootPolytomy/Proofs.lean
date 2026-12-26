module

public import RootPolytomy.Defs

public section

namespace RootPolytomy

open scoped Classical

variable {X : Type}

@[simp] theorem mem_leaves [Fintype X] {T : RootedTree X} {x : X} :
    x ∈ leaves T ↔ ∃ p, HasPath T x p := by
  classical
  simp [leaves]

theorem path_graft {T : RootedTree (Option X)} {x : Option X} {p : List ℕ} :
    HasPath (graft T) x p ↔
      (∃ q, p = 0 :: q ∧ HasPath T x q) ∨ (x = none ∧ p = [1]) := by
  constructor
  · intro hp
    change HasPath (.node [T, .leaf none]) x p at hp
    cases hp with
    | @branch _ c i _ q hc hq =>
      cases i with
      | zero =>
        simp at hc
        subst c
        exact Or.inl ⟨q, rfl, hq⟩
      | succ i =>
        cases i with
        | zero =>
          simp at hc
          subst c
          cases hq
          exact Or.inr ⟨rfl, rfl⟩
        | succ i => simp at hc
  · rintro (⟨q, rfl, hq⟩ | ⟨rfl, rfl⟩)
    · exact HasPath.branch (i := 0) rfl hq
    · exact HasPath.branch (i := 1) rfl (HasPath.terminal none)

@[simp] theorem leaves_single [Fintype X] (x : X) :
    leaves (.leaf x) = {x} := by
  classical
  ext y
  simp only [mem_leaves, Finset.mem_singleton]
  constructor
  · rintro ⟨p, hp⟩
    cases hp
    rfl
  · rintro rfl
    exact ⟨[], HasPath.terminal _⟩

@[simp] theorem leaves_graft [Fintype X] (T : RootedTree (Option X)) :
    leaves (graft T) = insert none (leaves T) := by
  classical
  ext x
  simp only [mem_leaves, Finset.mem_insert, path_graft]
  constructor
  · rintro ⟨p, (⟨q, _, hq⟩ | ⟨rfl, _⟩)⟩
    · exact Or.inr ⟨q, hq⟩
    · exact Or.inl rfl
  · rintro (rfl | ⟨q, hq⟩)
    · exact ⟨[1], Or.inr ⟨rfl, rfl⟩⟩
    · exact ⟨0 :: q, Or.inl ⟨q, rfl, hq⟩⟩

@[simp] theorem mem_oldTaxa [Fintype X] (x : Option X) : x ∈ oldTaxa ↔ x ≠ none := by
  classical
  cases x with
  | none => simp [oldTaxa]
  | some a =>
    rw [oldTaxa, Finset.mem_map]
    exact ⟨fun _ => Option.some_ne_none _, fun _ => ⟨a, Finset.mem_univ _, rfl⟩⟩

@[simp] theorem leaves_fullStar [Fintype X] :
    leaves (fullStar : RootedTree (Option X)) = oldTaxa := by
  classical
  ext x
  simp only [mem_leaves, mem_oldTaxa]
  constructor
  · rintro ⟨p, hp⟩
    unfold fullStar at hp
    cases hp with
    | @branch _ c i _ q hc hq =>
      rw [List.getElem?_map] at hc
      cases hi : (Finset.univ : Finset X).toList[i]? with
      | none => simp [hi] at hc
      | some a =>
        simp [hi] at hc
        subst c
        cases hq
        exact Option.some_ne_none a
  · intro hx
    obtain ⟨a, rfl⟩ := Option.ne_none_iff_exists'.mp hx
    have hm : a ∈ (Finset.univ : Finset X).toList := by simp
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hm
    refine ⟨[i], HasPath.branch (c := .leaf (some a)) ?_ (HasPath.terminal _)⟩
    simp [hi]

theorem contains_node {children : List (RootedTree X)} {u : RootedTree X} :
    Contains (.node children) u ↔
      u = .node children ∨ ∃ c ∈ children, Contains c u := by
  constructor
  · intro h
    cases h with
    | self => exact Or.inl rfl
    | branch hc ht => exact Or.inr ⟨_, hc, ht⟩
  · rintro (rfl | ⟨c, hc, ht⟩)
    · exact Contains.self _
    · exact Contains.branch hc ht

theorem contains_graft {T u : RootedTree (Option X)} :
    Contains (graft T) u ↔ u = graft T ∨ Contains T u ∨ u = .leaf none := by
  constructor
  · intro h
    change Contains (.node [T, .leaf none]) u at h
    rcases contains_node.mp h with h | ⟨c, hc, ht⟩
    · exact Or.inl h
    · simp at hc
      rcases hc with rfl | rfl
      · exact Or.inr (Or.inl ht)
      · cases ht
        exact Or.inr (Or.inr rfl)
  · rintro (rfl | h | rfl)
    · exact Contains.self _
    · exact Contains.branch (by simp) h
    · exact Contains.branch (by simp) (Contains.self _)

theorem fullStar_no_split [Fintype X] (hX : 3 ≤ Fintype.card X)
    (q : Split (Option X)) : ¬ Emits fullStar q := by
  rintro ⟨a, b, hc, _, _⟩
  unfold fullStar at hc
  rcases contains_node.mp hc with he | ⟨c, hm, ht⟩
  · have hc := RootedTree.node.inj he
    have hlen : ((Finset.univ : Finset X).toList.map fun x => RootedTree.leaf (some x)).length =
        [a, b].length := congrArg List.length hc.symm
    simp at hlen
    omega
  ·
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hm
    cases ht

theorem emits_graft [Fintype X] (T : RootedTree (Option X)) (q : Split (Option X)) :
    Emits (graft T) q ↔
      Emits T q ∨
      (q.parent = leaves (graft T) ∧
        ((q.left = leaves T ∧ q.right = {none}) ∨
          (q.left = {none} ∧ q.right = leaves T))) := by
  constructor
  · rintro ⟨a, b, hc, hp, hs⟩
    rcases contains_graft.mp hc with h | h | h
    · change RootedTree.node [a, b] = RootedTree.node [T, .leaf none] at h
      simp at h
      obtain ⟨rfl, rfl⟩ := h
      exact Or.inr ⟨hp, by simpa only [leaves_single] using hs⟩
    · exact Or.inl ⟨a, b, h, hp, hs⟩
    · cases h
  · rintro (⟨a, b, h, hp, hs⟩ | ⟨hp, hs⟩)
    · exact ⟨a, b, contains_graft.mpr (Or.inr (Or.inl h)), hp, hs⟩
    · exact ⟨T, .leaf none, Contains.self _, hp, by simpa only [leaves_single] using hs⟩

theorem old_local_transitions [Fintype X]
    (hX : 3 ≤ Fintype.card X) (G : List (RootedTree (Option X)))
    (q : Split (Option X)) (old : none ∉ q.parent) :
    Emitted (paddedGenes G) q ↔ Emitted G q := by
  classical
  have strip (T : RootedTree (Option X)) : Emits (graft T) q ↔ Emits T q := by
    rw [emits_graft]
    apply or_iff_left
    rintro ⟨hp, _⟩
    exact old (by simp [hp])
  simp only [Emitted, paddedGenes, List.mem_append, List.mem_map, List.mem_singleton]
  constructor
  · rintro ⟨t, (⟨g, hg, rfl⟩ | rfl), ht⟩
    · exact ⟨g, hg, (strip g).mp ht⟩
    · exact (fullStar_no_split hX q ((strip fullStar).mp ht)).elim
  · rintro ⟨t, ht, hq⟩
    exact ⟨graft t, Or.inl ⟨t, ht, rfl⟩, (strip t).mpr hq⟩

theorem none_not_in_emitted [Fintype X]
    {T : RootedTree (Option X)} {q : Split (Option X)}
    (h : none ∉ leaves T) (he : Emits T q) : none ∉ q.parent := by
  obtain ⟨a, b, hc, hp, _⟩ := he
  rw [hp]
  have lift {t u : RootedTree (Option X)} (hu : Contains t u) (x : Option X)
      (hx : x ∈ leaves u) : x ∈ leaves t := by
    induction hu with
    | self => exact hx
    | branch hm _ ih =>
      obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hm
      obtain ⟨p, hp⟩ := mem_leaves.mp (ih hx)
      exact mem_leaves.mpr ⟨i :: p, HasPath.branch hi hp⟩
  exact fun hn => h (lift hc none hn)

theorem full_root_transition [Fintype X]
    (_hX : 3 ≤ Fintype.card X) (G : List (RootedTree (Option X)))
    (oldGenes : ∀ g ∈ G, none ∉ leaves g)
    (q : Split (Option X)) (root : q.parent = Finset.univ) :
    Emitted (paddedGenes G) q ↔
      (q.left = {none} ∧ q.right = oldTaxa) ∨
      (q.right = {none} ∧ q.left = oldTaxa) := by
  classical
  have all : insert none (oldTaxa : Finset (Option X)) = Finset.univ := by
    ext x
    simp [em]
  have getOld (A : Finset (Option X)) (hn : none ∉ A)
      (h : insert none A = Finset.univ) : A = oldTaxa := by
    ext x
    have hx : x ∈ insert none A := by rw [h]; exact Finset.mem_univ _
    simp only [Finset.mem_insert] at hx
    simp only [mem_oldTaxa]
    exact ⟨fun hA he => hn (he ▸ hA), fun hne => hx.resolve_left hne⟩
  have convert {T : RootedTree (Option X)} (ht : none ∉ leaves T)
      (he : Emits (graft T) q) :
      (q.left = {none} ∧ q.right = oldTaxa) ∨
      (q.right = {none} ∧ q.left = oldTaxa) := by
    rcases (emits_graft T q).mp he with he | ⟨hp, hs⟩
    · exact (none_not_in_emitted ht he (by simp [root])).elim
    · rw [leaves_graft, root] at hp
      rw [getOld _ ht hp.symm] at hs
      tauto
  constructor
  · rintro ⟨t, ht, he⟩
    simp only [paddedGenes, List.mem_append, List.mem_map, List.mem_singleton] at ht
    rcases ht with ⟨g, hg, rfl⟩ | rfl
    · exact convert (oldGenes g hg) he
    · exact convert (by simp) he
  · intro h
    refine ⟨graft fullStar, by simp [paddedGenes], (emits_graft fullStar q).mpr ?_⟩
    right
    rw [leaves_fullStar (X := X), leaves_graft, leaves_fullStar (X := X), all]
    exact ⟨root, by tauto⟩

end RootPolytomy
