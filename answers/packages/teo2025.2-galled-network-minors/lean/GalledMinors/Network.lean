module

public import GalledMinors.Local

@[expose] public section
namespace GalledMinors

open Vertex

variable {n : ℕ}

theorem nonroot_parent (hn : 0 < n) (v : Vertex n) (hv : v ≠ root n hn) :
    ∃ u, Arc u v := by
  cases v with
  | spine k =>
    have hk : k.val ≠ 0 := by
      intro he; apply hv; simp [root, Fin.ext_iff, he]
    obtain ⟨u, hu⟩ := one_parent_spine k hk
    exact ⟨u, (hu u).mpr rfl⟩
  | port p => exact ⟨.spine (serial n p), by simp⟩
  | bud p => exact ⟨.port p, by simp⟩
  | hybrid h => exact ⟨.port (leftPort h), by simp⟩
  | tip h => exact ⟨.hybrid h, by simp⟩
  | tail =>
    obtain ⟨u, hu⟩ := one_parent_tail hn
    exact ⟨u, (hu u).mpr rfl⟩

theorem all_reachable (hn : 0 < n) (v : Vertex n) :
    Relation.ReflTransGen Arc (root n hn) v := by
  have aux : ∀ k, ∀ w : Vertex n, rank w = k →
      Relation.ReflTransGen Arc (root n hn) w := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro w hw
      by_cases hr : w = root n hn
      · subst w; exact .refl
      · obtain ⟨u, hu⟩ := nonroot_parent hn w hr
        exact (ih (rank u) (hw ▸ rank_increases hu) u rfl).tail hu
  exact aux (rank v) v rfl

/-- The construction satisfies the rooted binary network conditions. -/
theorem binary_network (hn : 0 < n) : BinaryNetwork (@Arc n) (root n hn) := by
  refine ⟨acyclic, all_reachable hn, root_no_parent hn, spine_two_children _, ?_⟩
  intro v hv
  cases v with
  | spine k =>
    have hk : k.val ≠ 0 := by
      intro he; apply hv; simp [root, Fin.ext_iff, he]
    exact Or.inl ⟨one_parent_spine k hk, Or.inr (spine_two_children k)⟩
  | port p => exact Or.inl ⟨one_parent_port p, Or.inr (port_two_children p)⟩
  | bud p => exact Or.inl ⟨one_parent_bud p, Or.inl (bud_leaf p)⟩
  | hybrid h => exact Or.inr ⟨is_hybrid h, hybrid_one_child h⟩
  | tip h => exact Or.inl ⟨one_parent_tip h, Or.inl (tip_leaf h)⟩
  | tail => exact Or.inl ⟨one_parent_tail hn, Or.inl tail_leaf⟩

theorem tree_child : TreeChild (@Arc n) := by
  intro v hv
  cases v with
  | spine k =>
    by_cases h : k.val + 1 < slots n
    · exact ⟨.spine ⟨k.val + 1, h⟩, rfl, not_hybrid_spine _⟩
    · exact ⟨.tail, by dsimp [Arc]; omega, not_hybrid_tail⟩
  | port p => exact ⟨.bud p, by simp, not_hybrid_bud p⟩
  | bud p => exact False.elim (hv (bud_leaf p))
  | hybrid h => exact ⟨.tip h, by simp, not_hybrid_tip h⟩
  | tip h => exact False.elim (hv (tip_leaf h))
  | tail => exact False.elim (hv tail_leaf)

theorem time_respects_arcs (u v : Vertex n) (ha : Arc u v) :
    (Hybrid Arc v → time u = time v) ∧ (¬ Hybrid Arc v → time u < time v) := by
  cases u <;> cases v <;> simp_all [Arc, time, hybrid_iff, -serial_val]
  all_goals omega

theorem temporal : Temporal (@Arc n) := ⟨time, time_respects_arcs⟩

theorem common_leaf_time (v : Vertex n) (hv : Leaf Arc v) : time v = slots n + 1 := by
  cases v with
  | spine k => exact False.elim (hv (.port ((serial n).symm k)) (by simp))
  | port p => exact False.elim (hv (.bud p) (by simp))
  | hybrid h => exact False.elim (hv (.tip h) (by simp))
  | bud p => rfl
  | tip p => rfl
  | tail => rfl

theorem contemporaneous_temporal : ContemporaneousTemporal (@Arc n) :=
  ⟨time, slots n + 1, time_respects_arcs, common_leaf_time⟩

theorem hybrid_children_are_leaves (r : Vertex n) (hr : Hybrid Arc r)
    (v : Vertex n) (hv : Arc r v) : Leaf Arc v := by
  obtain ⟨h, rfl⟩ := (hybrid_iff r).mp hr
  obtain rfl := (arc_from_hybrid h v).mp hv
  exact tip_leaf h

theorem no_hybrid_ancestor (r s : Vertex n) (hr : Hybrid Arc r) (hs : Hybrid Arc s) :
    ¬ Relation.TransGen Arc r s := by
  intro hpath
  obtain ⟨v, hv, hvs⟩ := Relation.TransGen.head'_iff.mp hpath
  have hl := hybrid_children_are_leaves r hr v hv
  have he : s = v := (Relation.reflTransGen_iff_eq hl).mp hvs
  subst s
  obtain ⟨pair, rfl⟩ := (hybrid_iff r).mp hr
  obtain rfl := (arc_from_hybrid pair v).mp hv
  exact not_hybrid_tip pair hs

/-- A chain of consecutive backbone indices, with arbitrary edge constraints. -/
theorem spine_chain (R : Vertex n → Vertex n → Prop)
    (a b : Fin (slots n)) (hab : a.val ≤ b.val)
    (step : ∀ u v : Fin (slots n), a.val ≤ u.val → v.val ≤ b.val →
      u.val + 1 = v.val → R (.spine u) (.spine v)) :
    Relation.ReflTransGen R (.spine a) (.spine b) := by
  have go : ∀ d, ∀ c : Fin (slots n), c.val = a.val + d → c.val ≤ b.val →
      Relation.ReflTransGen R (.spine a) (.spine c) := by
    intro d
    induction d with
    | zero =>
      intro c hc _
      have he : c = a := by apply Fin.ext; omega
      subst c
      exact .refl
    | succ d ih =>
      intro c hc hcb
      let p : Fin (slots n) := ⟨a.val + d, by omega⟩
      exact (ih p rfl (by dsimp [p]; omega)).tail
        (step p c (by dsimp [p]; omega) hcb (by dsimp [p]; omega))
  exact go (b.val - a.val) b (by omega) le_rfl

theorem reverse_reach {V : Type*} {R : V → V → Prop}
    (hs : ∀ a b, R a b → R b a) {u v : V} (h : Relation.ReflTransGen R u v) :
    Relation.ReflTransGen R v u := by
  induction h with
  | refl => exact .refl
  | tail hab hbc ih => exact ih.head (hs _ _ hbc)

theorem treeEdgeAvoid_symm (r u v : Vertex n) (h : TreeEdgeAvoid Arc r u v) :
    TreeEdgeAvoid Arc r v u := by
  exact ⟨h.2.1, h.1, h.2.2.symm⟩

theorem root_to_port_tree_edges (hn : 0 < n) (h : Pair n) (p : Incidence n) :
    Relation.ReflTransGen (TreeEdgeAvoid Arc (.hybrid h)) (root n hn) (.port p) := by
  have path : Relation.ReflTransGen (TreeEdgeAvoid Arc (.hybrid h))
      (root n hn) (.spine (serial n p)) := by
    apply spine_chain _ _ _ (Nat.zero_le _)
    intro u v _ _ huv
    exact ⟨by simp, by simp, Or.inl ⟨huv, not_hybrid_spine v⟩⟩
  exact path.tail ⟨by simp, by simp, Or.inl ⟨by simp, not_hybrid_port p⟩⟩

theorem galled (hn : 0 < n) : Galled (@Arc n) := by
  intro r hr p q hp hq _
  obtain ⟨h, rfl⟩ := (hybrid_iff r).mp hr
  have to_parent (u : Vertex n) (hu : Arc u (.hybrid h)) :
      Relation.ReflTransGen (TreeEdgeAvoid Arc (.hybrid h)) (root n hn) u := by
    rcases (arc_to_hybrid u h).mp hu with he | he
    · subst u; exact root_to_port_tree_edges hn h _
    · subst u; exact root_to_port_tree_edges hn h _
  exact (reverse_reach (treeEdgeAvoid_symm _) (to_parent p hp)).trans (to_parent q hq)

end GalledMinors
