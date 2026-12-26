import AllRoot.Defs

namespace AllRoot

@[simp] theorem annotate_value {L R : Type*} (A : Algebra L R) (t : Tree L) :
    (annotate A t).value = evaluate A t := by
  induction t with
  | leaf x => rfl
  | fork a b ia ib =>
      change A.join (annotate A a).value (annotate A b).value =
        A.join (evaluate A a) (evaluate A b)
      rw [ia, ib]

@[simp] theorem annotate_erase {L R : Type*} (A : Algebra L R) (t : Tree L) :
    (annotate A t).erase = t := by
  induction t with
  | leaf x => rfl
  | fork a b ia ib => simp [annotate, Ann.erase, ia, ib]

theorem fastBelow_eq {L R C : Type*} (A : Algebra L R) (score : R → R → C)
    (t outside : Tree L) :
    fastBelow A score (annotate A t) (evaluate A outside) =
      (rootingsBelow t outside).map (fun p => score (evaluate A p.1) (evaluate A p.2)) := by
  induction t generalizing outside with
  | leaf x => rfl
  | fork a b ia ib =>
      simp only [annotate, fastBelow, rootingsBelow, List.map_cons, List.map_append,
        annotate_value, evaluate]
      rw [show fastBelow A score (annotate A a)
            (A.join (evaluate A b) (evaluate A outside)) =
          (rootingsBelow a (.fork b outside)).map
            (fun p => score (evaluate A p.1) (evaluate A p.2)) from ia (.fork b outside)]
      rw [show fastBelow A score (annotate A b)
            (A.join (evaluate A a) (evaluate A outside)) =
          (rootingsBelow b (.fork a outside)).map
            (fun p => score (evaluate A p.1) (evaluate A p.2)) from ib (.fork a outside)]

theorem all_root_profile {L R C : Type*} (A : Algebra L R) (score : R → R → C)
    (a b : Tree L) : fastProfile A score a b = slowProfile A score a b := by
  simp only [fastProfile, slowProfile, rootings, List.map_cons, List.map_append,
    annotate_value]
  rw [fastBelow_eq, fastBelow_eq]

theorem allowed_root_profile {L R C : Type*} (A : Algebra L R) (score : R → R → C)
    (a b : Tree L) (allowed : Finset ℕ) :
    (fastProfile A score a b).zipIdx.filter (fun z => decide (z.2 ∈ allowed)) =
    (slowProfile A score a b).zipIdx.filter (fun z => decide (z.2 ∈ allowed)) := by
  rw [all_root_profile]

theorem literal_network_profile {L : Type*} [DecidableEq L] {n : ℕ}
    (H : Host L n) (a b : Tree L) :
    fastProfile (hostAlgebra H) (rootVisits H) a b =
      (rootings a b).map (fun p => rootVisits H
        (evaluate (hostAlgebra H) p.1) (evaluate (hostAlgebra H) p.2)) :=
  all_root_profile (hostAlgebra H) (rootVisits H) a b

theorem forkBase_comm {L : Type*} {n : ℕ} (H : Host L n) (a b : Row n) :
    forkBase H a b = forkBase H b a := by
  funext s
  cases hs : H.kind s <;> simp [forkBase, hs, add_comm]

theorem host_join_comm {L : Type*} [DecidableEq L] {n : ℕ}
    (H : Host L n) (a b : Row n) :
    (hostAlgebra H).join a b = (hostAlgebra H).join b a := by
  simp only [hostAlgebra]
  rw [forkBase_comm]

theorem rootVisits_comm {L : Type*} {n : ℕ} (H : Host L n) (a b : Row n) :
    rootVisits H a b = rootVisits H b a := by
  simp only [rootVisits]
  rw [forkBase_comm]

theorem tree_nodes_positive {L : Type*} (t : Tree L) : 0 < t.nodes := by
  cases t <;> simp [Tree.nodes] <;> omega

theorem tree_nodes_leaves {L : Type*} (t : Tree L) : t.nodes + 1 = 2*t.leaves := by
  induction t with
  | leaf _ => simp [Tree.nodes, Tree.leaves]
  | fork a b ia ib => simp only [Tree.nodes, Tree.leaves]; omega

theorem below_length {L : Type*} (t outside : Tree L) :
    (rootingsBelow t outside).length + 1 = t.nodes := by
  induction t generalizing outside with
  | leaf _ => rfl
  | fork a b ia ib =>
      simp only [rootingsBelow, List.length_cons, List.length_append, Tree.nodes]
      have ha := ia (.fork b outside)
      have hb := ib (.fork a outside)
      omega

theorem roots_length {L : Type*} (a b : Tree L) :
    (rootings a b).length = rootEdgeCount a b := by
  have ha := below_length a b
  have hb := below_length b a
  simp only [rootings, List.length_cons, List.length_append, rootEdgeCount]
  omega

theorem outside_rows {L : Type*} (t : Tree L) : outwardRows t + 1 = t.nodes := by
  induction t with
  | leaf _ => rfl
  | fork a b ia ib => simp only [outwardRows, Tree.nodes]; omega

theorem two_rows_per_edge {L : Type*} (a b : Tree L) :
    messageRows a b = 2 * rootEdgeCount a b := by
  have ha := outside_rows a
  have hb := outside_rows b
  simp only [messageRows, rootEdgeCount]
  omega

theorem exact_row_cell_count {L : Type*} (a b : Tree L) (n : ℕ) :
    messageRows a b * n = 2 * rootEdgeCount a b * n := by
  rw [two_rows_per_edge]

theorem below_preserves_size {L : Type*} (t outside : Tree L) (p : Tree L × Tree L)
    (hp : p ∈ rootingsBelow t outside) :
    p.1.nodes + p.2.nodes = t.nodes + outside.nodes := by
  induction t generalizing outside with
  | leaf _ => simp [rootingsBelow] at hp
  | fork a b ia ib =>
      simp only [rootingsBelow, List.mem_cons, List.mem_append] at hp
      rcases hp with h | h | h | h
      · subst p; simp only [Tree.nodes]; omega
      · have hx := ia (.fork b outside) h
        simp only [Tree.nodes] at hx ⊢; omega
      · subst p; simp only [Tree.nodes]; omega
      · have hx := ib (.fork a outside) h
        simp only [Tree.nodes] at hx ⊢; omega

theorem constant_rooted_edge_count {L : Type*} (a b : Tree L) (p : Tree L × Tree L)
    (hp : p ∈ rootings a b) :
    p.1.nodes + p.2.nodes = rootEdgeCount a b + 1 := by
  have ha := tree_nodes_positive a
  have hb := tree_nodes_positive b
  simp only [rootings, List.mem_cons, List.mem_append] at hp
  rcases hp with h | h | h
  · subst p; simp only [rootEdgeCount]; omega
  · have hx := below_preserves_size a b p h
    simp only [rootEdgeCount]; omega
  · have hx := below_preserves_size b a p h
    simp only [rootEdgeCount]; omega

end AllRoot
