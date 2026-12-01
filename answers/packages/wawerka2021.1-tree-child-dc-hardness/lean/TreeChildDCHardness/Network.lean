import TreeChildDCHardness.Defs

namespace TreeChildDCHardness

variable {n L : ℕ}

attribute [-simp] Fin.val_eq_zero_iff

set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

/-! All graph assertions refer to the literal tagged-vertex graph in Defs. -/

theorem arc_parents (u v : Vertex n L) : Arc u v ↔ u ∈ parents v := by
  cases u <;> cases v <;> (try cases_type* Taxon) <;>
    simp_all [Arc, children, parents, chosenParent, stemStart, stemNext,
      abArm, Fin.ext_iff]
  all_goals repeat' first | split_ifs at * | fail_if_no_progress simp_all [Fin.ext_iff]
  all_goals first | omega | aesop
  all_goals exact Fin.elim0 a_1

theorem adjacency_nodup (v : Vertex n L) :
    (children v).Nodup ∧ (parents v).Nodup := by
  cases v <;> (try cases_type* Taxon) <;>
    simp [children, parents, chosenParent, stemStart, stemNext,
    Fin.ext_iff]
  all_goals repeat' first | split_ifs at * | fail_if_no_progress simp_all [Fin.ext_iff]
  all_goals first | omega | aesop

theorem vertex_degrees (v : Vertex n L) :
    if v = .root then (parents v).length = 0 ∧ (children v).length = 2
    else if isLeaf v then (parents v).length = 1 ∧ (children v).length = 0
    else if isRetic v then (parents v).length = 2 ∧ (children v).length = 1
    else (parents v).length = 1 ∧ (children v).length = 2 := by
  cases v <;> (try cases_type* Taxon) <;>
    simp [parents, children, chosenParent, isLeaf, isRetic, stemStart]
  all_goals repeat' first | split_ifs at * | fail_if_no_progress simp_all
  all_goals first | omega | aesop

theorem tree_child (v : Vertex n L) (hv : isLeaf v = false) :
    ∃ w ∈ children v, (parents w).length = 1 := by
  cases v <;> (try cases_type* Taxon) <;>
    simp_all [isLeaf, children, parents, chosenParent, stemStart]
  all_goals repeat' first | split_ifs at * | fail_if_no_progress simp_all
  all_goals first | omega | aesop

theorem network_binary_tree_child : BinaryTreeChild (n := n) (L := L) :=
  ⟨arc_parents, adjacency_nodup, vertex_degrees, tree_child⟩

theorem temporal_on_arc {u v : Vertex n L} (h : Arc u v) :
    if isRetic v then time u = time v else time u < time v := by
  cases u <;> cases v <;> (try cases_type* Taxon) <;>
    simp_all [Arc, children, stemStart, stemNext, time, isRetic]
  all_goals repeat' first | split_ifs at * | fail_if_no_progress simp_all [time, isRetic]
  all_goals try omega
  all_goals simp only [Fin.lt_def, Fin.val_mk]
  all_goals omega

theorem no_reticulation_stack {u v : Vertex n L} (h : Arc u v)
    (hu : isRetic u = true) : isRetic v = false := by
  cases u <;> simp_all [Arc, children, isRetic]

theorem rank_on_arc {u v : Vertex n L} (h : Arc u v) : rank u < rank v := by
  have ht := temporal_on_arc h
  have hs := no_reticulation_stack h
  unfold rank
  cases hu : isRetic u <;> cases hv : isRetic v <;> simp_all <;> omega

theorem all_leaves_contemporaneous (x : Taxon n L) :
    time (Vertex.leaf x) = L + n + 6 := rfl

theorem chosen_parent_exists (s : Switching n) (v : Vertex n L) (hv : v ≠ .root) :
    ∃ p, chosenParent s v = some p ∧ Arc p v := by
  cases v <;> (try cases_type* Taxon) <;>
    simp_all [chosenParent, Arc, children, stemStart, stemNext, abArm]
  all_goals repeat' first | split_ifs at * | fail_if_no_progress simp_all [Fin.ext_iff]
  all_goals first | omega | aesop

theorem root_reaches (s : Switching n) (v : Vertex n L) :
    Relation.ReflTransGen Arc Vertex.root v := by
  have aux : ∀ r, ∀ w : Vertex n L, rank w = r →
      Relation.ReflTransGen Arc Vertex.root w := by
    intro r
    induction r using Nat.strong_induction_on with
    | ind r ih =>
      intro w hw
      by_cases he : w = .root
      · subst w
        exact Relation.ReflTransGen.refl
      · obtain ⟨p, _, hp⟩ := chosen_parent_exists s w he
        have hr : rank p < r := hw ▸ rank_on_arc hp
        exact (ih (rank p) hr p rfl).tail hp
  exact aux (rank v) v rfl

theorem rank_on_path {u v : Vertex n L} (h : Relation.TransGen Arc u v) :
    rank u < rank v := by
  induction h with
  | single h => exact rank_on_arc h
  | tail _ h ih => exact lt_trans ih (rank_on_arc h)

theorem network_acyclic (v : Vertex n L) : ¬ Relation.TransGen Arc v v := by
  intro h
  exact Nat.lt_irrefl _ (rank_on_path h)

theorem time_nondecreasing_path {u v : Vertex n L}
    (h : Relation.ReflTransGen Arc u v) : time u ≤ time v := by
  induction h with
  | refl => exact le_rfl
  | @tail b c _ h ih =>
      have ht := temporal_on_arc h
      cases hv : isRetic c <;> simp_all <;> omega

/-- A path of two or more arcs strictly advances time. -/
theorem two_arc_time {u v w : Vertex n L} (h : Arc u v) (h' : Arc v w) :
    time u < time w := by
  have h₁ := temporal_on_arc h
  have h₂ := temporal_on_arc h'
  have hs := no_reticulation_stack h'
  cases hv : isRetic v <;> cases hw : isRetic w <;> simp_all <;> omega

theorem reticulation_parents_incomparable {r u v : Vertex n L}
    (hr : isRetic r = true) (hu : Arc u r) (hv : Arc v r) (hne : u ≠ v) :
    ¬ Relation.TransGen Arc u v := by
  intro h
  have tu := temporal_on_arc hu
  have tv := temporal_on_arc hv
  simp only [hr, Bool.true_eq, ↓reduceIte] at tu tv
  cases h with
  | single h =>
      have htime := two_arc_time h hv
      omega
  | tail hpath hlast =>
      have hmono := time_nondecreasing_path hpath.to_reflTransGen
      have hstrict := two_arc_time hlast hv
      omega

/-- Normality is witnessed by incomparable parents of each reticulation;
    no alternative path can shortcut an arc into a vertex of indegree one. -/
theorem normal_parent_condition {r : Vertex n L} (hr : isRetic r = true)
    {u v : Vertex n L} (hu : Arc u r) (hv : Arc v r) (hne : u ≠ v) :
    ¬ Relation.TransGen Arc u v ∧ ¬ Relation.TransGen Arc v u :=
  ⟨reticulation_parents_incomparable hr hu hv hne,
   reticulation_parents_incomparable hr hv hu (Ne.symm hne)⟩

theorem unique_nonreticulation_parent {v u w : Vertex n L}
    (hv : isRetic v = false) (hu : Arc u v) (hw : Arc w v) : u = w := by
  have hu' := (arc_parents u v).1 hu
  have hw' := (arc_parents w v).1 hw
  have hd := vertex_degrees v
  have hlen : (parents v).length ≤ 1 := by
    split_ifs at hd <;> simp_all
  cases he : parents v with
  | nil => simp [he] at hu'
  | cons a rest =>
      cases rest with
      | nil =>
          have hua : u = a := by simpa [he] using hu'
          have hwa : w = a := by simpa [he] using hw'
          exact hua.trans hwa.symm
      | cons b rest => simp [he] at hlen

/-- No arc has an alternative directed path containing two or more arcs. -/
theorem arc_not_shortcut {u v w : Vertex n L}
    (huv : Arc u v) (huw : Arc u w) (hwv : Relation.TransGen Arc w v) : False := by
  obtain ⟨p, hwp, hpv⟩ := Relation.TransGen.tail'_iff.mp hwv
  have hup : Relation.TransGen Arc u p := Relation.TransGen.head' huw hwp
  by_cases he : u = p
  · subst p
    exact network_acyclic u hup
  · cases hr : isRetic v with
    | false => exact he (unique_nonreticulation_parent hr huv hpv)
    | true => exact reticulation_parents_incomparable hr huv hpv he hup

theorem core_step (s : Switching n) (a : Fin 3) (j : Fin (n+1)) (h : j.val < n) :
    coreTree (L := L) s a j =
      .fork (portTree s a ⟨j.val,h⟩)
        (coreTree s a ⟨j.val+1,by omega⟩) := by
  unfold coreTree
  rw [List.drop_eq_getElem_cons (by simpa using h)]
  simp [BTree.spine]

theorem core_end (s : Switching n) (a : Fin 3) :
    coreTree (L := L) s a ⟨n,by omega⟩ =
      .fork (.leaf (.anchor a)) (.leaf (.tail a)) := by
  unfold coreTree
  rw [List.drop_of_length_le (by simp)]
  rfl

theorem stem_step (s : Switching n) (a : Fin 3) (i : Fin L) :
    expansion s (.stem a i) =
      .fork (.leaf (.stemLeaf a i)) (expansion s (stemNext a i)) := by
  change BTree.spine _ _ = _
  rw [List.drop_eq_getElem_cons (by simpa using i.isLt)]
  simp only [List.getElem_ofFn, BTree.spine]
  unfold stemNext
  split_ifs with h
  · rfl
  · have he : i.val+1 = L := by omega
    simp only [he, expansion]
    rw [List.drop_of_length_le (by simp)]
    rfl

theorem expansion_start (s : Switching n) (a : Fin 3) :
    expansion (L := L) s (stemStart a) = armTree s a := by
  unfold stemStart
  split_ifs with h
  · simp [expansion, armTree]
  · have hL : L = 0 := by omega
    subst L
    simp [expansion, armTree, BTree.spine]

theorem chosen_parent_start (s : Switching n) (a : Fin 3) :
    chosenParent s (stemStart (n := n) (L := L) a) =
      some (if a = 0 then .hub else .splitHub) := by
  by_cases h : 0 < L <;> simp [stemStart, chosenParent, h]

theorem chosen_parent_next (s : Switching n) (a : Fin 3) (i : Fin L) :
    chosenParent s (stemNext (n := n) a i) = some (.stem a i) := by
  have hL : 0 < L := by have := i.isLt; omega
  by_cases h : i.val + 1 < L
  · simp [stemNext, chosenParent, h, Fin.ext_iff]
  · have he : i.val + 1 = L := by have := i.isLt; omega
    simp [stemNext, chosenParent, h, hL, Fin.ext_iff, he] <;> omega

theorem local_display (s : Switching n) : LocalDisplay (L := L) s (expansion s) := by
  intro v
  cases v with
  | root => simp [LocalDisplay, InternalDisplay, keptChildren, children, chosenParent,
      expansion, displayedTree]
  | hub =>
      simp only [InternalDisplay, keptChildren, children, List.filter_cons, List.filter_nil]
      simp only [chosen_parent_start, expansion_start]
      simpa [chosenParent, expansion] using (expansion_start (L := L) s 0).symm
  | splitHub =>
      simp only [InternalDisplay, keptChildren, children, List.filter_cons, List.filter_nil]
      simp only [chosen_parent_start, expansion_start]
      simpa [chosenParent, expansion] using And.intro (expansion_start (L := L) s 1).symm (expansion_start (L := L) s 2).symm
  | stem a i =>
      simp only [InternalDisplay, keptChildren, children, List.filter_cons, List.filter_nil]
      simp only [chosen_parent_next]
      simpa [chosenParent, expansion] using stem_step s a i
  | core a j =>
      by_cases h : j.val < n
      · simp only [InternalDisplay, keptChildren, children, h, ↓reduceDIte, List.filter_cons, List.filter_nil]
        simpa [chosenParent, h,
          Fin.ext_iff, expansion] using core_step s a j h
      · have hj : j = ⟨n,by omega⟩ := Fin.ext (by have := j.isLt; dsimp at *; omega)
        rw [hj]
        simp [InternalDisplay, keptChildren, children, chosenParent, expansion, core_end]
  | port a j =>
      fin_cases a <;> cases h₁ : (s j).1 <;> cases h₂ : (s j).2 <;>
        simp [InternalDisplay, keptChildren, children, chosenParent, abArm, h₁, h₂,
          expansion, portTree]
  | firstRetic j => simp [InternalDisplay, keptChildren, children, chosenParent, expansion]
  | split j =>
      cases h : (s j).2 <;>
        simp [InternalDisplay, keptChildren, children, chosenParent, expansion, h]
  | secondRetic j => simp [InternalDisplay, keptChildren, children, chosenParent, expansion]
  | leaf x => rfl

/-- The finite unrolling has at most one value at every vertex. This proves
    that the local certificate is the actual recursively suppressed switching,
    rather than a separately supplied tree with an assumed objective. -/
theorem local_display_internal (s : Switching n)
    (F : Vertex n L → BTree (Taxon n L)) (hF : LocalDisplay s F)
    (v : Vertex n L) (hv : isLeaf v = false) : InternalDisplay s F v := by
  have h := hF v
  cases v <;> simp_all [isLeaf, LocalDisplay]

theorem local_display_unique (s : Switching n)
    (F G : Vertex n L → BTree (Taxon n L))
    (hF : LocalDisplay s F) (hG : LocalDisplay s G) : F = G := by
  funext v
  have bound : ∀ w : Vertex n L, rank w ≤ 2*(L+n+6)+1 := by
    intro w
    cases w <;> simp [rank, time, isRetic]
    all_goals (try split_ifs) <;> (try dsimp at *) <;> omega
  have go : ∀ d, ∀ w : Vertex n L,
      2*(L+n+6)+1 - rank w = d → F w = G w := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro w hw
      by_cases hl : ∃ x, w = Vertex.leaf x
      · obtain ⟨x,rfl⟩ := hl
        exact (hF (.leaf x)).trans (hG (.leaf x)).symm
      · have hnl : isLeaf w = false := by cases w <;> simp_all [isLeaf]
        have hf := local_display_internal s F hF w hnl
        have hg := local_display_internal s G hG w hnl
        unfold InternalDisplay at hf hg
        generalize he : keptChildren s w = cs at hf hg
        cases cs with
        | nil => contradiction
        | cons a rest =>
            have ha : Arc w a := by
              have hm : a ∈ keptChildren s w := by rw [he]; simp
              exact (List.mem_filter.mp hm).1
            have ea := ih (2*(L+n+6)+1-rank a)
              (by have := rank_on_arc ha; have := bound a; omega) a rfl
            cases rest with
            | nil =>
                change F w = F a at hf
                change G w = G a at hg
                rw [ea] at hf
                exact hf.trans hg.symm
            | cons b rest =>
                cases rest with
                | cons c cs => contradiction
                | nil =>
                    have hb : Arc w b := by
                      have hm : b ∈ keptChildren s w := by rw [he]; simp
                      exact (List.mem_filter.mp hm).1
                    have eb := ih (2*(L+n+6)+1-rank b)
                      (by have := rank_on_arc hb; have := bound b; omega) b rfl
                    change F w = BTree.fork (F a) (F b) at hf
                    change G w = BTree.fork (G a) (G b) at hg
                    rw [ea,eb] at hf
                    exact hf.trans hg.symm
  exact go _ v rfl

end TreeChildDCHardness
