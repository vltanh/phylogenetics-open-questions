import TreeChildDCHardness.Network

namespace TreeChildDCHardness

variable {n L : ℕ}

attribute [-simp] List.replicate_append_replicate

set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

@[simp] theorem commonPrefix_nil_left (p : List Bool) : commonPrefix [] p = [] := by
  cases p <;> rfl

@[simp] theorem commonPrefix_nil_right (p : List Bool) : commonPrefix p [] = [] := by
  cases p <;> rfl

theorem commonPrefix_append (p q r : List Bool) :
    commonPrefix (p ++ q) (p ++ r) = p ++ commonPrefix q r := by
  induction p with
  | nil => rfl
  | cons a p ih => simp [commonPrefix, ih]

theorem commonPrefix_length_le (p q : List Bool) :
    (commonPrefix p q).length ≤ p.length ∧
    (commonPrefix p q).length ≤ q.length := by
  induction p generalizing q with
  | nil => simp
  | cons a p ih =>
      cases q with
      | nil => simp
      | cons b q =>
          by_cases h : a = b
          · simpa [commonPrefix,h] using ih q
          · simp [commonPrefix,h]

theorem commonPrefix_prefix (p q r : List Bool) :
    p.length ≤ (commonPrefix (p ++ q) (p ++ r)).length := by
  rw [commonPrefix_append, List.length_append]
  omega

theorem armWord_length (a : Fin 3) : (armWord a).length = armBase a := by
  fin_cases a <;> rfl

theorem armWord_length_bounds (a : Fin 3) :
    2 ≤ (armWord a).length ∧ (armWord a).length ≤ 3 := by
  fin_cases a <;> decide

theorem distinct_arm_prefix (a b : Fin 3) (h : a ≠ b) (p q : List Bool) :
    (commonPrefix (armWord a ++ p) (armWord b ++ q)).length ≤ 2 := by
  fin_cases a <;> fin_cases b <;> simp_all [armWord, commonPrefix]

namespace BTree

theorem spine_end_at (ts : List (BTree α)) (z : BTree α)
    {p : List Bool} {a : α} (h : At z p a) :
    At (spine ts z) (List.replicate ts.length true ++ p) a := by
  induction ts with
  | nil => simpa [spine] using h
  | cons t ts ih =>
      simpa [spine, List.replicate_succ] using At.right ih

theorem spine_index_at (ts : List (BTree α)) (z : BTree α)
    (i : ℕ) (hi : i < ts.length) {p : List Bool} {a : α}
    (h : At ts[i] p a) :
    At (spine ts z) (List.replicate i true ++ false :: p) a := by
  induction ts generalizing i with
  | nil => simp at hi
  | cons t ts ih =>
      cases i with
      | zero => simpa [spine] using At.left h
      | succ i =>
          have hi' : i < ts.length := by simpa using hi
          have hp : At ts[i] p a := by simpa using h
          simpa [spine, List.replicate_succ] using At.right (ih i hi' hp)

theorem at_mem_leaves {t : BTree α} {p : List Bool} {a : α} (h : At t p a) :
    a ∈ leaves t := by
  induction h <;> simp_all [leaves]

theorem leaves_spine (ts : List (BTree α)) (z : BTree α) :
    leaves (spine ts z) = (ts.map leaves).flatten ++ leaves z := by
  induction ts with
  | nil => simp [spine]
  | cons t ts ih => simp [spine, leaves, ih, List.append_assoc]

theorem edges_eq (t : BTree α) : edges t = 2 * (leaves t).length - 2 := by
  induction t with
  | leaf a => simp [edges, leaves]
  | fork t u ih₁ ih₂ =>
      have hp : ∀ z : BTree α, 0 < (leaves z).length := by
        intro z
        induction z with
        | leaf a => simp [leaves]
        | fork z w hz hw => simp [leaves]; omega
      have ht := hp t
      have hu := hp u
      simp only [edges, leaves, List.length_append, ih₁, ih₂]
      omega

end BTree

theorem arm_lift (s : Switching n) (a : Fin 3) {p : List Bool} {x : Taxon n L}
    (h : BTree.At (armTree s a) p x) :
    BTree.At (displayedTree s) (armWord a ++ p) x := by
  fin_cases a
  · exact BTree.At.right (BTree.At.left h)
  · exact BTree.At.right (BTree.At.right (BTree.At.left h))
  · exact BTree.At.right (BTree.At.right (BTree.At.right h))

theorem port_lift (s : Switching n) (a : Fin 3) (j : Fin n)
    {p : List Bool} {x : Taxon n L} (h : BTree.At (portTree s a j) p x) :
    BTree.At (displayedTree s)
      (armWord a ++ List.replicate (L+j.val) true ++ false :: p) x := by
  have hc : BTree.At (coreTree s a 0)
      (List.replicate j.val true ++ false :: p) x := by
    simpa [coreTree] using
      BTree.spine_index_at (List.ofFn (fun k : Fin n => portTree (L := L) s a k))
        (.fork (.leaf (.anchor a)) (.leaf (.tail a))) j.val
        (by simpa using j.isLt) (by simpa using h)
  have ha := BTree.spine_end_at
    (List.ofFn (fun i : Fin L => BTree.leaf (Taxon.stemLeaf a i)))
    (coreTree s a 0) hc
  have hr := arm_lift s a (by simpa [armTree] using ha)
  simpa [List.replicate_add, List.append_assoc] using hr

theorem end_lift (s : Switching n) (a : Fin 3) {p : List Bool} {x : Taxon n L}
    (h : BTree.At (.fork (.leaf (.anchor a)) (.leaf (.tail a))) p x) :
    BTree.At (displayedTree s)
      (armWord a ++ List.replicate (L+n) true ++ p) x := by
  have hc := BTree.spine_end_at
    (List.ofFn (fun j : Fin n => portTree (L := L) s a j))
    (.fork (.leaf (.anchor a)) (.leaf (.tail a))) h
  have ha := BTree.spine_end_at
    (List.ofFn (fun i : Fin L => BTree.leaf (Taxon.stemLeaf a i)))
    (coreTree s a 0) (by simpa [coreTree] using hc)
  have hr := arm_lift s a (by simpa [armTree] using ha)
  simpa [List.replicate_add, List.append_assoc] using hr

theorem leafPath_realized (s : Switching n) (x : Taxon n L) :
    BTree.At (displayedTree s) (leafPath (L := L) s x) x := by
  cases x with
  | outgroup => exact BTree.At.left (.leaf _)
  | anchor a => exact end_lift s a (BTree.At.left (.leaf _))
  | tail a => exact end_lift s a (BTree.At.right (.leaf _))
  | stemLeaf a i =>
      have hp : BTree.At (armTree s a) (List.replicate i.val true ++ [false]) (.stemLeaf a i) := by
        simpa [armTree] using
          BTree.spine_index_at
            (List.ofFn (fun j : Fin L => BTree.leaf (Taxon.stemLeaf a j)))
            (coreTree s a 0) i.val (by simpa using i.isLt) (by simp; exact .leaf _)
      simpa [leafPath, List.append_assoc] using arm_lift s a hp
  | portLeaf a j =>
      have hp : BTree.At (portTree (L := L) s a j)
          (if portSelected s a j then [false] else []) (.portLeaf a j) := by
        fin_cases a <;> cases h₁ : (s j).1 <;> cases h₂ : (s j).2 <;>
          simp [portTree, portSelected, abArm, h₁, h₂] <;>
          first | exact .leaf _ | exact .left (.leaf _)
      cases h : portSelected s a j <;>
        simpa [leafPath, h] using port_lift s a j hp
  | side j =>
      have hp : BTree.At (portTree (L := L) s (abArm s j) j)
          (if (s j).2 then [true] else [true,false]) (.side j) := by
        cases h₁ : (s j).1 <;> cases h₂ : (s j).2 <;>
          simp [portTree, abArm, h₁, h₂] <;>
          first | exact .right (.leaf _) | exact .right (.left (.leaf _))
      cases h : (s j).2 <;>
        simpa [leafPath, h] using port_lift s (abArm s j) j hp
  | «variable» j =>
      cases h₂ : (s j).2
      · have hp : BTree.At (portTree (L := L) s (abArm s j) j)
            [true,true] (.variable j) := by
          cases h₁ : (s j).1 <;> simp [portTree, abArm, h₁, h₂] <;>
            exact .right (.right (.leaf _))
        simpa [leafPath, h₂] using port_lift s (abArm s j) j hp
      · have hp : BTree.At (portTree (L := L) s 2 j) [true] (.variable j) := by
          simp [portTree, h₂]
          exact .right (.leaf _)
        simpa [leafPath, h₂] using port_lift s 2 j hp

theorem all_taxa_displayed (s : Switching n) (x : Taxon n L) :
    x ∈ (displayedTree s).leaves := BTree.at_mem_leaves (leafPath_realized s x)

theorem leaf_depth_identity (s : Switching n) (x : Taxon n L) :
    (leafPath (L := L) s x).length = baseDepth x + extraDepth (L := L) s x := by
  cases x with
  | outgroup => rfl
  | anchor a => simp [leafPath, baseDepth, extraDepth, armWord_length]; omega
  | tail a => simp [leafPath, baseDepth, extraDepth, armWord_length]; omega
  | stemLeaf a i => simp [leafPath, baseDepth, extraDepth, armWord_length]; omega
  | portLeaf a j =>
      cases h : portSelected s a j <;>
        simp [leafPath, baseDepth, extraDepth, h, armWord_length] <;> omega
  | side j =>
      cases h₁ : (s j).1 <;> cases h₂ : (s j).2 <;>
        simp [leafPath, baseDepth, extraDepth, abArm, armWord, h₁, h₂] <;> omega
  | «variable» j =>
      cases h₁ : (s j).1 <;> cases h₂ : (s j).2 <;>
        simp [leafPath, baseDepth, extraDepth, abArm, armWord, h₁, h₂] <;> omega

theorem variable_extra_le_one (s : Switching n) (v : Label n) :
    extraDepth (L := L) s (taxonOf (L := L) v) ≤ 1 := by
  cases v with
  | inl j =>
      simp only [taxonOf, extraDepth]
      split_ifs <;> omega
  | inr a => simp [taxonOf, extraDepth]

theorem label_depth_bound (s : Switching n) (v : Label n) :
    (leafPath (L := L) s (taxonOf v)).length ≤ L + (n+6) := by
  rw [leaf_depth_identity]
  have he := variable_extra_le_one (L := L) s v
  cases v with
  | inl j => simp [taxonOf, baseDepth] at *; omega
  | inr a => fin_cases a <;> simp [taxonOf, baseDepth, extraDepth, armBase] <;> omega

theorem label_arm_prefix (s : Switching n) (v : Label n) :
    ∃ p, leafPath (L := L) s (taxonOf v) =
      armWord (color s v) ++ List.replicate L true ++ p := by
  cases v with
  | inl j =>
      cases h₁ : (s j).1 <;> cases h₂ : (s j).2 <;>
        simp [taxonOf, leafPath, color, variableArm, abArm, h₁, h₂,
          List.replicate_add, List.append_assoc]
  | inr a =>
      simp [taxonOf, leafPath, color, List.replicate_add, List.append_assoc]

theorem same_arm_lca (s : Switching n) (u v : Label n)
    (h : color s u = color s v) :
    L ≤ lcaDepth (L := L) s u v ∧ lcaDepth (L := L) s u v ≤ L+(n+6) := by
  obtain ⟨p,hp⟩ := label_arm_prefix (L := L) s u
  obtain ⟨q,hq⟩ := label_arm_prefix (L := L) s v
  have hlo := commonPrefix_prefix (armWord (color s u) ++ List.replicate L true) p q
  have hhi := (commonPrefix_length_le
    (leafPath (L := L) s (taxonOf u)) (leafPath (L := L) s (taxonOf v))).1
  have hb := label_depth_bound (L := L) s u
  simp only [lcaDepth]
  constructor
  · rw [hp, hq, ← h]
    simpa [List.append_assoc] using
      le_trans (by simp only [List.length_append, List.length_replicate]; omega :
        L ≤ (armWord (color s u) ++ List.replicate L true).length) hlo
  · exact le_trans hhi hb

theorem different_arm_lca (s : Switching n) (u v : Label n)
    (h : color s u ≠ color s v) : lcaDepth (L := L) s u v ≤ 2 := by
  obtain ⟨p,hp⟩ := label_arm_prefix (L := L) s u
  obtain ⟨q,hq⟩ := label_arm_prefix (L := L) s v
  simpa [lcaDepth, hp, hq, List.append_assoc] using
    distinct_arm_prefix (color s u) (color s v) h
      (List.replicate L true ++ p) (List.replicate L true ++ q)

theorem nonoutgroup_right_path (s : Switching n) (x : Taxon n L)
    (hx : x ≠ .outgroup) : ∃ p, leafPath (L := L) s x = true :: p := by
  cases x <;> simp_all [leafPath, armWord, abArm]
  all_goals split_ifs <;> simp_all

theorem graph_label_right_path (s : Switching n) (v : Label n) :
    ∃ p, leafPath (L := L) s (taxonOf v) = true :: p := by
  apply nonoutgroup_right_path
  cases v <;> simp [taxonOf]

end TreeChildDCHardness
