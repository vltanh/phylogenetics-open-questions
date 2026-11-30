import FoldingGap.Witness
namespace FoldingGap

namespace FVertex

lemma site_distinct {k : ℕ} (s : Species k) : site false s ≠ site true s := by
  cases s with
  | inl s => fin_cases s <;> simp [site]
  | inr j => simp [site]


end FVertex

theorem folded_adjacency (k : ℕ) (u v : FVertex k) :
    Arc (folded k) u v ↔ u ∈ FVertex.parents v := by
  cases u <;> cases v <;> cases_type* Bool Sum <;>
    simp only [Arc,folded,FVertex.children,FVertex.parents,FVertex.site,FVertex.next,
      List.mem_cons,List.mem_singleton,List.not_mem_nil] <;>
    try { split_ifs } <;> simp_all [aTaxon,bTaxon,cTaxon,Fin.ext_iff] <;> omega

theorem folded_increases (k : ℕ) (u v : FVertex k)
    (h : Arc (folded k) u v) : FVertex.rank u < FVertex.rank v := by
  cases u <;> cases_type* Bool <;>
    simp only [Arc,folded,FVertex.children,Bool.false_eq_true,if_false,if_true,
      List.mem_cons,List.mem_singleton,List.not_mem_nil] at h
  all_goals try { rcases h with rfl | rfl }
  all_goals try { subst v }
  all_goals simp only [FVertex.rank,FVertex.next]
  all_goals try { split_ifs } <;> simp_all [FVertex.rank] <;> omega

theorem folded_valid (k : ℕ) : Valid (folded k) := by
  constructor
  · intro v
    cases v <;> simp only [folded,FVertex.parents]
    all_goals try { split_ifs } <;> simp [FVertex.site_distinct]
  · intro v
    cases v <;> cases_type* Bool <;>
      simp only [folded,FVertex.children,FVertex.next]
    all_goals try { split_ifs } <;> simp [aTaxon,bTaxon,cTaxon]
  · exact folded_adjacency k
  · exact folded_increases k
  · rfl
  · rfl
  · rfl
  · simp [folded,FVertex.children]
  · intro s t h; cases h; rfl
  · intro s; rfl
  · intro s; rfl
  · intro v
    cases v <;> cases_type* Bool <;>
      simp only [folded,FVertex.parents,FVertex.children]
    all_goals try { split_ifs } <;> simp_all
    all_goals try { exact Or.inr (Or.inl ⟨_,rfl⟩) }

theorem folded_binary (k : ℕ) : Binary (folded k) := by
  intro v
  cases v <;> cases_type* Bool <;>
    simp only [folded,FVertex.parents,FVertex.children]
  all_goals try { split_ifs } <;> simp

theorem folded_terminal (k : ℕ) : Terminal (folded k) := by
  intro v hv
  cases v with
  | hybrid s => exact ⟨s,rfl⟩
  | stem i j =>
      simp only [folded,FVertex.parents] at hv
      split_ifs at hv <;> simp at hv
  | crown i =>
      simp only [folded,FVertex.parents] at hv
      split_ifs at hv <;> simp at hv
  | root => simp [folded,FVertex.parents] at hv
  | dup => simp [folded,FVertex.parents] at hv
  | cherry i => simp [folded,FVertex.parents] at hv
  | leaf s => simp [folded,FVertex.parents] at hv

theorem folded_hybrid_count (k : ℕ) : hybridCount (folded k) = k+3 := by
  have hf : (Finset.univ.filter (fun v : FVertex k =>
      2 ≤ ((folded k).parents v).length)) =
      Finset.univ.image (FVertex.hybrid : Species k → FVertex k) := by
    ext v
    cases v <;> simp only [folded,FVertex.parents]
    all_goals try { split_ifs } <;> simp
  have hi : Function.Injective (FVertex.hybrid : Species k → FVertex k) := by
    intro s t h; cases h; rfl
  rw [hybridCount,hf,Finset.card_image_of_injective _ hi]
  simp [Species,Fintype.card_sum,Nat.add_comm]

lemma folded_hybrid_leaf (k : ℕ) (s : Species k) :
    Reach (folded k) (.hybrid s) (.leaf s) :=
  Relation.ReflTransGen.single (by simp [Arc,folded,FVertex.children])

lemma folded_triple (k : ℕ) (i : Bool) :
    Realizes (folded k) (triple i) (.crown i) := by
  cases i
  · change Realizes (folded k)
      (.node (.node (.leaf aTaxon) (.leaf bTaxon)) (.leaf cTaxon)) (.crown false)
    refine realizes_node_of_fork (folded_valid k) (x := .cherry false) ?_ (.leaf _) ?_
    · apply realizes_node_of_fork (folded_valid k) (.leaf _) (.leaf _)
      exact ⟨.hybrid aTaxon,.hybrid bTaxon,
        by simp [Arc,folded,FVertex.children],by simp [Arc,folded,FVertex.children],
        by simp [aTaxon,bTaxon],folded_hybrid_leaf k _,folded_hybrid_leaf k _⟩
    · exact ⟨.cherry false,.hybrid cTaxon,
        by simp [Arc,folded,FVertex.children],by simp [Arc,folded,FVertex.children],
        by simp,Relation.ReflTransGen.refl,folded_hybrid_leaf k _⟩
  · change Realizes (folded k)
      (.node (.leaf aTaxon) (.node (.leaf bTaxon) (.leaf cTaxon))) (.crown true)
    refine realizes_node_of_fork (folded_valid k) (y := .cherry true) (.leaf _) ?_ ?_
    · apply realizes_node_of_fork (folded_valid k) (.leaf _) (.leaf _)
      exact ⟨.hybrid bTaxon,.hybrid cTaxon,
        by simp [Arc,folded,FVertex.children],by simp [Arc,folded,FVertex.children],
        by simp [bTaxon,cTaxon],folded_hybrid_leaf k _,folded_hybrid_leaf k _⟩
    · exact ⟨.hybrid aTaxon,.cherry true,
        by simp [Arc,folded,FVertex.children],by simp [Arc,folded,FVertex.children],
        by simp,folded_hybrid_leaf k _,Relation.ReflTransGen.refl⟩

lemma folded_pad (k : ℕ) (i : Bool) (j : ℕ) :
    Realizes (folded k) (pad (triple i) j) (FVertex.next i j) := by
  by_cases hj : j < k
  · rw [pad,dif_pos hj]
    change Realizes (folded k)
      (.node (.leaf (Sum.inr ⟨j,hj⟩)) (pad (triple i) (j+1))) (.stem i ⟨j,hj⟩)
    apply realizes_node_of_fork (folded_valid k) (.leaf _) (folded_pad k i (j+1))
    refine ⟨.hybrid (Sum.inr ⟨j,hj⟩),FVertex.next i (j+1),
      by simp [Arc,folded,FVertex.children],by simp [Arc,folded,FVertex.children],?_,
      folded_hybrid_leaf k _,Relation.ReflTransGen.refl⟩
    unfold FVertex.next
    try { split_ifs } <;> simp
  · rw [pad,dif_neg hj]
    simpa [FVertex.next,hj] using folded_triple k i
termination_by k-j
decreasing_by omega

theorem folded_reconciliation (k : ℕ) :
    PairReconciles (folded k) (copyTree k false) (copyTree k true) := by
  refine ⟨.root,.dup,FVertex.next false 0,FVertex.next true 0,
    by simp [Arc,folded,FVertex.children],?_,?_,folded_pad k false 0,folded_pad k true 0⟩
  · exact Relation.ReflTransGen.single (by simp [Arc,folded,FVertex.children])
  · exact Relation.ReflTransGen.single (by simp [Arc,folded,FVertex.children])

end FoldingGap
