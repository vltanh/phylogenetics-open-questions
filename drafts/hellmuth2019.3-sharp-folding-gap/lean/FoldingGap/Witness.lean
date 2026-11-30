import FoldingGap.Facts
namespace FoldingGap

theorem witness_adjacency (k : ℕ) (u v : OVertex k) :
    Arc (witness k) u v ↔ u ∈ OVertex.parents v := by
  cases u <;> cases v <;> cases_type* Sum <;>
    simp only [Arc,witness,OVertex.children,OVertex.parents,OVertex.next,
      List.mem_cons,List.mem_singleton,List.not_mem_nil] <;>
    try { split_ifs } <;> simp_all [aTaxon,bTaxon,cTaxon,Fin.ext_iff] <;> omega

theorem witness_increases (k : ℕ) (u v : OVertex k)
    (h : Arc (witness k) u v) : OVertex.rank u < OVertex.rank v := by
  cases u <;> simp only [Arc,witness,OVertex.children,List.mem_cons,List.mem_singleton,
    List.not_mem_nil] at h
  all_goals try { rcases h with rfl | rfl }
  all_goals try { subst v }
  all_goals simp only [OVertex.rank,OVertex.next]
  all_goals try { split_ifs } <;> simp_all [OVertex.rank] <;> omega

theorem witness_valid (k : ℕ) : Valid (witness k) := by
  constructor
  · intro v
    cases v <;> cases_type* Sum <;> simp only [witness,OVertex.parents]
    all_goals try { split_ifs } <;> simp
  · intro v
    cases v <;> simp only [witness,OVertex.children,OVertex.next]
    all_goals try { split_ifs } <;> simp
  · exact witness_adjacency k
  · exact witness_increases k
  · rfl
  · rfl
  · by_cases hk : 0 < k
    · simp [witness,OVertex.next,hk,OVertex.parents]
    · simp [witness,OVertex.next,hk,OVertex.parents]
  · by_cases hk : 0 < k <;> simp [witness,OVertex.next,hk,OVertex.children]
  · intro s t h; cases h; rfl
  · intro s
    cases s with
    | inl s => fin_cases s <;> rfl
    | inr i => rfl
  · intro s; rfl
  · intro v
    cases v <;> cases_type* Sum <;> simp only [witness,OVertex.parents,OVertex.children]
    all_goals try { split_ifs } <;> simp_all
    all_goals try { exact Or.inr (Or.inl ⟨_,rfl⟩) }

theorem witness_binary (k : ℕ) : Binary (witness k) := by
  intro v
  cases v <;> cases_type* Sum <;> simp only [witness,OVertex.parents,OVertex.children]
  all_goals try { split_ifs } <;> simp

theorem witness_hybrid_count (k : ℕ) : hybridCount (witness k) = 1 := by
  have hf : (Finset.univ.filter (fun v : OVertex k =>
      2 ≤ ((witness k).parents v).length)) = {OVertex.hybrid} := by
    ext v
    cases v <;> cases_type* Sum <;> simp only [witness,OVertex.parents]
    all_goals try { split_ifs } <;> simp
  simp only [hybridCount,hf,Finset.card_singleton]

lemma witness_arc {k : ℕ} {u v : OVertex k}
    (h : v ∈ OVertex.children u) : Arc (witness k) u v := h

lemma witness_cherry_left (k : ℕ) :
    Fork (witness k) .left (.leaf aTaxon) (.leaf bTaxon) := by
  refine ⟨.leaf aTaxon,.hybrid,by simp [Arc,witness,OVertex.children],
    by simp [Arc,witness,OVertex.children],by simp,Relation.ReflTransGen.refl,?_⟩
  exact Relation.ReflTransGen.single (by simp [Arc,witness,OVertex.children])

lemma witness_cherry_right (k : ℕ) :
    Fork (witness k) .right (.leaf bTaxon) (.leaf cTaxon) := by
  refine ⟨.hybrid,.leaf cTaxon,by simp [Arc,witness,OVertex.children],
    by simp [Arc,witness,OVertex.children],by simp,?_,Relation.ReflTransGen.refl⟩
  exact Relation.ReflTransGen.single (by simp [Arc,witness,OVertex.children])

lemma witness_triple (k : ℕ) (flip : Bool) :
    Realizes (witness k) (triple flip) .fork := by
  cases flip
  · change Realizes (witness k) (.node (.node (.leaf aTaxon) (.leaf bTaxon)) (.leaf cTaxon)) .fork
    apply realizes_node_of_fork (witness_valid k) (realizes_node_of_fork (witness_valid k) (.leaf _) (.leaf _) (witness_cherry_left k)) (.leaf _)
    refine ⟨.left,.right,by simp [Arc,witness,OVertex.children],
      by simp [Arc,witness,OVertex.children],by simp,Relation.ReflTransGen.refl,?_⟩
    exact Relation.ReflTransGen.single (by simp [Arc,witness,OVertex.children])
  · change Realizes (witness k) (.node (.leaf aTaxon) (.node (.leaf bTaxon) (.leaf cTaxon))) .fork
    apply realizes_node_of_fork (witness_valid k) (.leaf _) (realizes_node_of_fork (witness_valid k) (.leaf _) (.leaf _) (witness_cherry_right k))
    refine ⟨.left,.right,by simp [Arc,witness,OVertex.children],
      by simp [Arc,witness,OVertex.children],by simp,?_,Relation.ReflTransGen.refl⟩
    exact Relation.ReflTransGen.single (by simp [Arc,witness,OVertex.children])

lemma witness_pad (k : ℕ) (flip : Bool) (j : ℕ) :
    Realizes (witness k) (pad (triple flip) j) (OVertex.next j) := by
  by_cases hj : j < k
  · rw [pad,dif_pos hj]
    change Realizes (witness k)
      (.node (.leaf (Sum.inr ⟨j,hj⟩)) (pad (triple flip) (j+1))) (.stem ⟨j,hj⟩)
    apply realizes_node_of_fork (witness_valid k) (.leaf _) (witness_pad k flip (j+1))
    refine ⟨.leaf (Sum.inr ⟨j,hj⟩),OVertex.next (j+1),
      by simp [Arc,witness,OVertex.children],by simp [Arc,witness,OVertex.children],?_,
      Relation.ReflTransGen.refl,Relation.ReflTransGen.refl⟩
    unfold OVertex.next
    try { split_ifs } <;> simp
  · rw [pad,dif_neg hj]
    simpa [OVertex.next,hj] using witness_triple k flip
termination_by k-j
decreasing_by omega

theorem witness_reconciliation (k : ℕ) :
    PairReconciles (witness k) (copyTree k false) (copyTree k true) := by
  exact ⟨.root,OVertex.next 0,OVertex.next 0,OVertex.next 0,
    by simp [Arc,witness,OVertex.children],Relation.ReflTransGen.refl,
    Relation.ReflTransGen.refl,witness_pad k false 0,witness_pad k true 0⟩

/-- The lower bound quantifies over every finite valid multi-arc-free species network,
    not merely the explicit candidate family. -/
theorem optimum_one (k : ℕ) :
    (Valid (witness k) ∧ Binary (witness k) ∧ hybridCount (witness k) = 1 ∧
      PairReconciles (witness k) (copyTree k false) (copyTree k true)) ∧
    (∀ {W : Type} [Fintype W] [DecidableEq W] (N : Graph W (Species k)),
      Valid N → PairReconciles N (copyTree k false) (copyTree k true) → 1 ≤ hybridCount N) := by
  exact ⟨⟨witness_valid k,witness_binary k,witness_hybrid_count k,witness_reconciliation k⟩,
    fun N hn hr => positive_lower_bound k hn hr⟩

end FoldingGap
