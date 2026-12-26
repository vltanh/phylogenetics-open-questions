import FoldingGap.Facts
namespace FoldingGap

set_option maxHeartbeats 2000000 in
theorem witness_adjacency (k : ℕ) (u v : OVertex k) :
    Arc (witness k) u v ↔ u ∈ OVertex.parents v := by
  cases u <;> cases v
  all_goals first | cases_type* Species | skip
  all_goals simp only [Arc, witness, OVertex.children, OVertex.parents, OVertex.next,
    List.mem_cons, List.mem_singleton, List.not_mem_nil]
  all_goals first | split_ifs | skip
  all_goals simp_all [aTaxon, bTaxon, cTaxon, Fin.ext_iff, -Fin.val_eq_zero_iff] <;> (try omega)
  subst k
  exact Fin.elim0 (by assumption)

private theorem next_rank (k j : ℕ) :
    OVertex.rank (OVertex.next (k := k) j) = min (j + 1) (k + 1) := by
  unfold OVertex.next
  split_ifs <;> simp [OVertex.rank, *] <;> omega

theorem witness_increases (k : ℕ) (u v : OVertex k)
    (h : Arc (witness k) u v) : OVertex.rank u < OVertex.rank v := by
  cases u with
  | root =>
    have eq : v = OVertex.next 0 := by simpa [Arc, witness, OVertex.children] using h
    subst v
    change 0 < OVertex.rank (OVertex.next (k := k) 0)
    rw [next_rank]
    omega
  | fork =>
    simp [Arc, witness, OVertex.children] at h
    rcases h with rfl | rfl <;> simp [OVertex.rank]
  | left =>
    simp [Arc, witness, OVertex.children] at h
    rcases h with rfl | rfl <;> simp [OVertex.rank]
  | right =>
    simp [Arc, witness, OVertex.children] at h
    rcases h with rfl | rfl <;> simp [OVertex.rank]
  | hybrid =>
    simp [Arc, witness, OVertex.children] at h
    subst v
    simp [OVertex.rank]
  | stem i =>
    simp [Arc, witness, OVertex.children] at h
    rcases h with rfl | rfl
    · simp only [OVertex.rank]
      have hi := i.isLt
      omega
    · change i.val + 1 < OVertex.rank (OVertex.next (k := k) (i.val + 1))
      rw [next_rank]
      have hi := i.isLt
      omega
  | leaf s => simp [Arc, witness, OVertex.children] at h

private theorem leaf_ne_next {k : ℕ} (s : Species k) (j : ℕ) :
    OVertex.leaf s ≠ OVertex.next j := by
  by_cases h : j < k <;> simp [OVertex.next, h]

theorem witness_valid (k : ℕ) : Valid (witness k) := by
  constructor
  · intro v
    cases v
    all_goals first | cases_type* Species | skip
    all_goals simp [witness, OVertex.parents]
    all_goals split_ifs <;> simp_all
  · intro v
    cases v <;> simp [witness, OVertex.children, leaf_ne_next]
    all_goals split_ifs <;> simp_all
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
    cases v
    all_goals first | cases_type* Species | skip
    all_goals simp [witness, OVertex.parents, OVertex.children]
    all_goals split_ifs <;> simp_all

theorem witness_binary (k : ℕ) : Binary (witness k) := by
  intro v
  cases v
  all_goals first | cases_type* Species | skip
  all_goals simp [witness, OVertex.parents, OVertex.children]
  all_goals split_ifs <;> simp_all

theorem witness_hybrid_count (k : ℕ) : hybridCount (witness k) = 1 := by
  have hf : (Finset.univ.filter (fun v : OVertex k =>
      2 ≤ ((witness k).parents v).length)) = {OVertex.hybrid} := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    cases v
    all_goals first | cases_type* Species | skip
    all_goals simp [witness, OVertex.parents]
    all_goals split_ifs <;> simp_all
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
  · rw [pad, dif_pos hj]
    rw [show OVertex.next (k := k) j = .stem ⟨j, hj⟩ by simp [OVertex.next, hj]]
    change Realizes (witness k)
      (.node (.leaf (Sum.inr ⟨j,hj⟩)) (pad (triple flip) (j+1))) (.stem ⟨j,hj⟩)
    apply realizes_node_of_fork (witness_valid k) (.leaf _) (witness_pad k flip (j+1))
    refine ⟨.leaf (Sum.inr ⟨j,hj⟩),OVertex.next (j+1),
      by simp [Arc,witness,OVertex.children],by simp [Arc,witness,OVertex.children],?_,
      Relation.ReflTransGen.refl,Relation.ReflTransGen.refl⟩
    exact leaf_ne_next _ _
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
