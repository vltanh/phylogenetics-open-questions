import TreeChildDCHardness.Reduction

namespace TreeChildDCHardness

variable {n L : ℕ}

set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

open scoped BigOperators

private abbrev TaxonCode (n L : ℕ) :=
  Unit ⊕ (Fin 3 ⊕ (Fin 3 ⊕ ((Fin 3 × Fin L) ⊕
    ((Fin 3 × Fin n) ⊕ (Fin n ⊕ Fin n)))))

private def taxonCode : Taxon n L ≃ TaxonCode n L where
  toFun
    | .outgroup => .inl ()
    | .anchor a => .inr (.inl a)
    | .tail a => .inr (.inr (.inl a))
    | .stemLeaf a i => .inr (.inr (.inr (.inl (a,i))))
    | .portLeaf a j => .inr (.inr (.inr (.inr (.inl (a,j)))))
    | .side j => .inr (.inr (.inr (.inr (.inr (.inl j)))))
    | .variable j => .inr (.inr (.inr (.inr (.inr (.inr j)))))
  invFun
    | .inl _ => .outgroup
    | .inr (.inl a) => .anchor a
    | .inr (.inr (.inl a)) => .tail a
    | .inr (.inr (.inr (.inl (a,i)))) => .stemLeaf a i
    | .inr (.inr (.inr (.inr (.inl (a,j))))) => .portLeaf a j
    | .inr (.inr (.inr (.inr (.inr (.inl j))))) => .side j
    | .inr (.inr (.inr (.inr (.inr (.inr j))))) => .variable j
  left_inv x := by cases x <;> rfl
  right_inv x := by
    rcases x with u | a | a | ⟨a,i⟩ | ⟨a,j⟩ | j | j
    · cases u; rfl
    all_goals rfl

theorem taxa_card : Fintype.card (Taxon n L) = 7+3*L+5*n := by
  rw [Fintype.card_congr (taxonCode (n := n) (L := L))]
  simp [TaxonCode] <;> ring

private abbrev VertexCode (n L : ℕ) :=
  Fin 3 ⊕ ((Fin 3 × Fin L) ⊕ ((Fin 3 × Fin (n+1)) ⊕
    ((Fin 3 × Fin n) ⊕ (Fin n ⊕ (Fin n ⊕ (Fin n ⊕ Taxon n L))))))

private def vertexCode : Vertex n L ≃ VertexCode n L where
  toFun
    | .root => .inl 0
    | .hub => .inl 1
    | .splitHub => .inl 2
    | .stem a i => .inr (.inl (a,i))
    | .core a j => .inr (.inr (.inl (a,j)))
    | .port a j => .inr (.inr (.inr (.inl (a,j))))
    | .firstRetic j => .inr (.inr (.inr (.inr (.inl j))))
    | .split j => .inr (.inr (.inr (.inr (.inr (.inl j)))))
    | .secondRetic j => .inr (.inr (.inr (.inr (.inr (.inr (.inl j))))))
    | .leaf x => .inr (.inr (.inr (.inr (.inr (.inr (.inr x))))))
  invFun
    | .inl a => if a = 0 then .root else if a = 1 then .hub else .splitHub
    | .inr (.inl (a,i)) => .stem a i
    | .inr (.inr (.inl (a,j))) => .core a j
    | .inr (.inr (.inr (.inl (a,j)))) => .port a j
    | .inr (.inr (.inr (.inr (.inl j)))) => .firstRetic j
    | .inr (.inr (.inr (.inr (.inr (.inl j))))) => .split j
    | .inr (.inr (.inr (.inr (.inr (.inr (.inl j)))))) => .secondRetic j
    | .inr (.inr (.inr (.inr (.inr (.inr (.inr x)))))) => .leaf x
  left_inv x := by cases x <;> simp
  right_inv x := by
    rcases x with a | ⟨a,i⟩ | ⟨a,j⟩ | ⟨a,j⟩ | j | j | j | x
    · fin_cases a <;> rfl
    all_goals rfl

theorem vertices_card : Fintype.card (Vertex n L) = 13+6*L+14*n := by
  rw [Fintype.card_congr (vertexCode (n := n) (L := L))]
  simp [VertexCode, taxa_card] <;> ring

private def reticulationCode :
    {v : Vertex n L // isRetic v = true} ≃ (Fin n ⊕ Fin n) where
  toFun x := by
    obtain ⟨v,hv⟩ := x
    cases v <;> simp_all [isRetic]
    case firstRetic j => exact .inl j
    case secondRetic j => exact .inr j
  invFun
    | .inl j => ⟨.firstRetic j, rfl⟩
    | .inr j => ⟨.secondRetic j, rfl⟩
  left_inv x := by
    obtain ⟨v,hv⟩ := x
    cases v <;> simp only [isRetic, Bool.false_eq_true] at hv
    all_goals rfl
  right_inv x := by cases x <;> rfl

theorem reticulation_count :
    Fintype.card {v : Vertex n L // isRetic v = true} = 2*n := by
  rw [Fintype.card_congr (reticulationCode (n := n) (L := L))]
  simp <;> omega

theorem port_tree_leafcount (s : Switching n) (a : Fin 3) (j : Fin n) :
    (portTree (L := L) s a j).leaves.length =
      1 + (if a = abArm s j then 1 else 0) +
        (if a = variableArm s j then 1 else 0) := by
  fin_cases a <;> cases h₁ : (s j).1 <;> cases h₂ : (s j).2 <;>
    simp [portTree, BTree.leaves, abArm, variableArm, h₁, h₂]

theorem port_tree_three_arms (s : Switching n) (j : Fin n) :
    ∑ a : Fin 3, (portTree (L := L) s a j).leaves.length = 5 := by
  simp [port_tree_leafcount, Finset.sum_add_distrib]

theorem arm_tree_leafcount (s : Switching n) (a : Fin 3) :
    (armTree (L := L) s a).leaves.length =
      L+2 + ∑ j : Fin n, (portTree (L := L) s a j).leaves.length := by
  simp [armTree, coreTree, BTree.leaves_spine, BTree.leaves,
    List.length_flatten, List.map_map, List.map_ofFn, List.sum_ofFn]
  omega

theorem displayed_tree_leafcount (s : Switching n) :
    (displayedTree (L := L) s).leaves.length = 7+3*L+5*n := by
  have hs : (∑ a : Fin 3, (armTree (L := L) s a).leaves.length) = 6+3*L+5*n := by
    simp only [arm_tree_leafcount, Finset.sum_add_distrib]
    rw [Finset.sum_comm]
    simp only [port_tree_three_arms, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul]
    ring
  rw [Fin.sum_univ_three] at hs
  simp only [displayedTree, BTree.leaves, List.length_append, List.length_singleton]
  omega

/-- Every displayed species leaf is present exactly once. Together with
    `leafPath_realized`, this makes `leafPath` the genuine species-tree path. -/
theorem displayed_tree_unique_labels (s : Switching n) :
    (displayedTree (L := L) s).leaves.Nodup := by
  have he : (displayedTree (L := L) s).leaves.toFinset = Finset.univ := by
    ext x
    simp [all_taxa_displayed s x]
  apply (Multiset.toFinset_card_eq_card_iff_nodup
    (m := ((displayedTree (L := L) s).leaves : Multiset (Taxon n L)))).1
  change (displayedTree (L := L) s).leaves.toFinset.card =
    (displayedTree (L := L) s).leaves.length
  rw [he, Finset.card_univ, taxa_card, displayed_tree_leafcount]

theorem every_species_in_gene (es : List (Label n × Label n)) (x : Taxon n L) :
    x ∈ (geneTree (L := L) es).leaves := by
  by_cases ho : x = .outgroup
  · subst x
    simp [geneTree, BTree.leaves_spine, coverGadget, BTree.leaves]
  · have hx := (coverage_mem x).2 ho
    have ha : (Taxon.anchor 0 : Taxon n L) ∈ nonOutgroupTaxa := by
      exact (coverage_mem _).2 (by simp)
    have hp := List.perm_cons_erase ha
    have hx' : x = .anchor 0 ∨ x ∈ coverRest := by
      have := hp.mem_iff.mp hx
      simpa [coverRest] using this
    rcases hx' with rfl | hx'
    · simp [geneTree, BTree.leaves_spine, coverGadget, BTree.leaves]
    · simp [geneTree, BTree.leaves_spine, List.mem_flatten, List.mem_map,
        coverGadget, BTree.leaves, hx']
      exact Or.inr (Or.inl ⟨x, hx', Or.inl rfl⟩)

theorem polynomial_output_counts (es : List (Label n × Label n)) :
    Fintype.card (Vertex n (armLength n es.length)) =
      6*n*es.length+48*es.length+38*n+31 ∧
    Fintype.card (Taxon n (armLength n es.length)) =
      3*n*es.length+24*es.length+17*n+16 ∧
    (geneTree (L := armLength n es.length) es).leaves.length =
      6*n*es.length+51*es.length+34*n+30 := by
  simp only [vertices_card, taxa_card, gene_leaves_count, armLength_polynomial]
  constructor
  · ring
  · constructor <;> ring

end TreeChildDCHardness
