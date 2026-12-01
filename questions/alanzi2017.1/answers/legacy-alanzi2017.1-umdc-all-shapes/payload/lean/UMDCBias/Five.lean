import UMDCBias.Budget

namespace UMDCBias
open scoped BigOperators
set_option maxRecDepth 20000
set_option maxHeartbeats 0

/-- Recomputed from the definition of UMDC, including minimization over all seven edges.
    The corrected entries are not inferred from the printed table. -/
theorem five_cost_table (j : Fin 15) :
    Tree.umdc (fiveGene j) fiveC = costC j ∧
    Tree.umdc (fiveGene j) fiveP = costP j ∧
    Tree.umdc (fiveGene j) fiveB = costB j := by
  fin_cases j <;> decide

theorem five_gene_valid (j : Fin 15) : (fiveGene j).Valid ∧ (fiveGene j).taxa = Finset.univ := by
  fin_cases j <;> decide

theorem five_species_valid : fiveC.Valid ∧ fiveP.Valid ∧ fiveB.Valid ∧
    fiveC.taxa = Finset.univ ∧ fiveP.taxa = Finset.univ ∧ fiveB.taxa = Finset.univ := by
  decide

/-- The competitor differs only in its root edge. Child order is immaterial. -/
theorem five_candidate_rooting : rootSwap fiveP ∈ Tree.rootings fiveC ∧
    rootSwap fiveP ∈ Tree.rootings fiveB := by
  decide

theorem five_pointwise_dominance (j : Fin 15) :
    Tree.umdc (fiveGene j) fiveP ≤ Tree.umdc (fiveGene j) fiveC ∧
    Tree.umdc (fiveGene j) fiveP ≤ Tree.umdc (fiveGene j) fiveB := by
  rw [(five_cost_table j).1, (five_cost_table j).2.1, (five_cost_table j).2.2]
  fin_cases j <;> decide

theorem five_laws_normalize (X Y Z : ℝ) :
    (∑ j, lawC X Y Z j) = 1 ∧ (∑ j, lawB X Y Z j) = 1 := by
  constructor <;> norm_num [lawC, lawB, Fin.sum_univ_succ] <;> ring

/-- Exact expected advantage of the wrong root, using the actual finite score. -/
theorem five_expected_gaps (X Y Z : ℝ) :
    (∑ j, lawC X Y Z j * ((Tree.umdc (fiveGene j) fiveC:ℝ) - Tree.umdc (fiveGene j) fiveP)) = gapC X Y Z ∧
    (∑ j, lawB X Y Z j * ((Tree.umdc (fiveGene j) fiveB:ℝ) - Tree.umdc (fiveGene j) fiveP)) = gapB X Y Z := by
  have hC : ∀ j, Tree.umdc (fiveGene j) fiveC = costC j := fun j => (five_cost_table j).1
  have hP : ∀ j, Tree.umdc (fiveGene j) fiveP = costP j := fun j => (five_cost_table j).2.1
  have hB : ∀ j, Tree.umdc (fiveGene j) fiveB = costB j := fun j => (five_cost_table j).2.2
  simp_rw [hC, hP, hB]
  constructor <;> norm_num [lawC, lawB, costC, costP, costB, gapC, gapB, Fin.sum_univ_succ] <;> ring

theorem five_gaps_positive {X Y Z : ℝ} (hX : 0 < X) (hY : 0 < Y) (hZ : 0 < Z) :
    0 < gapC X Y Z ∧ 0 < gapB X Y Z := by
  constructor
  · unfold gapC; positivity
  · unfold gapB; positivity

theorem half_parameter_gaps : gapC (1/2) (1/2) (1/2) = 107/5120 ∧
    gapB (1/2) (1/2) (1/2) = 103/480 := by
  norm_num [gapC, gapB]

namespace Tree
variable {α : Type*} [DecidableEq α]

lemma graft_rootings_mem (blocks : Fin 5 → Tree α) {g r : Tree (Fin 5)}
    (hr : r ∈ rootings g) : graft blocks r ∈ rootings (graft blocks g) := by
  cases g with
  | leaf i =>
      simp only [rootings, Finset.mem_singleton] at hr
      subst r
      cases h : blocks i with
      | leaf a => simp [graft, h, rootings]
      | node a b =>
          simp only [graft, h, rootings]
          exact Finset.mem_union_left _ (self_mem_placements _ _)
  | node l u =>
      rcases Finset.mem_union.mp hr with h | h
      · exact Finset.mem_union_left _ (graft_placements_mem blocks h)
      · exact Finset.mem_union_right _ (graft_placements_mem blocks h)

/-- Same full unrooted topology, for arbitrary substituted species subtrees. -/
theorem grafted_candidate_rooting (S : Fin 5 → Tree α) (kind : CoreKind) :
    graft S (rootSwap fiveP) ∈ rootings (graft S (trueCore kind)) := by
  cases kind
  · exact graft_rootings_mem S five_candidate_rooting.1
  · exact graft_rootings_mem S five_candidate_rooting.2

lemma dc_rootSwap_species (g s : Tree α) : dc g (rootSwap s) = dc g s := by
  cases s with
  | leaf a => rfl
  | node a b => simp only [rootSwap, dc, taxa, Finset.union_comm, Nat.add_comm]

lemma umdc_rootSwap_species (g s : Tree α) : umdc g (rootSwap s) = umdc g s := by
  unfold umdc
  simp only [dc_rootSwap_species]

/-- The ordered representative used for the root-edge certificate has exactly
    the candidate score used by the expectation and statistical statements. -/
theorem grafted_candidate_same_score (S : Fin 5 → Tree α) (g : Tree α) :
    umdc g (graft S (rootSwap fiveP)) = umdc g (graft S fiveP) := by
  change umdc g (rootSwap (graft S fiveP)) = umdc g (graft S fiveP)
  exact umdc_rootSwap_species g _

lemma five_graft_cost {G S : Fin 5 → Tree α}
    (separated : Pairwise (fun i j => Disjoint (G i).taxa (G j).taxa))
    (same : ∀ i, (G i).taxa = (S i).taxa)
    (vG : ∀ i, (G i).Valid) (vS : ∀ i, (S i).Valid)
    (g s : Tree (Fin 5)) (vg : g.Valid) (vs : s.Valid)
    (fullg : g.taxa = Finset.univ) (fulls : s.taxa = Finset.univ) :
    umdc (graft G g) (graft S s) = umdc g s + sumLeaves (fun i => dc (G i) (S i)) s := by
  have sepS : Pairwise (fun i j => Disjoint (S i).taxa (S j).taxa) := by
    intro i j hij; rw [← same i, ← same j]; exact separated hij
  cases g with
  | leaf i =>
      have h := congrArg Finset.card fullg
      norm_num [taxa] at h
  | node l r =>
      exact umdc_graft separated same l r s vg fullg fulls
        (graft_valid separated vG _ vg) (graft_valid sepS vS _ vs)

/-- The two wrong-root advantages survive arbitrary common block grafts exactly. -/
theorem five_grafted_gaps {G S : Fin 5 → Tree α}
    (separated : Pairwise (fun i j => Disjoint (G i).taxa (G j).taxa))
    (same : ∀ i, (G i).taxa = (S i).taxa)
    (vG : ∀ i, (G i).Valid) (vS : ∀ i, (S i).Valid) (j : Fin 15) :
    ((umdc (graft G (fiveGene j)) (graft S fiveC):ℤ) -
      umdc (graft G (fiveGene j)) (graft S fiveP)) = (costC j:ℤ) - costP j ∧
    ((umdc (graft G (fiveGene j)) (graft S fiveB):ℤ) -
      umdc (graft G (fiveGene j)) (graft S fiveP)) = (costB j:ℤ) - costP j := by
  obtain ⟨vC, vP, vB, fC, fP, fB⟩ := five_species_valid
  have hc := five_graft_cost separated same vG vS (fiveGene j) fiveC
    (five_gene_valid j).1 vC (five_gene_valid j).2 fC
  have hp := five_graft_cost separated same vG vS (fiveGene j) fiveP
    (five_gene_valid j).1 vP (five_gene_valid j).2 fP
  have hb := five_graft_cost separated same vG vS (fiveGene j) fiveB
    (five_gene_valid j).1 vB (five_gene_valid j).2 fB
  simp_rw [hc, hp, hb, (five_cost_table j).1, (five_cost_table j).2.1, (five_cost_table j).2.2]
  simp only [Nat.cast_add, fiveC, fiveP, fiveB, coreC, coreP, coreB, sumLeaves]
  constructor <;> ring

lemma block_union_card_lt_full {S : Fin 5 → Tree α}
    (separated : Pairwise (fun i j => Disjoint (S i).taxa (S j).taxa))
    (I : Finset (Fin 5)) (i : Fin 5) (hi : i ∉ I) :
    (I.biUnion (fun j => (S j).taxa)).card < (Finset.univ.biUnion (fun j => (S j).taxa)).card := by
  apply Finset.card_lt_card
  apply Finset.ssubset_iff_subset_ne.mpr
  constructor
  · intro a ha
    obtain ⟨j, hj, haj⟩ := Finset.mem_biUnion.mp ha
    exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, haj⟩
  · intro heq
    have sub : (S i).taxa ⊆ I.biUnion (fun j => (S j).taxa) := by
      rw [heq]
      intro a ha
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, ha⟩
    exact hi ((block_subset_union_iff separated I i).1 sub)

lemma five_proper_clade_sizes {S : Fin 5 → Tree α}
    (separated : Pairwise (fun i j => Disjoint (S i).taxa (S j).taxa)) :
    (((S 0).taxa ∪ (S 1).taxa) ∪ (S 2).taxa).card < (graft S fiveC).taxa.card ∧
    ((((S 0).taxa ∪ (S 1).taxa) ∪ (S 2).taxa) ∪ (S 3).taxa).card < (graft S fiveC).taxa.card ∧
    ((S 3).taxa ∪ (S 4).taxa).card < (graft S fiveC).taxa.card ∧
    (((S 0).taxa ∪ (S 1).taxa) ∪ ((S 3).taxa ∪ (S 4).taxa)).card < (graft S fiveC).taxa.card := by
  have proper (t : Tree (Fin 5)) (i : Fin 5) (hi : i ∉ t.taxa) :
      (graft S t).taxa.card < (graft S fiveC).taxa.card := by
    rw [graft_taxa, graft_taxa, five_species_valid.2.2.2.1]
    exact block_union_card_lt_full separated t.taxa i hi
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact proper (.node (.node (.leaf 0) (.leaf 1)) (.leaf 2)) 3 (by decide)
  · exact proper (.node (.node (.node (.leaf 0) (.leaf 1)) (.leaf 2)) (.leaf 3)) 4 (by decide)
  · exact proper (.node (.leaf 3) (.leaf 4)) 0 (by decide)
  · exact proper (.node (.node (.leaf 0) (.leaf 1)) (.node (.leaf 3) (.leaf 4))) 2 (by decide)

/-- Uniform score perturbation bound, automatically checking that the changed
    clades are proper for five separated nonempty blocks. -/
theorem full_umdc_budget {S : Fin 5 → Tree α}
    (separated : Pairwise (fun i j => Disjoint (S i).taxa (S j).taxa))
    (kind : CoreKind) (g : Tree α) (vg : g.Valid)
    (hn : 2 ≤ (graft S fiveC).taxa.card) :
    |(umdc g (graft S (trueCore kind)):ℤ) - umdc g (graft S fiveP)| ≤
      match kind with
      | .caterpillar => 2*((graft S fiveC).taxa.card-2:ℕ)
      | .balanced => ((graft S fiveC).taxa.card-2:ℕ) := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := five_proper_clade_sizes separated
  cases kind
  · exact caterpillar_umdc_bound g (S 0) (S 1) (S 2) (S 3) (S 4) vg hn h₁ h₂ h₃ h₄
  · exact balanced_umdc_bound g (S 0) (S 1) (S 2) (S 3) (S 4) vg hn h₁ h₄

end Tree
end UMDCBias
