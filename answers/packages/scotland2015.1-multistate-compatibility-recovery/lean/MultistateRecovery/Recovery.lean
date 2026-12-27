import MultistateRecovery.Defs
open scoped Classical

namespace MultistateRecovery

open Finset

noncomputable section

private def cellEdge {r : ℕ} : (Fin r × Fin r) ↪ Sym2 (Fin r ⊕ Fin r) where
  toFun p := s(Sum.inl p.1, Sum.inr p.2)
  inj' := by
    intro p q h
    simpa only [Sym2.eq_iff, Sum.inl.injEq, Sum.inr.injEq,
      Sum.inl_ne_inr, Sum.inr_ne_inl, false_and, or_false, ← Prod.mk.injEq] using h

theorem incidence_edges {r : ℕ} (board : Finset (Fin r × Fin r)) :
    (incidence board).edgeFinset = board.map cellEdge := by
  classical
  ext edge
  refine Sym2.ind (fun u v => ?_) edge
  rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, Finset.mem_map]
  change (incidence board).Adj u v ↔ ∃ p ∈ board, s(Sum.inl p.1, Sum.inr p.2) = s(u,v)
  cases u <;> cases v <;> simp [incidence, Sym2.eq_iff, eq_comm]

/-- The standard pairwise compatibility representation gives an observable necessary condition. -/
theorem compatible_sparse {X : Type*} [Fintype X] {r : ℕ} (hr : 2 ≤ r)
    (f g : Character X r) (h : PairCompatible f g) : SparsePair f g := by
  classical
  letI : NeZero r := ⟨by omega⟩
  have hc := h.ncard_edgeSet_add_one_le_card
  have he : (incidence (support (pairWord f g))).edgeSet.ncard =
      (support (pairWord f g)).card := by
    rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset, incidence_edges, card_map]
  rw [he] at hc
  simp only [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_fin] at hc
  unfold SparsePair
  omega

theorem sparsePair_symm {X : Type*} [Fintype X] {r : ℕ} (f g : Character X r) :
    SparsePair f g ↔ SparsePair g f := by
  classical
  have hs : support (pairWord g f) = (support (pairWord f g)).image Prod.swap := by
    simp [support, pairWord, Finset.image_image, Function.comp_def] <;> rfl
  have hinj : Function.Injective (Prod.swap : Fin r × Fin r → Fin r × Fin r) :=
    fun _ _ h => Prod.swap_injective h
  unfold SparsePair
  rw [hs, card_image_of_injective _ hinj]

theorem sparseGraph_adj {X I : Type*} [Fintype X] {r : ℕ}
    (columns : I → Character X r) (i j : I) :
    (sparseGraph columns).Adj i j ↔ i ≠ j ∧ SparsePair (columns i) (columns j) := by
  rw [sparseGraph, SimpleGraph.fromRel_adj, ← sparsePair_symm (columns i) (columns j)]
  simp

variable {I : Type*} [Fintype I]

theorem clique_degree_lower (G : SimpleGraph I) (S : Finset I) (hS : Clique G S)
    (v : I) (hv : v ∈ S) : S.card ≤ degree G v + 1 := by
  classical
  have hsub : S.erase v ⊆ neighbours G v := by
    intro u hu
    exact mem_filter.mpr ⟨mem_univ _, hS v hv u (mem_erase.mp hu).2 (mem_erase.mp hu).1.symm⟩
  have hcard := card_le_card hsub
  rw [card_erase_of_mem hv] at hcard
  have hp : 0 < S.card := card_pos.mpr ⟨v, hv⟩
  unfold degree
  omega

theorem anchors_give_degree_separation (G : SimpleGraph I) (S : Finset I) (a b : I)
    (h : AnchorSeparated G S a b) : DegreeSeparated G S := by
  classical
  rcases h with ⟨ha, hb, hab, hclique, hnoise, hanchors⟩
  refine ⟨hclique, ?_⟩
  intro v hv
  have hsub : neighbours G v ⊆ (S.erase a).erase b := by
    intro u hu
    have hadj := (mem_filter.mp hu).2
    have huS : u ∈ S := by
      by_contra hnu
      exact hnoise v hv u hnu hadj
    have hua : u ≠ a := by intro heq; exact (hanchors v hv).1 (heq ▸ hadj)
    have hub : u ≠ b := by intro heq; exact (hanchors v hv).2 (heq ▸ hadj)
    exact mem_erase.mpr ⟨hub, mem_erase.mpr ⟨hua, huS⟩⟩
  have hcard := card_le_card hsub
  have hb' : b ∈ S.erase a := mem_erase.mpr ⟨hab.symm, hb⟩
  rw [card_erase_of_mem hb', card_erase_of_mem ha] at hcard
  have htwo : 2 ≤ S.card := by
    have hpair : ({a, b} : Finset I) ⊆ S := by simp [insert_subset_iff, ha, hb]
    have hle := card_le_card hpair
    simpa [hab] using hle
  unfold degree
  omega

theorem rankSet_exact (G : SimpleGraph I) (S : Finset I)
    (h : DegreeSeparated G S) : rankSet G S.card = S := by
  classical
  ext v
  simp only [rankSet, mem_filter, mem_univ, true_and]
  constructor
  · intro hv
    by_contra hnot
    have := h.2 v hnot
    omega
  · intro hv
    exact clique_degree_lower G S h.1 v hv

theorem height_exact (G : SimpleGraph I) (S : Finset I)
    (h : DegreeSeparated G S) : height G = S.card := by
  classical
  have hcard : S.card ≤ Fintype.card I := card_le_univ S
  have hupper : ∀ k, (if k ≤ (rankSet G k).card then k else 0) ≤ S.card := by
    intro k
    split_ifs with hk
    · by_contra hnot
      have hgt : S.card < k := by omega
      have hsub : rankSet G k ⊆ S := by
        intro v hv
        have hdeg := (mem_filter.mp hv).2
        by_contra hnv
        have := h.2 v hnv
        omega
      have := card_le_card hsub
      omega
    · omega
  apply Nat.le_antisymm
  · exact Finset.sup_le (fun k _ => hupper k)
  · have hmem : S.card ∈ range (Fintype.card I + 1) := mem_range.mpr (by omega)
    have hle := Finset.le_sup
      (f := fun k => if k ≤ (rankSet G k).card then k else 0) hmem
    simpa only [rankSet_exact G S h, le_refl, if_true, height] using hle

/-- The actual degree statistic identifies the signal size without it being supplied. -/
theorem recovery_exact (G : SimpleGraph I) (S : Finset I)
    (h : DegreeSeparated G S) : recovered G = S := by
  rw [recovered, height_exact G S h, rankSet_exact G S h]

theorem unique_maximum_clique (G : SimpleGraph I) (S : Finset I)
    (h : DegreeSeparated G S) (C : Finset I) (hC : Clique G C)
    (hsize : S.card ≤ C.card) : C = S := by
  classical
  have hsub : C ⊆ S := by
    intro v hv
    by_contra hnv
    have hlow := clique_degree_lower G C hC v hv
    have hupp := h.2 v hnv
    omega
  exact eq_of_subset_of_card_le hsub hsize

/-- Applies to any feasible-family notion whose feasible sets pass the pair test. -/
theorem unique_maximum_feasible (G : SimpleGraph I) (S : Finset I)
    (h : DegreeSeparated G S) (Feasible : Finset I → Prop) (hS : Feasible S)
    (hnecessary : ∀ C, Feasible C → Clique G C) :
    Feasible S ∧ ∀ C, Feasible C → S.card ≤ C.card → C = S := by
  exact ⟨hS, fun C hC hsize => unique_maximum_clique G S h C (hnecessary C hC) hsize⟩

end

end MultistateRecovery
