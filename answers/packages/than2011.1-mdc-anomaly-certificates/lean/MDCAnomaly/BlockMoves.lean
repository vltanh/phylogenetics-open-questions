module

public import MDCAnomaly.Substitution
public import MDCAnomaly.ChangesClade

@[expose] public section
namespace MDCAnomaly
open MDCAnomaly.Tree

theorem expanded_taxa (K g : Tree) (hg : good g) :
    taxa (substBlock K g) = taxa (fork core K) := by
  rw [show fork core K = substBlock K reference from rfl]
  ext i
  simp only [substitution_membership, hg.2]

private theorem internal_gap (K u g : Tree) (hk : block K) (hg : good g)
    (hu : u ∈ nniMoves K) :
    dcCost (substBlock K g) (fork core K) + 1 ≤ dcCost (substBlock K g) (fork core u) := by
  have hG := substitution_valid K g hk hg.1 hg.2.subset
  have hK := block_occurs K g (by rw [hg.2]; simp [reference, taxa])
  obtain ⟨ht, a, b, ha, hb, hc⟩ := nni_crosses K u hk.1 hu
  have hh : taxa b ⊆ taxa (substBlock K g) := by
    rw [expanded_taxa K g hg, taxa]
    exact Finset.Subset.trans ((part_taxa b u hb).trans ht.subset) Finset.subset_union_right
  have e := cost_part_lower b u _ hb
    (crossing_cost a b _ (part_trans _ _ _ ha hK) hh hc)
  rw [dc_fork, dc_fork _ core u, part_cost K _ hK hG,
    pieces_full _ _ (expanded_taxa K g hg).subset]
  omega

private theorem boundary_gap (K x y g : Tree) (hk : block K) (hg : good g)
    (ht : taxa K = taxa (fork x y)) (hc : crosses K (fork core x)) :
    dcCost (substBlock K g) (fork core K) + 1 ≤
      dcCost (substBlock K g) (fork (fork core x) y) := by
  have hG := substitution_valid K g hk hg.1 hg.2.subset
  have hK := block_occurs K g (by rw [hg.2]; simp [reference, taxa])
  have hh : taxa (fork core x) ⊆ taxa (substBlock K g) := by
    rw [expanded_taxa K g hg, taxa, taxa, ht, taxa]
    exact Finset.union_subset_union (Finset.Subset.refl _) Finset.subset_union_left
  obtain ⟨⟨i, hi, hi'⟩, ⟨j, hj, hj'⟩, ⟨k, hk', hk0⟩⟩ := hc
  have e := crossing_two K _ _ hK i j k hi hi' hj hj' hk0 hk' (hh hk')
  rw [dc_fork, dc_fork _ (fork core x) y, dc_fork _ core x, part_cost K _ hK hG,
    pieces_full _ _ (expanded_taxa K g hg).subset]
  omega

theorem expanded_move (K u : Tree) (hk : block K) (hu : u ∈ nniMoves (fork core K)) :
    (∃ t ∈ nniMoves reference, u = substBlock K t) ∨
      (∀ g, good g → dcCost (substBlock K g) (fork core K) + 1 ≤ dcCost (substBlock K g) u) := by
  rw [nniMoves.eq_def] at hu
  simp only [List.mem_append, List.mem_map] at hu
  rcases hu with ((⟨x,hx,rfl⟩ | ⟨x,hx,rfl⟩) | hl) | hr
  · left
    simp only [core, nniMoves, List.map_nil, List.append_nil, List.nil_append,
      List.cons_append, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;>
      simp only [reference, nniMoves, List.map_cons, List.map_nil, List.append_nil,
        List.nil_append, List.cons_append, List.mem_cons, List.not_mem_nil, or_false,
        exists_eq_or_imp, substBlock] <;> simp [substBlock]
  · exact Or.inr (fun g hg => internal_gap K x g hk hg hx)
  · left
    simp only [core, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl <;>
      simp only [reference, nniMoves, List.map_cons, List.map_nil, List.append_nil,
        List.nil_append, List.cons_append, List.mem_cons, List.not_mem_nil, or_false,
        exists_eq_or_imp, substBlock] <;> simp [substBlock]
  · cases K with
    | leaf _ => simp at hr
    | fork x y =>
      have hv : valid core := by simp only [core, valid, taxa]; decide +kernel
      obtain ⟨hc, hd⟩ := rotation_crosses x y core ⟨hk.1, hv, hk.2⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      right
      rcases hr with rfl | rfl
      · intro g hg
        apply boundary_gap _ _ _ _ hk hg rfl
        unfold crosses at *
        rwa [show taxa (fork core x) = taxa (fork x core) by rw [taxa, taxa, Finset.union_comm]]
      · intro g hg
        apply boundary_gap _ _ _ _ hk hg (by rw [taxa, taxa, Finset.union_comm])
        unfold crosses at *
        rwa [show taxa (fork core y) = taxa (fork y core) by rw [taxa, taxa, Finset.union_comm]]

end MDCAnomaly
