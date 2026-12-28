module

public import FoldingGap.Classify
public import FoldingGap.Balance

@[expose] public section

noncomputable section
namespace FoldingGap
open Finset
open scoped Classical BigOperators

namespace Gene

variable {I S : Type} {T : Gene I S} {i j : I} {a b : S} [Fintype S]

variable [Fintype I]

theorem Good.tree_iff (ok : T.Good) (v : T.Code) :
    TreePoint T.network v ↔ ∃ i, v = .node i := by
  cases v with
  | node i =>
    have q : TreePoint T.network (.node i) := by
      rw [TreePoint,T.live_degree]; exact ok.degree_live i
    simp [q]
  | joint a => simp [TreePoint,network,next]
  | plant => simp [TreePoint,network,next]
  | tip a => simp [TreePoint,network,next]

theorem Good.count_nodes (ok : T.Good) :
    trees T.network = (univ.filter (T.Mixed)).card := by
  rw [← Fintype.card_subtype,← card_univ]
  symm
  refine card_bij (fun i _ => Code.node i) ?_ (fun _ _ _ _ eq => Code.node.inj eq) ?_
  · exact fun i _ => mem_filter.mpr ⟨mem_univ _,(ok.tree_iff _).mpr ⟨i,rfl⟩⟩
  · intro u m
    obtain ⟨i,rfl⟩ := (ok.tree_iff _).mp (mem_filter.mp m).2
    exact ⟨i,mem_univ _,rfl⟩

theorem Good.count_hybrids (ok : T.Good) : hybrids T.network = T.merged.card := by
  rw [merged,← Fintype.card_subtype,← card_univ]
  symm
  refine card_bij (fun i _ => Code.joint i) ?_ (fun _ _ _ _ eq => Code.joint.inj eq) ?_
  · exact fun a _ => mem_filter.mpr ⟨mem_univ _,(ok.hybrid_iff _).mpr ⟨a,rfl⟩⟩
  · intro u m
    obtain ⟨i,rfl⟩ := (ok.hybrid_iff _).mp (mem_filter.mp m).2
    exact ⟨i,mem_univ _,rfl⟩

theorem Good.count_excess (ok : T.Good) : excess T.network + Fintype.card S = T.incidence := by
  have eq : excess T.network = ∑ a, (T.d a - 1) := by
    have drop : excess T.network =
        ∑ v ∈ univ.filter (Hybrid T.network), ((T.network.parents v).length - 1) := by
      symm
      exact sum_subset (filter_subset _ _) (by
        intro v hv h
        simp [mem_filter,Hybrid] at h
        omega)
    have skip : ∑ a ∈ T.merged, (T.d a - 1) = ∑ a, (T.d a - 1) := by
      exact sum_subset (filter_subset _ _) (by
        intro v hv h
        simp [merged] at h
        omega)
    rw [drop,← skip]
    symm
    refine sum_bij (fun a _ => T.gate a) ?_ ?_ ?_ ?_
    · intro a h
      rw [mem_filter,Hybrid,site_degree ok]
      exact mem_filter.mp h |>.imp_left fun _ => mem_univ _
    · exact fun _ _ _ _ eq => T.gate_injective eq
    · intro u h
      obtain ⟨a,rfl⟩ := (ok.hybrid_iff _).mp (mem_filter.mp h).2
      exact ⟨a,mem_filter.mpr ⟨mem_univ _,a.property⟩,by rw [gate,dite_eq_left a.property]⟩
    · intro a _
      rw [site_degree ok]
  have one : Fintype.card S = ∑ _ : S, (1 : ℕ) := by simp
  rw [eq,one,← sum_add_distrib,incidence]
  apply sum_congr rfl
  intro a _
  exact Nat.sub_add_cancel (ok.positive a)

theorem Good.bounds (ok : T.Good) : costs T.network ≤ ceilingCost (Fintype.card S) T.genes := by
  have v := ok.valid.total_vertices
  have e := ok.valid.total_arcs
  have l := Valid.upper_level T.network
  have ht := Valid.mass T.network
  have h : hybrids T.network ≤ Fintype.card S := by
    rw [ok.count_hybrids]
    exact card_le_univ _
  have t : trees T.network ≤ Fintype.card I := by
    rw [ok.count_nodes]
    exact card_le_univ _
  have d := ok.bound_incidence
  have p := ok.count_excess
  have q := ok.size
  change _ ≤ _ ∧ _ ≤ _ ∧ _ ≤ _ ∧ _ ≤ _ ∧ _ ≤ _ ∧ _ ≤ _
  dsimp [costs,ceilingCost]
  omega


end Gene

end FoldingGap
