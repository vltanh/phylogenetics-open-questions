module

public import FoldingGap.MultiDefs
public import FoldingGap.Classification

@[expose] public section

noncomputable section
namespace FoldingGap
open Finset
open scoped Classical BigOperators

variable {V S : Type} {N : Graph V S} {u v w : V} {a b : S}

theorem Valid.multi (ok : Valid N) : Multi N := by
  refine ⟨?_,ok.increases,ok.root_parents,ok.root_children,ok.top_parents,ok.top_branches,
    ok.leaf_injective,ok.leaf_parents,ok.leaf_children,ok.degrees⟩
  intro u v
  by_cases h : Arc N u v
  · rw [List.count_eq_one_of_mem (ok.children_nodup u) h,
      List.count_eq_one_of_mem (ok.parents_nodup v) ((ok.adjacency _ _).mp h)]
  · rw [List.count_eq_zero_of_not_mem h,
      List.count_eq_zero_of_not_mem (mt (ok.adjacency _ _).mpr h)]

namespace Multi

theorem adjacency (ok : Multi N) (u v : V) : Arc N u v ↔ u ∈ N.parents v := by
  rw [Arc,← List.count_pos_iff,ok.multiplicity,List.count_pos_iff]

theorem positive_indegree (ok : Multi N) (n : v ≠ N.root) : 1 ≤ (N.parents v).length := by
  rcases ok.degrees v with h|⟨s,rfl⟩|h|h
  · exact (n h).elim
  · exact (ok.leaf_parents s).ge
  · exact h.1.ge
  · exact le_trans (by decide) h.1

theorem no_parent (ok : Multi N) (v : V) : ¬Arc N v N.root :=
  by simp [ok.adjacency,ok.root_parents]

theorem has_parent (ok : Multi N) (ne : v ≠ N.root) : ∃ u, Arc N u v := by
  simp_rw [ok.adjacency]
  apply List.exists_mem_of_ne_nil
  intro no
  have := ok.positive_indegree ne
  rw [no] at this
  contradiction

theorem from_root (ok : Multi N) (v : V) : Reach N N.root v := by
  by_cases h : v = N.root
  · rw [h]
  obtain ⟨u,e⟩ := ok.has_parent h
  exact (ok.from_root u).tail e
termination_by N.rank v
decreasing_by exact ok.increases _ _ e

theorem simple [Fintype V] (ok : Multi N) (zero : hybrids N = 0) : Valid N := by
  have low (v : V) : (N.parents v).length ≤ 1 := by
    by_contra h
    have q : 1 ≤ hybrids N :=
      card_pos.mpr ⟨v,mem_filter.mpr ⟨mem_univ _,show 2 ≤ (N.parents v).length by omega⟩⟩
    omega
  refine ⟨?_,?_,ok.adjacency,ok.increases,ok.root_parents,ok.root_children,ok.top_parents,
    ok.top_branches,ok.leaf_injective,ok.leaf_parents,ok.leaf_children,ok.degrees⟩
  · exact fun v => List.nodup_iff_count_le_one.mpr fun _ => List.count_le_length.trans (low v)
  · intro v
    refine List.nodup_iff_count_le_one.mpr (fun u => ?_)
    rw [ok.multiplicity]
    exact List.count_le_length.trans (low u)

theorem ordered (ok : Multi N) (p : Reach N u v) : N.rank u ≤ N.rank v := by
  induction p with
  | refl => exact le_rfl
  | tail _ h ih => exact ih.trans (ok.increases _ _ h).le

theorem before (ok : Multi N) (p : Reach N u v) (d : u ≠ v) : N.rank u < N.rank v := by
  cases p with
  | refl => exact (d rfl).elim
  | tail q e => exact (ok.ordered q).trans_lt (ok.increases _ _ e)

theorem diversion (_ok : Multi N) (p : Arc N u v) (q : Arc N u w) (ne : v ≠ w) :
    TreePoint N u := by
  by_contra h
  unfold TreePoint at h
  exact ne (mem_eq_of_length_le_one (by omega) p q)

theorem internal_below (ok : Multi N) (p : Reach N u (N.leaf a))
    (q : Reach N u (N.leaf b)) (ne : a ≠ b) : ∃ z, TreePoint N z ∧ Reach N u z := by
  induction p using Relation.ReflTransGen.head_induction_on with
  | refl =>
    rcases q.cases_head with eq|⟨v,e,_⟩
    · exact (ne (ok.leaf_injective eq)).elim
    · simp [Arc,ok.leaf_children] at e
  | @head x y e _ ih =>
    rcases q.cases_head with eq|⟨z,h,r⟩
    · rw [eq] at e; simp [Arc,ok.leaf_children] at e
    · by_cases same : y = z
      · subst z
        obtain ⟨d,t,s⟩ := ih r
        exact ⟨d,t,s.head e⟩
      · exact ⟨x,ok.diversion e h same,.refl⟩



end Multi

end FoldingGap
