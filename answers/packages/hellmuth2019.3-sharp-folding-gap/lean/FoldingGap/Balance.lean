module

public import FoldingGap.Multigraph

@[expose] public section

noncomputable section
namespace FoldingGap
open Finset
open scoped Classical BigOperators

namespace Valid

variable {V S : Type} {N : Graph V S} {u v w : V} {a b : S}

variable [Fintype V]

theorem root_indicator (N : Graph V S) :
    ∑ v, (if v = N.root then 1 else 0 : ℕ) = 1 := by simp

theorem counted_arcs (ok : Multi N) :
    arcCount N + 1 = Fintype.card V + excess N := by
  have eq : ∀ v, (N.parents v).length + (if v = N.root then 1 else 0) =
      1 + ((N.parents v).length - 1) := by
    intro v
    split
    · rename_i h; rw [h,ok.root_parents]; rfl
    · rename_i h
      have := ok.positive_indegree h
      omega
  have h := sum_congr (s₁ := univ) rfl (fun i _ => eq i)
  simpa only [arcCount,excess,sum_add_distrib,root_indicator,sum_const,card_univ,smul_eq_mul,mul_one] using h

theorem total_arcs (ok : Valid N) :
    arcCount N + 1 = Fintype.card V + excess N := counted_arcs ok.multi

theorem mass (N : Graph V S) : hybrids N ≤ excess N := by
  rw [hybrids,card_filter]
  exact sum_le_sum fun v _ => by split <;> unfold Hybrid at * <;> omega

theorem some_tree (ok : Valid N) : 1 ≤ trees N :=
  card_pos.mpr ⟨N.top,mem_filter.mpr ⟨mem_univ _,ok.top_branches⟩⟩

theorem exists_hybrid (N : Graph V S) : 1 ≤ hybrids N ↔ ∃ v, Hybrid N v := by
  change 0 < (univ.filter (Hybrid N)).card ↔ _
  simp [card_pos,Finset.Nonempty]

theorem first_hybrid (ok : Valid N) (pos : 1 ≤ hybrids N) :
    ∃ p q j, p ≠ q ∧ TreePoint N p ∧ TreePoint N q ∧ Hybrid N j ∧ Arc N p j ∧ Arc N q j ∧
      ∀ u, Hybrid N u → N.rank j ≤ N.rank u := by
  obtain ⟨j,hj,first⟩ := exists_min_image (univ.filter (Hybrid N)) N.rank (card_pos.mp pos)
  have jh := (mem_filter.mp hj).2
  have branch (p : V) (e : Arc N p j) : TreePoint N p := by
    rcases ok.kind p with rfl|⟨a,rfl⟩|t|h
    · have eq := ok.root_to.mp e
      exact (ok.separate ok.top_branches (eq ▸ jh)).elim
    · simp [Arc,ok.leaf_children] at e
    · exact t
    · exact (not_lt_of_ge (first p (mem_filter.mpr ⟨mem_univ _,h⟩))
        (ok.increases p j e)).elim
  obtain ⟨p,q,x,y,ne⟩ := ok.two_parents jh
  exact ⟨p,q,j,ne,branch p x,branch q y,jh,x,y,fun u h => first u (mem_filter.mpr ⟨mem_univ _,h⟩)⟩

theorem tree_pair (ok : Valid N) (pos : 1 ≤ hybrids N) : 2 ≤ trees N := by
  obtain ⟨p,q,_,d,x,y,_⟩ := ok.first_hybrid pos
  exact one_lt_card.mpr ⟨p,mem_filter.mpr ⟨mem_univ _,x⟩,
    q,mem_filter.mpr ⟨mem_univ _,y⟩,d⟩

theorem upper_level (N : Graph V S) : level N ≤ hybrids N := by
  apply Finset.sup_le
  intro B h
  exact card_le_card (fun u m => mem_filter.mpr
    ⟨mem_univ u,(mem_filter.mp h).2.1 u m⟩)

theorem has_block (N : Graph V S) (pos : 1 ≤ hybrids N) : 1 ≤ level N := by
  obtain ⟨u,h⟩ := (exists_hybrid N).mp pos
  have B : commonBlock N {u} := by
    simp [commonBlock,h,together,avoiding,Relation.ReflTransGen.refl]
  exact le_trans (card_singleton u).ge
    (le_sup (f := card) (mem_filter.mpr ⟨mem_univ _,B⟩))

variable [Fintype S]

theorem leaf_indicator (ok : Multi N) :
    ∑ v, (if ∃ a, v = N.leaf a then 1 else 0 : ℕ) = Fintype.card S := by
  rw [← card_filter,← card_univ]
  symm
  refine card_bij (fun a _ => N.leaf a) ?_ (fun _ _ _ _ h => ok.leaf_injective h) ?_
  · exact fun a _ => mem_filter.mpr ⟨mem_univ _,a,rfl⟩
  · intro v h
    obtain ⟨a,rfl⟩ := (mem_filter.mp h).2
    exact ⟨a,mem_univ _,rfl⟩

theorem counted_vertices (ok : Multi N) :
    Fintype.card V = 1 + Fintype.card S + trees N + hybrids N := by
  have eq (v : V) : 1 = (if v = N.root then 1 else 0 : ℕ) +
      (if ∃ a, v = N.leaf a then 1 else 0) +
      (if TreePoint N v then 1 else 0) + (if Hybrid N v then 1 else 0) := by
    have root (a : S) : N.root ≠ N.leaf a := by
      intro e
      have h := ok.leaf_parents a
      rw [← e,ok.root_parents] at h
      contradiction
    rcases ok.degrees v with rfl|⟨a,rfl⟩|t|h
    · simp [root,TreePoint,Hybrid,ok.root_children,ok.root_parents]
    · simp [(root a).symm,TreePoint,Hybrid,ok.leaf_children,ok.leaf_parents]
    · have x : v ≠ N.root := by rintro rfl; simp [ok.root_children] at t
      have y (a : S) : v ≠ N.leaf a := by rintro rfl; simp [ok.leaf_children] at t
      simp [x,y,TreePoint,Hybrid,t.1,t.2]
    · have x : v ≠ N.root := by rintro rfl; simp [ok.root_parents] at h
      have y (a : S) : v ≠ N.leaf a := by rintro rfl; simp [ok.leaf_parents] at h
      simp [x,y,TreePoint,Hybrid,h.1,h.2]
  have h := sum_congr (s₁ := univ) rfl (fun i _ => eq i)
  unfold trees hybrids
  rw [card_filter,card_filter]
  simpa only [sum_add_distrib,root_indicator,leaf_indicator ok,sum_const,card_univ,
    smul_eq_mul,mul_one] using h

theorem total_vertices (ok : Valid N) :
    Fintype.card V = 1 + Fintype.card S + trees N + hybrids N := counted_vertices ok.multi

theorem minimum (ok : Valid N) (pos : Bool) (p : pos = true → 1 ≤ hybrids N) :
    floorCost (Fintype.card S) pos ≤ costs N := by
  have v := ok.total_vertices
  have e := ok.total_arcs
  have t := ok.some_tree
  have q := mass N
  cases pos
  · change 0 ≤ _ ∧ 0 ≤ _ ∧ 1 ≤ _ ∧ _ + 2 ≤ _ ∧ _ + 1 ≤ _ ∧ 0 ≤ _
    dsimp [costs,floorCost]
    omega
  · have j := p rfl
    have r := ok.tree_pair j
    have l := has_block N j
    change 1 ≤ _ ∧ 1 ≤ _ ∧ 2 ≤ _ ∧ _ + 4 ≤ _ ∧ _ + 4 ≤ _ ∧ 1 ≤ _
    dsimp [costs,floorCost]
    omega


end Valid

end FoldingGap
