module

public import FoldingGap.Classification
public import FoldingGap.Support

@[expose] public section

noncomputable section
namespace FoldingGap
open Finset
open scoped Classical BigOperators

namespace Valid

variable {V S : Type} {N : Graph V S} {u v w : V} {a b : S}

theorem socket_parent (ok : Valid N) (term : Terminal N) (e : Arc N u (socket N a)) :
    TreePoint N u := by
  have ne : socket N a ≠ N.top := fun h => ok.socket_not_tree a (h.symm ▸ ok.top_branches)
  unfold socket at e ne
  split at e
  · rename_i h
    exact ok.above_internal term e (fun b eq => ok.leaf_not_hybrid b (eq ▸ h))
      (fun h' => ok.socket_not_tree a (by rw [socket,ite_eq_left h,h'];exact ok.top_branches))
  · rename_i h
    rw [ite_eq_right h] at ne
    rcases ok.kind u with rfl|⟨b,rfl⟩|g|g
    · exact (ne (ok.root_to.mp e)).elim
    · simp [Arc,ok.leaf_children] at e
    · exact g
    · exact (h (ok.sire_unique e ▸ g)).elim

theorem slot_from_leaf (ok : Valid N) (uLive : TreePoint N u)
    (e : Arc N u (N.leaf a)) : socket N a = N.leaf a := by
  rw [socket,← ok.sire_unique e,ite_eq_right (ok.separate uLive)]

theorem below_slot (ok : Valid N) (p : Reach N (socket N a) (N.leaf b)) : b = a := by
  have tip (x y : S) (q : Reach N (N.leaf x) (N.leaf y)) : y = x := by
    rcases q.cases_head with eq|⟨w,e,_⟩
    · exact (ok.leaf_injective eq).symm
    · simp [Arc,ok.leaf_children] at e
  unfold socket at p
  split at p
  · rename_i h
    rcases p.cases_head with eq|⟨w,e,q⟩
    · exact (ok.leaf_not_hybrid b (eq ▸ h)).elim
    have same : w = N.leaf a :=
      mem_eq_of_length_le_one (ok.hybrid_child h).le e ok.sire_arc
    subst w
    exact tip _ _ q
  · exact tip _ _ p

theorem classify_child (ok : Valid N) (term : Terminal N) (p : TreePoint N u)
    (e : Arc N u v) : TreePoint N v ∨ ∃ a, v = socket N a := by
  rcases ok.kind v with rfl|⟨s,rfl⟩|h|h
  · exact (ok.no_parent _ e).elim
  · exact .inr ⟨s,(ok.slot_from_leaf p e).symm⟩
  · exact .inl h
  · obtain ⟨s,eq,_⟩ := ok.terminal_slot term h
    exact .inr ⟨s,eq⟩

variable [Fintype V]

theorem two_colors (ok : Valid N) (term : Terminal N) (v : V) (p : TreePoint N v) :
    ∃ a b, Reach N v (N.leaf a) ∧ Reach N v (N.leaf b) ∧ a ≠ b := by
  by_cases has : ∃ u, Arc N v u ∧ TreePoint N u
  · obtain ⟨u,e,t⟩ := has
    obtain ⟨a,b,l,r,ne⟩ := ok.two_colors term u t
    exact ⟨a,b,l.head e,r.head e,ne⟩
  obtain ⟨u,w,e,f,ne⟩ := ok.two_children p
  have endpoint (x) (g : Arc N v x) : ∃ a, x = socket N a :=
    (ok.classify_child term p g).resolve_left (fun live => has ⟨x,g,live⟩)
  obtain ⟨a,rfl⟩ := endpoint u e
  obtain ⟨b,rfl⟩ := endpoint w f
  exact ⟨a,b,(ok.socket_path a).head e,(ok.socket_path b).head f,fun eq => ne (congrArg _ eq)⟩
termination_by univ.sup N.rank - N.rank v
decreasing_by
  have le := le_sup (f := N.rank) (mem_univ u)
  have := ok.increases _ _ e
  omega

variable [Fintype S]

theorem color_live (ok : Valid N) (term : Terminal N) (i : Trunk N) :
    ok.openTree.Mixed i := by
  obtain ⟨a,b,h,g,ne⟩ := ok.two_colors term _ i.property
  exact one_lt_card.mpr ⟨a,mem_filter.mpr ⟨mem_univ _,h⟩,b,mem_filter.mpr ⟨mem_univ _,g⟩,ne⟩

theorem branch_iff (ok : Valid N) {i j : Trunk N} :
    j ∈ ok.openTree.branch i ↔ Arc N i j := by
  simp [openTree]

theorem bud_iff (ok : Valid N) {i : Trunk N} :
    a ∈ ok.openTree.buds i ↔ Arc N i (socket N a) := by
  simp [openTree]

theorem port_iff (ok : Valid N) (term : Terminal N) {i : Trunk N} :
    ok.openTree.port i a ↔ Arc N i (socket N a) := by
  constructor
  · rintro (h|⟨j,_,eq⟩)
    · exact ok.bud_iff.mp h
    · exact (Gene.single_pure eq (ok.color_live term _)).elim
  · exact fun e => .inl (ok.bud_iff.mpr e)

theorem open_support (ok : Valid N) (term : Terminal N) (i : Trunk N) (a : S) :
    a ∈ ok.openTree.colors i ↔ a ∈ ok.openTree.buds i ∨
       ∃ j ∈ ok.openTree.branch i, a ∈ ok.openTree.colors j := by
  simp only [openTree,crown,mem_filter,mem_univ,true_and,mem_toList]
  constructor
  · intro p
    rcases p.cases_head with eq|⟨v,e,q⟩
    · exact (ok.leaf_not_tree a (eq ▸ i.property)).elim
    rcases ok.classify_child term i.property e with h|⟨b,rfl⟩
    · exact .inr ⟨⟨v,h⟩,e,q⟩
    · rw [ok.below_slot q]
      exact .inl e
  · rintro (e|⟨_,e,q⟩)
    · exact (ok.socket_path a).head e
    · exact q.head e

theorem open_branch (ok : Valid N) (term : Terminal N) (i : Trunk N) :
    (N.children i).length = ok.openTree.degree i := by
  have eq : (N.children i).toFinset =
      (ok.openTree.branch i).image Subtype.val ∪ (ok.openTree.buds i).toFinset.image (socket N) := by
    ext v
    rw [List.mem_toFinset,mem_union,mem_image,mem_image]
    constructor
    · intro e
      rcases ok.classify_child term i.property e with t|⟨s,rfl⟩
      · exact .inl ⟨⟨v,t⟩,ok.branch_iff.mpr e,rfl⟩
      · exact .inr ⟨s,List.mem_toFinset.mpr (ok.bud_iff.mpr e),rfl⟩
    · rintro (⟨u,h,rfl⟩|⟨a,h,rfl⟩)
      · exact ok.branch_iff.mp h
      · exact ok.bud_iff.mp (List.mem_toFinset.mp h)
  have sep : Disjoint ((ok.openTree.branch i).image Subtype.val)
      ((ok.openTree.buds i).toFinset.image (socket N)) := by
    refine disjoint_left.mpr ?_
    intro v p q
    obtain ⟨j,_,rfl⟩ := mem_image.mp p
    obtain ⟨a,_,e⟩ := mem_image.mp q
    exact ok.socket_not_tree a (e.symm ▸ j.property)
  rw [← List.toFinset_card_of_nodup (ok.children_nodup i),eq,card_union_of_disjoint sep,
    card_image_of_injective _ Subtype.val_injective,card_image_of_injective _ ok.socket_inj]
  simp [Gene.degree,openTree]

end Valid

end FoldingGap
