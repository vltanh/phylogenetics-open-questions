module

public import FoldingGap.OutputDefs
public import FoldingGap.Facts

@[expose] public section

noncomputable section
namespace FoldingGap
open Finset
open scoped Classical BigOperators

namespace Valid

variable {V S : Type} {N : Graph V S} {u v w : V} {a b : S}

theorem root_not_leaf (ok : Valid N) (a : S) : N.root ≠ N.leaf a := by
  intro e
  have h := ok.leaf_parents a
  rw [← e,ok.root_parents] at h
  contradiction

theorem root_not_tree (ok : Valid N) : ¬TreePoint N N.root := by
  simp [TreePoint,ok.root_children]

theorem root_not_hybrid (ok : Valid N) : ¬Hybrid N N.root := by
  simp [Hybrid,ok.root_parents]

theorem leaf_not_tree (ok : Valid N) (a : S) : ¬TreePoint N (N.leaf a) := by
  simp [TreePoint,ok.leaf_children]

theorem leaf_not_hybrid (ok : Valid N) (a : S) : ¬Hybrid N (N.leaf a) := by
  simp [Hybrid,ok.leaf_parents]

theorem branch_parent (ok : Valid N) (p : TreePoint N v) : (N.parents v).length = 1 := by
  rcases ok.degrees v with rfl|⟨a,rfl⟩|h|h
  · exact (ok.root_not_tree p).elim
  · exact (ok.leaf_not_tree a p).elim
  · exact h.1
  · unfold TreePoint at p
    omega

theorem hybrid_child (ok : Valid N) (p : Hybrid N v) : (N.children v).length = 1 := by
  rcases ok.degrees v with rfl|⟨a,rfl⟩|h|h
  · exact (ok.root_not_hybrid p).elim
  · exact (ok.leaf_not_hybrid a p).elim
  · unfold Hybrid at p
    omega
  · exact h.2

theorem separate (ok : Valid N) (p : TreePoint N v) : ¬ Hybrid N v :=
  by simp [Hybrid,ok.branch_parent p]

theorem kind (ok : Valid N) (v : V) :
    v = N.root ∨ (∃ a, v = N.leaf a) ∨ TreePoint N v ∨ Hybrid N v := by
  rcases ok.degrees v with h|h|h|h
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h.2))
  · exact .inr (.inr (.inr h.1))

theorem no_parent (ok : Valid N) (v : V) : ¬Arc N v N.root :=
  by simp [ok.adjacency,ok.root_parents]

theorem root_to (ok : Valid N) {v : V} : Arc N N.root v ↔ v = N.top :=
  by simp [Arc,ok.root_children]

theorem top_from (ok : Valid N) {v : V} : Arc N v N.top ↔ v = N.root :=
  by simp [ok.adjacency,ok.top_parents]

theorem has_parent (ok : Valid N) (ne : v ≠ N.root) : ∃ u, Arc N u v := by
  simp_rw [ok.adjacency]
  apply List.exists_mem_of_ne_nil
  intro no
  rcases ok.degrees v with h|⟨s,rfl⟩|h|h
  · contradiction
  · have := ok.leaf_parents s
    rw [no] at this
    contradiction
  · simp [no] at h
  · simp [no] at h

theorem from_root (ok : Valid N) (v : V) : Reach N N.root v := by
  by_cases h : v = N.root
  · rw [h]
  obtain ⟨u,e⟩ := ok.has_parent h
  exact (ok.from_root u).tail e
termination_by N.rank v
decreasing_by exact ok.increases _ _ e

theorem from_top (ok : Valid N) (ne : v ≠ N.root) : Reach N N.top v := by
  rcases (ok.from_root v).cases_head with h|⟨u,e,p⟩
  · exact (ne h.symm).elim
  rwa [← ok.root_to.mp e]

theorem two_children (ok : Valid N) (p : TreePoint N u) :
    ∃ v w, Arc N u v ∧ Arc N u w ∧ v ≠ w := by
  have high : 1 < (N.children u).toFinset.card := by
    rw [List.toFinset_card_of_nodup (ok.children_nodup _)]
    exact p
  obtain ⟨v,h,w,g,ne⟩ := one_lt_card.mp high
  exact ⟨v,w,List.mem_toFinset.mp h,List.mem_toFinset.mp g,ne⟩

theorem two_parents (ok : Valid N) (p : Hybrid N u) :
    ∃ v w, Arc N v u ∧ Arc N w u ∧ v ≠ w := by
  have high : 1 < (N.parents u).toFinset.card := by
    rw [List.toFinset_card_of_nodup (ok.parents_nodup _)]
    exact p
  obtain ⟨v,h,w,g,ne⟩ := one_lt_card.mp high
  exact ⟨v,w,(ok.adjacency _ _).mpr (List.mem_toFinset.mp h),
    (ok.adjacency _ _).mpr (List.mem_toFinset.mp g),ne⟩

theorem sire_arc (ok : Valid N) : Arc N (sire N a) (N.leaf a) := by
  obtain ⟨p,e⟩ := List.length_eq_one_iff.mp (ok.leaf_parents a)
  simp [ok.adjacency,sire,e]

theorem sire_unique (ok : Valid N) (e : Arc N v (N.leaf a)) : v = sire N a :=
  mem_eq_of_length_le_one (ok.leaf_parents a).le ((ok.adjacency _ _).mp e)
    ((ok.adjacency _ _).mp ok.sire_arc)

theorem hybrid_socket (ok : Valid N) (a : S) : socket N a ≠ N.leaf a ↔ Hybrid N (sire N a) := by
  unfold socket
  split
  · rename_i h
    exact iff_of_true (fun eq => ok.leaf_not_hybrid a (eq ▸ h)) h
  · simp_all

theorem socket_path (ok : Valid N) (a : S) : Reach N (socket N a) (N.leaf a) := by
  unfold socket
  split
  · exact .single ok.sire_arc
  · exact .refl

theorem socket_not_tree (ok : Valid N) (a : S) : ¬TreePoint N (socket N a) := by
  unfold socket
  split
  · rename_i h
    exact fun p => ok.separate p h
  · exact ok.leaf_not_tree _

theorem socket_inj (ok : Valid N) : Function.Injective (socket N) := by
  intro a b h
  unfold socket at h
  split_ifs at h with p q q
  · have f := ok.sire_arc (a := a)
    have g := ok.sire_arc (a := b)
    rw [← h] at g
    exact ok.leaf_injective (mem_eq_of_length_le_one (ok.hybrid_child p).le f g)
  · exact (ok.leaf_not_hybrid b (h ▸ p)).elim
  · exact (ok.leaf_not_hybrid a (h.symm ▸ q)).elim
  · exact ok.leaf_injective h

theorem terminal_slot (ok : Valid N) (term : Terminal N) (h : Hybrid N v) :
    ∃ a, v = socket N a ∧ N.children v = [N.leaf a] := by
  obtain ⟨s,edge⟩ := term v h
  have eq : v = sire N s := ok.sire_unique (by simp [Arc,edge])
  subst v
  exact ⟨s,by simp [socket,h],edge⟩

theorem above_internal (ok : Valid N) (term : Terminal N) (e : Arc N u v)
    (live : ∀ a, v ≠ N.leaf a) (ne : v ≠ N.top) : TreePoint N u := by
  rcases ok.kind u with rfl|⟨a,rfl⟩|h|h
  · exact (ne (ok.root_to.mp e)).elim
  · simp [Arc,ok.leaf_children] at e
  · exact h
  · obtain ⟨b,eq⟩ := term u h
    exact (live b (by simpa [Arc,eq] using e)).elim

end Valid

end FoldingGap
