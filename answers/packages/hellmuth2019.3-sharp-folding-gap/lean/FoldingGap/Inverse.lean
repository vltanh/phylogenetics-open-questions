module

public import FoldingGap.Spread
public import FoldingGap.Network

@[expose] public section

noncomputable section
namespace FoldingGap
open Finset
open scoped Classical BigOperators

namespace Valid

variable {V S : Type} {N : Graph V S} {u v w : V} {a b : S}

variable [Fintype V] [Fintype S]

theorem open_good (ok : Valid N) (term : Terminal N) : ok.openTree.Good := by
  have top : ok.openTree.colors ok.openTree.root = univ := by
    ext a
    have p := ok.from_top (ok.root_not_leaf a).symm
    simp [openTree,crown,p]
  constructor
  · have h := ok.color_live term ok.openTree.root
    simpa only [Gene.Mixed,top,card_univ] using h
  · exact top
  · intro i e
    have eq : i.val = N.root := ok.top_from.mp (ok.branch_iff.mp e)
    exact ok.root_not_tree (eq ▸ i.property)
  · intro j ne
    have notRoot : j.val ≠ N.root := fun eq => ok.root_not_tree (eq ▸ j.property)
    obtain ⟨v,e⟩ := ok.has_parent notRoot
    have t := ok.above_internal term e (fun b eq => ok.leaf_not_tree b (eq ▸ j.property))
      (fun eq => ne (Subtype.ext eq))
    refine ⟨⟨v,t⟩,ok.branch_iff.mpr e,?_⟩
    intro k h
    exact Subtype.ext (mem_eq_of_length_le_one (ok.branch_parent j.property).le
      ((ok.adjacency _ _).mp (ok.branch_iff.mp h)) ((ok.adjacency _ _).mp e))
  · exact fun _ _ e => ok.increases _ _ (ok.branch_iff.mp e)
  · intro i
    rw [← ok.open_branch term]
    exact i.property
  · intro i
    exact card_pos.mp (Nat.lt_of_lt_of_le (by decide : 0 < 2) (ok.color_live term i))
  · exact ok.open_support term

theorem open_sites (ok : Valid N) (term : Terminal N) (a : S) :
    ok.openTree.d a = (N.parents (socket N a)).length := by
  rw [← actual_indegree ok]
  refine card_bij (fun i _ => i.val.val) ?_ (fun _ _ _ _ eq => Subtype.ext (Subtype.ext eq)) ?_
  · intro i h
    exact mem_filter.mpr ⟨mem_univ _,(ok.port_iff term).mp (mem_filter.mp h).2⟩
  · intro u h
    have e := (mem_filter.mp h).2
    let v : Trunk N := ⟨u,ok.socket_parent term e⟩
    exact ⟨⟨v,ok.color_live term v⟩,mem_filter.mpr ⟨mem_univ _,(ok.port_iff term).mpr e⟩,rfl⟩

theorem open_gate (ok : Valid N) (term : Terminal N) (a : S) :
    2 ≤ ok.openTree.d a ↔ Hybrid N (sire N a) := by
  rw [ok.open_sites term]
  unfold socket
  split
  · rename_i h; exact iff_of_true h h
  · rename_i h; simp [h,ok.leaf_parents]

def readback (ok : Valid N) : ok.openTree.Code → V
  | .plant => N.root
  | .node i => i.val.val
  | .joint s => sire N s.val
  | .tip a => N.leaf a

theorem readback_gate (ok : Valid N) (term : Terminal N) (a : S) :
    ok.readback (ok.openTree.gate a) = socket N a := by
  rw [Gene.gate,socket]
  by_cases h : 2 ≤ ok.openTree.d a
  · rw [dite_eq_left h,ite_eq_left ((ok.open_gate term a).mp h)]
    rfl
  · rw [dite_eq_right h,ite_eq_right (mt (ok.open_gate term a).mpr h)]
    rfl

theorem reaches_all (ok : Valid N) (term : Terminal N) : Function.Surjective ok.readback := by
  intro v
  rcases ok.kind v with rfl|⟨a,rfl⟩|h|h
  · exact ⟨.plant,rfl⟩
  · exact ⟨.tip a,rfl⟩
  · exact ⟨.node ⟨⟨v,h⟩,ok.color_live term _⟩,rfl⟩
  · obtain ⟨a,rfl,_⟩ := ok.terminal_slot term h
    exact ⟨ok.openTree.gate a,ok.readback_gate term a⟩

theorem readback_inj (ok : Valid N) (term : Terminal N) : Function.Injective ok.readback := by
  have full (a : ok.openTree.Gate) : Hybrid N (sire N a.val) :=
    (ok.open_gate term a).mp a.property
  have slot (a : ok.openTree.Gate) : socket N a.val = sire N a.val := by
    rw [socket,ite_eq_left (full a)]
  have noA (a : ok.openTree.Gate) : N.root ≠ sire N a.val :=
    fun eq => ok.root_not_hybrid (eq.symm ▸ full a)
  have noB (a : ok.openTree.Gate) (s : S) : N.leaf s ≠ sire N a.val :=
    fun eq => ok.leaf_not_hybrid s (eq.symm ▸ full a)
  have noC (i : ok.openTree.Core) (a : ok.openTree.Gate) : i.val.val ≠ sire N a.val :=
    fun eq => ok.separate i.val.property (eq.symm ▸ full a)
  have noD (i : ok.openTree.Core) : N.root ≠ i.val.val :=
    fun eq => ok.root_not_tree (eq.symm ▸ i.val.property)
  have noE (i : ok.openTree.Core) (s : S) : N.leaf s ≠ i.val.val :=
    fun eq => ok.leaf_not_tree s (eq.symm ▸ i.val.property)
  intro x y eq
  cases x <;> cases y <;> simp only [readback] at eq
  all_goals first
    | rfl
    | exact (ok.root_not_leaf _ eq).elim
    | exact (ok.root_not_leaf _ eq.symm).elim
    | exact (noA _ eq).elim | exact (noA _ eq.symm).elim
    | exact (noB _ _ eq).elim | exact (noB _ _ eq.symm).elim
    | exact (noC _ _ eq).elim | exact (noC _ _ eq.symm).elim
    | exact (noD _ eq).elim | exact (noD _ eq.symm).elim
    | exact (noE _ _ eq).elim | exact (noE _ _ eq.symm).elim
    | exact congrArg Gene.Code.tip (ok.leaf_injective eq)
    | exact congrArg Gene.Code.node (Subtype.ext (Subtype.ext eq))
    | exact congrArg Gene.Code.joint (Subtype.ext (ok.socket_inj (by rw [slot,slot,eq])))

end Valid

end FoldingGap
