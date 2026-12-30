module

public import FoldingGap.Shape

@[expose] public section

noncomputable section
namespace FoldingGap
open Finset
open scoped Classical BigOperators

namespace Gene

variable {I S : Type} {T : Gene I S} {i j : I} {a b : S} [Fintype S]

variable [Fintype I]

theorem plant_parents (ok : T.Good) : T.network.parents .plant = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro v
  rw [parent,arc]
  cases v with
  | node i =>
    simp only [next,mem_union,mem_image]
    rintro (⟨_,_,h⟩|⟨a,_,h⟩)
    · cases h
    · unfold gate at h
      split at h <;> cases h
  | plant => simp [next,entry_eq ok]
  | _ => simp [next]

theorem node_parents (ok : T.Good) {p : T.Code} {i : T.Core} :
    p ∈ T.network.parents (.node i) ↔
      (p = .plant ∧ i.val = T.root) ∨ ∃ j : T.Core, p = .node j ∧ i.val ∈ T.branch j := by
  rw [parent]
  cases p with
  | node j => simp [internal]
  | plant => simp [arc,next,entry_eq ok,Subtype.ext_iff]
  | _ => simp [arc,next]

theorem top_parents (ok : T.Good) : T.network.parents T.entry = [.plant] := by
  rw [entry_eq ok]
  have eq : (univ.filter fun x => Code.node (T := T) ⟨T.root,ok.root⟩ ∈ T.next x) = {.plant} := by
    ext p
    rw [mem_filter,mem_singleton,← arc,← parent,node_parents ok]
    simp [ok.noParent]
  simp only [network,eq,toList_singleton]

theorem node_single (ok : T.Good) (i : T.Core) :
    (T.network.parents (.node i)).length = 1 := by
  by_cases same : i.val = T.root
  · have h : T.entry = .node i := (entry_eq ok).trans (congrArg _ (Subtype.ext same.symm))
    rw [← h,top_parents ok]
    rfl
  obtain ⟨p,e,only⟩ := ok.parent i same
  let up : T.Core := ⟨p,ok.up e i.property⟩
  have eq : (univ.filter fun x => Code.node i ∈ T.next x) = {.node up} := by
    ext x
    rw [mem_filter,mem_singleton,← arc,← parent,node_parents ok]
    constructor
    · rintro ⟨_,⟨_,no⟩|⟨j,rfl,h⟩⟩
      · contradiction
      · exact congrArg _ (Subtype.ext (only j h))
    · rintro rfl
      exact ⟨mem_univ _,.inr ⟨up,rfl,e⟩⟩
  simp only [network,length_toList,eq,card_singleton]

theorem end_entry (ok : T.Good) (a : S) (p : T.Code) :
    p ∈ T.network.parents (T.gate a) ↔ ∃ i : T.Core, p = .node i ∧ T.port i a := by
  rw [parent]
  cases p with
  | node i => simp [exposed]
  | plant => simp [arc,next,entry_eq ok,not_node]
  | joint b =>
    rw [arc,next,mem_singleton]
    have no : T.gate a ≠ .tip b.val := by
      unfold gate
      split
      · simp
      · rename_i no
        intro eq
        exact no ((Code.tip.inj eq).symm ▸ b.property)
    simp [no]
  | tip => simp [arc,next]

theorem site_degree (ok : T.Good) (a : S) :
    (T.network.parents (T.gate a)).length = T.d a := by
  have eq : (univ.filter fun x => T.gate a ∈ T.next x) = (T.sites a).image Code.node := by
    ext p
    rw [mem_filter,← arc,← parent,end_entry ok]
    simp [sites,eq_comm,and_comm]
  simp only [network,length_toList,eq,d]
  exact card_image_of_injective _ (fun _ _ h => Code.node.inj h)

theorem joint_degree (ok : T.Good) (a : T.Gate) :
    (T.network.parents (.joint a)).length = T.d a := by
  have eq : T.gate a = .joint a := by simp [gate,a.property]
  rw [← eq,site_degree ok]

theorem tip_single (ok : T.Good) (a : S) :
    (T.network.parents (.tip a)).length = 1 := by
  by_cases many : 2 ≤ T.d a
  · let g : T.Gate := ⟨a,many⟩
    have eq : (univ.filter fun x => Code.tip a ∈ T.next x) = {.joint g} := by
      ext p
      rw [mem_filter,mem_singleton]
      cases p with
      | node i =>
        simp only [next,mem_union,mem_image]
        constructor
        · rintro ⟨_,⟨_,_,e⟩|⟨s,_,e⟩⟩
          · cases e
          · unfold gate at e
            split at e
            · cases e
            · cases e
              contradiction
        · intro e
          cases e
      | joint b => simp [next,g,Subtype.ext_iff,eq_comm]
      | plant => simp [next,entry_eq ok]
      | tip => simp [next]
    simp only [network,length_toList,eq,card_singleton]
  · have e : T.gate a = .tip a := by simp [gate,many]
    rw [← e,site_degree ok]
    have := ok.positive a
    omega

theorem Good.valid (ok : T.Good) : Valid T.network := by
  constructor
  · intro v; exact nodup_toList _
  · intro v; exact nodup_toList _
  · exact fun u v => (T.parent u v).symm
  · exact arc_rank ok
  · exact plant_parents ok
  · simp [network,next]
  · exact top_parents ok
  · change 2 ≤ (T.network.children T.entry).length
    rw [entry_eq ok,live_degree]
    exact ok.degree_live _
  · exact fun _ _ h => Code.tip.inj h
  · exact tip_single ok
  · simp [network,next]
  · intro v
    cases v with
    | plant => exact .inl rfl
    | tip s => exact .inr (.inl ⟨s,rfl⟩)
    | node i =>
      right;right;left
      rw [node_single ok,live_degree]
      exact ⟨rfl,ok.degree_live _⟩
    | joint a =>
      right;right;right
      rw [joint_degree ok]
      exact ⟨a.property,by simp [network,next]⟩

theorem Good.hybrid_iff (ok : T.Good) (v : T.Code) :
    2 ≤ (T.network.parents v).length ↔ ∃ a, v = .joint a := by
  cases v with
  | plant => simp [plant_parents ok]
  | tip => simp [tip_single ok]
  | node => simp [node_single ok]
  | joint a => simp [joint_degree ok,a.property]

theorem Good.terminal (ok : T.Good) : Terminal T.network := by
  intro v h
  obtain ⟨a,rfl⟩ := (ok.hybrid_iff v).mp h
  exact ⟨a.val,by simp [network,next]⟩

end Gene

end FoldingGap
