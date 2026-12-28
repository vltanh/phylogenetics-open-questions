module

public import FoldingGap.Support

@[expose] public section

noncomputable section
namespace FoldingGap
open Finset
open scoped Classical BigOperators

namespace Gene

variable {I S : Type} {T : Gene I S} {i j : I} {a b : S} [Fintype S]

variable [Fintype I]

theorem Good.degree_live (ok : T.Good) (i : T.Core) :
    2 ≤ (T.inside i).card + (T.ports i).card := by
  have mixed := i.property
  by_cases out : (T.ports i).Nonempty
  · by_cases kept : (T.inside i).Nonempty
    · exact Nat.add_le_add (card_pos.mpr kept) (card_pos.mpr out)
    have sub : T.colors i ⊆ T.ports i := by
      intro a h
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      rcases (ok.support _ _).mp h with p|⟨j,e,q⟩
      · exact .inl p
      have no : ¬T.Mixed j := fun m => kept ⟨⟨j,m⟩,mem_filter.mpr ⟨mem_univ _,e⟩⟩
      obtain ⟨b,eq⟩ := ok.single no
      rw [eq,mem_singleton] at q
      exact .inr ⟨j,e,q ▸ eq⟩
    exact mixed.trans ((card_le_card sub).trans (Nat.le_add_left _ _))
  · have nil : T.buds i = [] := by
      by_contra no
      obtain ⟨a,ha⟩ := List.exists_mem_of_ne_nil _ no
      exact out ⟨a,mem_filter.mpr ⟨mem_univ _,.inl ha⟩⟩
    have all : ∀ j ∈ T.branch i, T.Mixed j := by
      intro j e
      by_contra no
      obtain ⟨b,h⟩ := ok.single no
      exact out ⟨b,mem_filter.mpr ⟨mem_univ _,.inr ⟨j,e,h⟩⟩⟩
    have inj : (T.branch i).card ≤ (T.inside i).card := by
      refine card_le_card_of_injOn ?_ ?_ ?_
      · exact fun j => if h : T.Mixed j then ⟨j,h⟩ else i
      · intro j e
        simpa [inside,all j e] using (show j ∈ T.branch i from e)
      · intro j e k f eq
        simpa [all j e,all k f] using eq
    have base := ok.branching i
    rw [degree,nil,List.length_nil,Nat.add_zero] at base
    exact base.trans (inj.trans (Nat.le_add_right _ _))

omit [Fintype S] in
theorem gate_injective (T : Gene I S) : Function.Injective T.gate := by
  intro a b h
  unfold gate at h
  split_ifs at h <;> simp_all

omit [Fintype S] in
theorem not_node (T : Gene I S) (a : S) (i : T.Core) : T.gate a ≠ .node i := by
  unfold gate
  split <;> simp

theorem entry_eq (ok : T.Good) : T.entry = .node ⟨T.root,ok.root⟩ := by
  simp [entry,ok.root]

theorem arc (T : Gene I S) (u v : T.Code) : Arc T.network u v ↔ v ∈ T.next u := by
  simp [Arc,network]

theorem parent (T : Gene I S) (u v : T.Code) :
    u ∈ T.network.parents v ↔ Arc T.network u v := by
  rw [arc]
  simp [network]

theorem internal (T : Gene I S) (i j : T.Core) :
    Arc T.network (.node i) (.node j) ↔ j.val ∈ T.branch i := by
  simp [arc,next,inside,not_node]

theorem exposed (T : Gene I S) (i : T.Core) (a : S) :
    Arc T.network (.node i) (T.gate a) ↔ T.port i a := by
  rw [arc,next,mem_union,mem_image,mem_image]
  constructor
  · rintro (⟨j,_,e⟩|⟨b,h,e⟩)
    · exact (not_node T _ _ e.symm).elim
    · rw [← gate_injective T e]
      exact (mem_filter.mp h).2
  · exact fun p => .inr ⟨a,mem_filter.mpr ⟨mem_univ _,p⟩,rfl⟩

theorem terminal_path (T : Gene I S) (a : S) : Reach T.network (T.gate a) (.tip a) := by
  unfold gate
  split
  · exact .single (by simp [arc,next])
  · exact .refl

theorem live_degree (T : Gene I S) (i : T.Core) :
    (T.network.children (.node i)).length = (T.inside i).card + (T.ports i).card := by
  have split : Disjoint ((T.inside i).image Code.node) ((T.ports i).image T.gate) := by
    refine disjoint_left.mpr ?_
    intro u h p
    obtain ⟨j,_,rfl⟩ := mem_image.mp h
    obtain ⟨s,_,eq⟩ := mem_image.mp p
    exact not_node T _ _ eq
  simp only [network,length_toList,next]
  rw [card_union_of_disjoint split,card_image_of_injective (f := Code.node) _ (fun _ _ h => Code.node.inj h),
    card_image_of_injective _ (gate_injective T)]

theorem arc_rank (ok : T.Good) (x y : T.Code) (e : Arc T.network x y) :
    T.network.rank x < T.network.rank y := by
  rw [arc] at e
  change T.height x < T.height y
  cases x with
  | plant =>
    rw [next,mem_singleton,entry_eq ok] at e
    simp [e,height]
  | node i =>
    rw [next,mem_union] at e
    rcases e with p|q
    · obtain ⟨j,h,rfl⟩ := mem_image.mp p
      simpa [height] using ok.increasing _ j.val (mem_filter.mp h).2
    · obtain ⟨s,_,rfl⟩ := mem_image.mp q
      have := tick_le T i
      unfold gate
      split <;> simp only [height] <;> omega
  | joint a =>
    rw [next,mem_singleton] at e
    simp [e,height]
  | tip _ => simp [next] at e

end Gene

end FoldingGap
