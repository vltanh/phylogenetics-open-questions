module

public import TripartitionFibres.Anatomy
public import TripartitionFibres.Donors

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace TripartitionFibresChallenge

open Network Spot
namespace Spine
variable {k : ℕ} {Q : Relation k k} (aQ : Form Q) (hQ : (graph Q).treeChildBinary)
include aQ hQ

theorem send_low (i : Fin (k+1)) : (graph Q).inDegree (send k i) ≤ 1 := by
  by_cases hi : i.val = 0
  · have eq : send k i = (graph Q).root := congrArg b (Fin.ext hi)
    rw [eq,hQ.2.2.1];omega
  let j : Fin (k+1) := ⟨i.val - 1,by omega⟩
  have hb : base (send k j) (send k i) := by simp [send,base,j];omega
  obtain ⟨w,hw,hd⟩ := child hQ _ (pos_out (edge.mpr (aQ.1 _ _ hb)))
  have hc := (cover_iff aQ).mp (edge_to_one_cover hQ.valid hw hd)
  obtain ⟨v,hv,_⟩ := sender_children (k := k) j
  have he := ((hv w).mp hc).trans ((hv _).mp hb).symm
  rw [← he,hd]

theorem send_extra (i : Fin (k+1)) : ∃ y, (graph Q).bypass (send k i) y := by
  obtain ⟨v,hv,_⟩ := sender_children (k := k) i
  have ha := edge.mpr (aQ.1 _ _ ((hv v).mpr rfl))
  have hd : (graph Q).outDegree (send k i) = 2 := by
    have := send_low aQ hQ i
    have := pos_out ha
    have := deg hQ (send k i)
    omega
  have he : 0 < (((graph Q).succ (send k i)).erase v).card := by
    rw [card_erase_of_mem (mem_succ.mpr ha),card_succ,hd];omega
  obtain ⟨y,hy⟩ := card_pos.mp he
  obtain ⟨hne,hh⟩ := mem_erase.mp hy
  exact ⟨y,mem_succ.mp hh,fun hc => hne ((hv _).mp ((cover_iff aQ).mp hc))⟩

theorem jump_heads {x y : Spot k k} (byp : (graph Q).bypass x y) :
    ∃ j, y = get k j := by
  have hd := byp.inD hQ
  have ho : (graph Q).outDegree y = 1 := by
    have := deg hQ y
    omega
  have un : ∀ u v, base y u → base y v → u = v :=
    fun u v hu hv => unique_child ho (edge.mpr (aQ.1 _ _ hu)) (edge.mpr (aQ.1 _ _ hv))
  rcases vertex_roles y with ⟨i,rfl⟩ | hy | hb | ⟨i,rfl⟩
  · have := send_low aQ hQ i
    omega
  · exact hy
  · rcases hb with rfl | ⟨i,rfl⟩
    · exact (show Spot.a (d:=k) (k:=k) ≠ g k k by simp [g]) (un _ _ rfl rfl) |>.elim
    · let t : Spot k k := b ⟨k+3+i.val+1,by omega⟩
      exact (show t ≠ Spot.h i by simp [t]) (un _ _ rfl rfl) |>.elim
  · have hl : (graph Q).inDegree (tip k i) = 1 := leaf_in hQ i
    omega

theorem send_all : (graph Q).senders = univ.image (send (d := k) k) := by
  symm
  refine eq_of_subset_of_card_le ?_ ?_
  · intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact mem_senders.mpr (send_extra aQ hQ i)
  · rw [card_image_of_injective _ (fun _ _ eq => send_inj.mp eq),card_univ,Fintype.card_fin]
    have := sender_bound hQ
    have := retic_bound hQ
    omega

theorem complete : ∃ f : Assignment k k, Function.Bijective f ∧ Q = links f := by
  have aux (i : Fin (k+1)) : ∃ j, (graph Q).bypass (send k i) (get k j) := by
    obtain ⟨y,hy⟩ := send_extra aQ hQ i
    obtain ⟨j,rfl⟩ := jump_heads aQ hQ hy
    exact ⟨j,hy⟩
  choose f hf using aux
  have hi : Function.Injective f := by
    intro i j he
    have h₁ := hf i
    rw [he] at h₁
    exact send_inj.mp (h₁.unique_tail (hf j) hQ)
  refine ⟨f,(Fintype.bijective_iff_injective_and_card _).mpr ⟨hi,by simp⟩,?_⟩
  funext x y
  apply propext
  constructor
  · intro h
    by_cases he : base x y
    · exact Or.inl he
    have byp : (graph Q).bypass x y := ⟨edge.mpr h,fun c => he ((cover_iff aQ).mp c)⟩
    have hs : x ∈ (graph Q).senders := mem_senders.mpr ⟨y,byp⟩
    rw [send_all aQ hQ] at hs
    obtain ⟨i,_,rfl⟩ := mem_image.mp hs
    exact Or.inr ⟨i,rfl,byp.unique_head (hf i) hQ⟩
  · rintro (hb | ⟨i,rfl,rfl⟩)
    · exact aQ.1 _ _ hb
    exact edge.mp (hf i).1

end Spine

end TripartitionFibresChallenge
