module

public import ExplicitCover.Search

set_option autoImplicit false

@[expose] public section

namespace ExplicitCover
open Finset Relation

namespace Raw
namespace Network
noncomputable section
open scoped Classical

variable {G H P Q B M N : Network} {r x y z : ℕ} {p : Pair} {S : List Pair}
variable {T U V : ExplicitCover.Tree} {A : Finset ℕ}

lemma cut_witness {e : Arc} (h : N.cut p = some e) :
    e ∈ N.arcs ∧ (e.2 ∈ N.leaves ∨ 2 ≤ N.inDegree e.2) := by
  unfold cut at h
  dsimp only at h
  split at h
  · rename_i w
    obtain ⟨_,x,_,a,_⟩ := w
    split at h
    · rw [← Option.some.inj h]
      exact ⟨(parents_unique.mp a _).mpr rfl,.inl x⟩
    split at h
    · rename_i v
      rw [← Option.some.inj h]
      exact ⟨v.2,.inr v.1⟩
    contradiction
  contradiction

lemma trim_rooted_general (h : N.Rooted) (he : N.E x y)
    (hy : y ∈ N.leaves ∨ 2 ≤ N.inDegree y) : (N.trim (x,y)).Rooted := by
  apply ((N.trim_below _).clean h.toClean).rooted
  intro v hv ne
  obtain ⟨u,hu⟩ := h.parent ((N.trim_below _).nodes hv) ne
  by_cases ev : v = y
  · subst v
    rcases hy with hl|hd
    · rcases mem_nodes.mp hv with er|⟨w,hw⟩|⟨w,hw⟩
      · contradiction
      · exact (outdeg_zero.mp (mem_leaf.mp hl).2 _ (trim_edge.mp hw).2).elim
      exact ⟨w,hw⟩
    have hp : 0 < ((N.parents y).erase x).card := by
      rw [card_erase_of_mem (mem_parents.mpr he)]
      change 0 < N.inDegree y - 1
      omega
    obtain ⟨w,hw⟩ := card_pos.mp hp
    exact ⟨w,mem_parents.mp (by rw [trim_col]; exact hw)⟩
  exact ⟨u,trim_edge.mpr ⟨fun e => ev e.2,hu⟩⟩

lemma contract_size (n : ℕ) (N : Network) :
    (contract n N).arcs.card ≤ N.arcs.card := by
  induction n generalizing N with
  | zero => exact le_rfl
  | succ n ih =>
    rw [contract]
    split
    · exact le_rfl
    exact (ih _).trans (card_image_le.trans (card_filter_le ..))

lemma cut_smaller {e : Arc} (h : N.cut p = some e) : (N.play p).arcs.card < N.arcs.card := by
  rw [play,h]
  exact (contract_size _ _).trans_lt (card_erase_lt_of_mem (cut_witness h).1)

lemma live_step (N : Network) (p : Pair) : (N.cut p).isSome ↔ N.play p ≠ N := by
  rw [Option.isSome_iff_exists]
  constructor
  · rintro ⟨e,h⟩ k
    have w := cut_smaller h
    rw [k] at w
    exact lt_irrefl _ w
  intro n
  cases h : N.cut p with
  | none => exact (n (by rw [play,h])).elim
  | some e => exact ⟨e,rfl⟩

lemma live_general (N : Network) (S : List Pair) :
    N.live S ↔ N.changing S ∧ (N.run S).arcs = ∅ := by
  induction S generalizing N with
  | nil => simp [live,changing,run]
  | cons p S ih => rw [live,Bool.and_eq_true,live_step,changing,ih,and_assoc];rfl

lemma pass_general (N : Network) (t : Bool) (S : List Pair) :
    N.passes t S ↔ N.AllowedRow t S := by
  rw [passes_iff,live_general,AllowedRow]
  tauto

lemma general_size (a : N.changing S) : S.length ≤ N.arcs.card := by
  induction S generalizing N with
  | nil => simp
  | cons p S ih =>
    have b := ih a.2
    obtain ⟨e,h⟩ := Option.isSome_iff_exists.mp ((live_step N p).mpr a.1)
    have d := cut_smaller h
    rw [List.length_cons]
    omega

end
end Network
end Raw

end ExplicitCover
