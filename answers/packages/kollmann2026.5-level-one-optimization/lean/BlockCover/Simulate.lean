module

public import BlockCover.Evaluate
public import BlockCover.Finiteness

set_option autoImplicit false

@[expose] public section

namespace BlockCover
open Finset Relation

namespace Network

noncomputable section

open scoped Classical

variable {N M B H : Network} {x y z u v w a b : ℕ} {e : Arc}
variable {p : Pair} {S : List Pair}

def rows : ℕ → Network → Finset (List Pair)
  | 0, N => if N.arcs = ∅ then {[]} else ∅
  | k+1, N => if N.arcs = ∅ then {[]} else
    N.plays.biUnion fun p => (rows k (N.play p)).image (List.cons p)

def game (N : Network) := rows N.arcs.card N

def serves (N M : Network) (S : List Pair) (s : Bool) : Bool :=
  decide ((M.run S).arcs = ∅ ∧ (s = true → (N.run S).root = (M.run S).root))

def tcCheck : List Pair → Bool
  | [] => true
  | p :: S => decide (∀ q ∈ S, q.2 ≠ p.1) && tcCheck S

def live : Network → List Pair → Bool
  | N, [] => decide (N.arcs = ∅)
  | N, p::S => (N.cut p).isSome && live (N.play p) S

lemma live_iff (h : N.Binary) : N.live S ↔ MinimalReduction N S := by
  induction S generalizing N with
  | nil =>
    rw [live,decide_eq_true_eq]
    exact ⟨minimal_empty h,fun m => m.2.2⟩
  | cons p S ih =>
    rw [live,Bool.and_eq_true,play_eq h,ih (h.pick p),Option.isSome_iff_exists]
    exact ⟨fun ⟨⟨_,e⟩,m⟩ => m.cons h (cut_iff.mp e).changes,
      fun m => ⟨m.first.imp (fun _ => cut_iff.mpr),m.tail h⟩⟩

lemma rows_iff (h : N.Binary) {k : ℕ} (n : N.arcs.card ≤ k) :
    S ∈ rows k N ↔ MinimalReduction N S := by
  induction k generalizing N S with
  | zero =>
    have e := card_eq_zero.mp (by omega : N.arcs.card = 0)
    rw [rows,ite_eq_left e,mem_singleton]
    refine ⟨fun q => q.symm ▸ minimal_empty h e,fun m => ?_⟩
    have := effective_len m.2.1
    rw [e,card_empty] at this
    exact List.length_eq_zero_iff.mp (by omega)
  | succ k ih =>
    rw [rows]
    split
    · rename_i e
      rw [mem_singleton]
      refine ⟨fun q => q.symm ▸ minimal_empty h e,fun m => ?_⟩
      have := effective_len m.2.1
      rw [e,card_empty] at this
      exact List.length_eq_zero_iff.mp (by omega)
    rename_i ne
    simp only [mem_biUnion,mem_image,plays_iff,play_eq h]
    constructor
    · rintro ⟨p,⟨e,t⟩,L,hh,rfl⟩
      exact ((ih (h.pick p) (by have := t.lt;omega)).mp hh).cons h t.changes
    intro m
    cases S with
    | nil => exact (ne m.2.2).elim
    | cons p S =>
      obtain ⟨e,t⟩ := m.first
      exact ⟨_,⟨e,t⟩,_,(ih (h.pick p) (by have := t.lt;omega)).mpr (m.tail h),rfl⟩

lemma game_iff (h : N.Binary) : S ∈ N.game ↔ MinimalReduction N S :=
  rows_iff h le_rfl

lemma serves_iff (h : N.Binary) (m : M.Binary) (S : List Pair) (s : Bool) :
    N.serves M S s ↔ Reduced N M S s := by
  rw [serves,decide_eq_true_eq,run_eq h,run_eq m];rfl

lemma tc_iff (S : List Pair) : tcCheck S ↔ TreeChildSequence S := by
  induction S with
  | nil => simp [tcCheck,TreeChildSequence]
  | cons p S ih => simp [tcCheck,ih,TreeChildSequence]

end
end Network
end BlockCover
