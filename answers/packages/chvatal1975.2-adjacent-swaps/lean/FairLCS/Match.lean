module
public import FairLCS.Cover
import Mathlib.Tactic
@[expose] public noncomputable section
namespace FairLCS
open Finset
open scoped Classical

variable {n : ℕ}

theorem attain (x : Cube (Pos n)) : ∃ s, Valid x s ∧ lcs x = s.card := by
  have h : (univ.filter (Valid x)).Nonempty := ⟨∅, by simp [Valid]⟩
  obtain ⟨s,hs,eq⟩ := exists_mem_eq_sup _ h card
  exact ⟨s, (mem_filter.mp hs).2, eq⟩

theorem maximal {x : Cube (Pos n)} {s : Finset (Pair n)} (val : Valid x s) :
    s.card ≤ lcs x := le_sup (f := card) (mem_filter.mpr ⟨mem_univ _,val⟩)

theorem negative (n : ℕ) (x : Cube (Pos n)) : score n (neg x) = score n x := by
  have e : Valid (neg x) = Valid x := by
    funext s
    simp [Valid, neg]
  simp [score, lcs, e]

def move (b : Bool) (u v : Fin n) (p : Pair n) : Pair n :=
  if b then (p.1, if p.2 = v then u else p.2)
  else (if p.1 = v then u else p.1, p.2)

theorem preserve {b : Bool} {u v : Fin n} {p q : Pair n}
    (near : u.val ≤ v.val+1 ∧ v.val ≤ u.val+1)
    (hp : idx b p ≠ u) (hq : idx b q ≠ u) (lt : p.1 < q.1 ∧ p.2 < q.2) :
    (move b u v p).1 < (move b u v q).1 ∧ (move b u v p).2 < (move b u v q).2 := by
  cases b <;> simp [move, idx] at hp hq ⊢ <;> split_ifs <;> omega

theorem edit (x y : Cube (Pos n)) (b : Bool) (u v : Fin n)
    (near : u.val ≤ v.val+1 ∧ v.val ≤ u.val+1)
    (on : ∀ i, i ≠ u → y (b, if i = v then u else i) = x (b,i))
    (off : ∀ i, y (!b, i) = x (!b, i)) :
    lcs x ≤ lcs y + 1 := by
  obtain ⟨s,val,h⟩ := attain x
  let t := s.filter fun p => ¬idx b p = u
  have count : (s.filter fun p => idx b p = u).card ≤ 1 := by
    apply card_le_one.mpr
    intro p hp q hq
    obtain ⟨ps,pe⟩ := mem_filter.mp hp
    obtain ⟨qs,qe⟩ := mem_filter.mp hq
    by_contra ne
    have ord := val.2 p ps q qs ne
    cases b <;> simp [idx] at pe qe <;> omega
  have loss : s.card ≤ t.card + 1 := by
    have split := card_filter_add_card_filter_not (s := s) (fun p => idx b p = u)
    unfold t
    omega
  have strict : ∀ p ∈ t, ∀ q ∈ t, p ≠ q →
      ((move b u v p).1 < (move b u v q).1 ∧ (move b u v p).2 < (move b u v q).2) ∨
      ((move b u v q).1 < (move b u v p).1 ∧ (move b u v q).2 < (move b u v p).2) := by
    intro p hp q hq ne
    obtain ⟨ps,pe⟩ := mem_filter.mp hp
    obtain ⟨qs,qe⟩ := mem_filter.mp hq
    exact (val.2 p ps q qs ne).imp (preserve near pe qe) (preserve near qe pe)
  have inj : Set.InjOn (move b u v) ↑t := by
    intro p hp q hq eq
    by_contra ne
    have e := strict p hp q hq ne
    simp [eq] at e
  have good : Valid y (t.image (move b u v)) := by
    constructor
    · intro r hr
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hr
      obtain ⟨ps,pe⟩ := mem_filter.mp hp
      have hit := val.1 p ps
      have a := on (idx b p) pe
      have c := off (idx (!b) p)
      cases b <;> simp [move,idx] at a c ⊢ <;> grind
    · intro r hr w hw ne
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hr
      obtain ⟨q,hq,rfl⟩ := mem_image.mp hw
      exact strict p hp q hq (fun e => ne (congrArg _ e))
  have len := maximal good
  rw [card_image_of_injOn inj] at len
  omega

theorem single (n : ℕ) (x : Cube (Pos n)) (p : Pos n) :
    lcs x ≤ lcs (turn p x) + 1 := by
  obtain ⟨b,u⟩ := p
  apply edit x _ b u u (by omega)
  · intro i ne
    simp [turn,ne]
  · intro i
    cases b <;> simp [turn]

theorem swapCost (n : ℕ) {x : Cube (Pos n)} (b : Bool) (u v : Fin n)
    (adj : u.val+1 = v.val ∨ v.val+1 = u.val) (same : x (b,u) = x (b,v)) :
    lcs (turn (b,u) x) ≤ lcs (turn (b,v) x) + 1 := by
  apply edit _ _ b u v (by omega)
  · intro i ne
    have uv : u ≠ v := by omega
    by_cases h : i = v
    · subst i
      simp [turn, uv, uv.symm, same]
    · simp [turn, ne, h]
  · intro i
    cases b <;> simp [turn]

end FairLCS
