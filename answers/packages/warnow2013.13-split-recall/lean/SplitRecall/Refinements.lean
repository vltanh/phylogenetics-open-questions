module

public import SplitRecall.Graft

open scoped Classical

@[expose] public section

namespace SplitRecall.Shape

open Finset


variable {α : Type*} [DecidableEq α]
variable {X Y A B C D J : Finset α} {S T : Clades α} {x y : α}


variable [Fintype α]

theorem refinements_bound (t : Tree X S) :
    (refinements X S).card ≤ oddProduct (2*X.card - 1 - S.card) := by
  induction eq : X.card using Nat.strong_induction_on generalizing X S with
  | ind n ih =>
    by_cases k : 2 ≤ X.card
    · obtain ⟨C,b⟩ := bottom_exists t k
      obtain ⟨x,hx⟩ := t.pos _ b.mem
      have xx := t.sub _ b.mem hx
      have c := card_erase_of_mem xx
      have hh := ih _ (by omega : (X.erase x).card < n) (t.dropped k x) rfl
      have h := (ref_step t hx b).trans (Nat.mul_le_mul_right _ hh)
      refine h.trans ?_
      have low := b.size
      by_cases e : C.card = 2
      · have d := collision_count t xx (b.pair hx e t)
        rw [show 2*(X.erase x).card - 1 - (drop x S).card = 2*n - 1 - S.card by omega,
          show 2*C.card-3=1 by omega,mul_one]
      have d := no_collision t xx (b.large hx (by omega) t)
      have u := b.capacity t
      let z := 2*(X.erase x).card - 1 - (drop x S).card
      have z1 : 2*n-1-S.card = z+1 := by unfold z; omega
      rw [z1,oddProduct,oddProduct,prod_range_succ _ (z+1)]
      exact Nat.mul_le_mul_left _ (by unfold z; omega)
    have j := card_pos.mpr (t.pos _ t.top)
    have one : X.card = 1 := by omega
    have a : refinements X S ⊆ {({X} : Clades α)} := by
      intro U h
      exact mem_singleton.mpr (singleton_size (refined.mp h).1.toTree one)
    apply (card_le_card a).trans
    rw [card_singleton]
    have a := singleton_size t one
    rw [a,card_singleton,show 2*n-1-1=0 by omega]; norm_num [oddProduct]

theorem odd_zeros : oddProduct 0 = 1 := by norm_num [oddProduct]

end SplitRecall.Shape
