module

public import FixedTierMixing.SlotDefs

set_option autoImplicit false

@[expose] public section

namespace FixedTierMixing.Proof

open Finset
open scoped Classical

variable {n r : ℕ}

lemma safe_count (hr : 0 < r) (enough : 8*r^2 ≤ n)
    (slot danger : Finset (Fin n))
    (wide : n/(2*r) ≤ slot.card) (few : danger.card ≤ 2*r) :
    n ≤ 8*r*(slot \ danger).card := by
  have hs : 4*r ≤ slot.card := by
    refine le_trans ((Nat.le_div_iff_mul_le (by omega : 0 < 2*r)).mpr ?_) wide
    nlinarith
  have all : slot ⊆ slot \ danger ∪ danger := by
    intro x hx
    by_cases h : x ∈ danger
    · exact mem_union_right _ h
    exact mem_union_left _ (mem_sdiff.mpr ⟨hx,h⟩)
  have bound := (card_le_card all).trans (card_union_le _ _)
  have less : n < 2*r*(slot.card+1) := (Nat.lt_mul_div_succ n (by omega : 0 < 2*r)).trans_le
    (Nat.mul_le_mul_left _ (Nat.succ_le_succ wide))
  exact less.le.trans (by
    rw [show 8*r*(slot \ danger).card = 2*r*(4*(slot \ danger).card) by ring]
    exact Nat.mul_le_mul_left _ (by omega))

lemma branch_ratio (hr : 0 < r) (enough : 8*r^2 ≤ n) (k : ℕ)
    (width : n ≤ 16*r^2*k) :
    4*r*(2*n+3*r-1) ≤ incidenceCap r*k := by
  have m : 2*n+3*r-1 ≤ 3*n := (Nat.sub_le _ _).trans (by nlinarith)
  calc
    _ ≤ 4*r*(3*n) := Nat.mul_le_mul_left _ m
    _ ≤ 4*r*(3*(16*r^2*k)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ width)
    _ = 192*r^3*k := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (by unfold incidenceCap; nlinarith)

lemma small_ratio (n r : ℕ) (small : n ≤ 8*r^2) :
    4*(2*n+3*r-1)^2 ≤ incidenceCap r := by
  have m : 2*n+3*r-1 ≤ 19*(r+1)^2 := (Nat.sub_le _ _).trans (by nlinarith)
  calc
    _ ≤ 4*(19*(r+1)^2)^2 := by gcongr
    _ = 1444*(r+1)^4 := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (by decide : 1444 ≤ 2048)

end FixedTierMixing.Proof
