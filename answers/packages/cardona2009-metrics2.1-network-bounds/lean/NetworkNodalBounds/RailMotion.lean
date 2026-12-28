module

public import NetworkNodalBounds.RailTotals

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace NetworkNodalBoundsChallenge

open Network
namespace Family
variable {n : ℕ} {p q : Fin n ≃ Fin n} {i j : Fin n}


def radius (n a : ℕ) := (a-1-(n/2-1)) + (n/2-a) - (if a = 0 then n/2 else 0)
def sweep (p : Fin n ≃ Fin n) := ∑ i, radius n (p i).val

theorem radius_total (hn : 3 ≤ n) (p : Fin n ≃ Fin n) :
    2 * sweep p = (n-1)^2/2 := by
  let c := n/2
  let m := n-1
  have hh : ∀ a, radius n (a+1) = (a-(c-1)) + ((c-1)-a) := by
    intro a;simp [radius,c];omega
  have e : sweep p = (∑ a ∈ range n, (a-1-(c-1))) + ∑ a ∈ range m, ((c-1)-a) := by
    rw [sweep,total_rows (radius n) p]
    have hs : ∑ a ∈ range (m+1), radius n a =
        (∑ a ∈ range (m+1), (a-1-(c-1))) + ∑ a ∈ range m, ((c-1)-a) := by
      rw [sum_range_succ',sum_range_succ' (fun a => a-1-(c-1))]
      simp only [hh,sum_add_distrib,Nat.add_sub_cancel]
      simp [radius]
    simpa only [show m+1 = n by unfold m; omega] using hs
  rw [e,Nat.mul_add,level_sum,down_sum _ _ (by unfold c m;omega)]
  rcases (show n = 2*c ∨ n = 2*c+1 by unfold c;omega) with h|h
  · let t := c-1
    rw [show n-2-(c-1) = t by unfold t;omega, show n-1=2*t+1 by unfold t;omega,
      show (2*t+1)^2=2*(t*(t+1)+t*(t+1))+1 by ring]
    unfold t
    omega
  rw [show n-2-(c-1) = c by omega,show n-1=2*c by omega]
  let t := c-1
  rw [show c=t+1 by unfold t;omega]
  simp only [Nat.add_sub_cancel]
  rw [show (2*(t+1))^2 = 2*((t+1)*(t+1+1)+t*(t+1)) by ring]
  omega

theorem motion_le (hn : 3 ≤ n) (hp : FixesFirst p) (hq : FixesFirst q) :
    motion p q ≤ (n-1)^2/2 := by
  have e : motion p q ≤ sweep p + sweep q := by
    rw [sweep,sweep,← sum_add_distrib]
    refine sum_le_sum (fun i _ => ?_)
    have := zero_iff hp i
    have := zero_iff hq i
    unfold shift radius gap
    split_ifs <;> omega
  have := radius_total hn p
  have := radius_total hn q
  omega

theorem motion_eq (hn : 3 ≤ n) (h : ReverseOthers p q) :
    motion p q = (n-1)^2/2 := by
  have e : motion p q = sweep p + sweep q := by
    rw [sweep,sweep,← sum_add_distrib]
    refine sum_congr rfl (fun i _ => ?_)
    have := zero_iff h.1 i
    have := zero_iff h.2.1 i
    unfold shift radius gap
    by_cases hi : i.val = 0
    · split_ifs <;> omega
    have := h.2.2 i (by omega)
    split_ifs <;> omega
  have := radius_total hn p
  have := radius_total hn q
  omega


end Family

end NetworkNodalBoundsChallenge
