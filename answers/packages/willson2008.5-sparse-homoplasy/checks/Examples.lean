import SparseHomoplasy

open SparseHomoplasy Finset

set_option autoImplicit false
set_option synthInstance.maxSize 16384
set_option maxHeartbeats 2000000

namespace Examples

def panel : History 6 9 where
  origin i := if i = 8 then none else some (![1, 1, 2, 2, 3, 3, 4, 4, 0] i)
  bit i v := match v.val with
    | 0 => false
    | 1 => i.val < 2
    | 2 => i.val = 2 ∨ i.val = 3
    | 3 => i.val < 2 ∨ i.val = 4 ∨ i.val = 5 ∨ i.val = 8
    | 4 => i.val = 2 ∨ i.val = 3 ∨ i.val = 6 ∨ i.val = 7
    | _ => 4 ≤ i.val

example : Test panel univ univ 5 3 4 1 := by
  unfold Test Signal
  decide +kernel

example : (PairSites panel univ univ 5 3).card = 3 := by decide +kernel

example : (PairSites panel univ univ 5 4).card = 2 := by decide +kernel

example : (PrivateSites panel univ univ 5).card = 0 := by decide +kernel

example : AuditGains (Trees.tree false) Trees.data 6 = {(0, 6), (0, 5)} := by decide +kernel

example : AuditLosses (Trees.tree true) Trees.data 5 = {(6, 5)} := by decide +kernel

example : (Star.variant 2 1 false).bit 0 (Star.tip 4) = false ∧
    (Star.variant 2 1 true).bit 0 (Star.tip 4) = true := by decide +kernel

example : endpointOnes (SparseHomoplasy.Star.star 4) (Star.variant 2 1 false) 0 (Star.tip 4) (fun _ => []) = 3 ∧
    endpointOnes (SparseHomoplasy.Star.star 4) (Star.variant 2 1 true) 0 (Star.tip 4) (fun _ => []) = 3 := by
  decide +kernel

end Examples
