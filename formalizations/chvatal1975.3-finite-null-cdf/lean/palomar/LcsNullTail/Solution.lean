module
public import LcsNullTail.Main
public noncomputable section

namespace LcsNullTailChallenge
open LcsNullTail

theorem finite_null_cdf (q n N l : ℕ) (hq : 0 < q) (hl : 1 ≤ l) (hn : l ≤ n) (hN : n ≤ N) :
    lessCount q n N l = ((words q n).map (fun x => survival q (patterns x l) N)).sum := by
  exact LcsNullTail.finite_null_cdf q n N l hq hl hn hN

end LcsNullTailChallenge
