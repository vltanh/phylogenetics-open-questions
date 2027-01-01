module

public import EditRadius.Box

@[expose] public noncomputable section

namespace EditRadius

open Finset

def boxLeft (r a p s : ℕ) := s-2*H r-((s-2*H r-a)%p)

def boxRight (r a p t : ℕ) := t+2*H r+p-1-((t+2*H r+p-1-a)%p)

theorem big_margin (r : ℕ) : 2*D r < H r := by
  sorry

theorem round_box {W : Word} {r a b p s t : ℕ} (hp : p ∈ shortPeriods W r a b)
    (hm : p = sInf (shortPeriods W r a b)) (hw : b ≤ W.length)
    (lo : a+3*H r < s) (st : s ≤ t) (hi : t+3*H r < b) :
    let i := boxLeft r a p s
    let j := boxRight r a p t
    Box W r a b p i j ∧ i+2*H r ≤ s ∧ s < i+2*H r+p ∧
      t+2*H r ≤ j ∧ j < t+2*H r+p ∧ i+H r ≤ s ∧ t < j-H r ∧
      s < i-D r+3*H r ∧ j+D r < t+3*H r := by
  sorry

theorem round_same {r a p s t v w : ℕ} (lo : a+3*H r < s) (lo' : a+3*H r < v)
    (h : s ≤ t) (h' : v ≤ w) (hp : 0 < p) (same : (s-a)%p = (v-a)%p)
    (len : t-s = w-v) :
    boxLeft r a p s+v = boxLeft r a p v+s ∧
      boxRight r a p t+w = boxRight r a p w+t := by
  sorry

end EditRadius
