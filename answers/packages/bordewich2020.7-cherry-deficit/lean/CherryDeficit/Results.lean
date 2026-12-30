module
public import CherryDeficit.Size
public section

namespace CherryDeficit

theorem completion_count (pairs d : ℕ) (_hp : 0 < pairs) :
    Nat.multichoose pairs (d+1) = Nat.choose (pairs+d) (d+1) := by
  rw [Nat.multichoose_eq]
  congr 1

end CherryDeficit
