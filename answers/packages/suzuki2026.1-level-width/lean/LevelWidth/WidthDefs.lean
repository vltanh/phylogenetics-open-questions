module

public import LevelWidth.Defs

set_option autoImplicit false

@[expose] public section

namespace LevelWidth

/-- Each entry is outdegree minus indegree in topological order. -/
def Bounded (height finish : ℤ) : ℤ → List ℤ → Prop
  | current, [] => 0 ≤ current ∧ current ≤ height ∧ current = finish
  | current, x :: xs => 0 ≤ current ∧ current ≤ height ∧
      Bounded height finish (current + x) xs

def repeatWord (xs : List ℤ) : ℕ → List ℤ
  | 0 => []
  | n + 1 => xs ++ repeatWord xs n

/-- There are two obligatory input ports and `extra` intermediate ports. -/
def selector (extra : ℕ) : List ℤ :=
  1 :: (repeatWord [1,-1,1,-1] extra ++ [1,-1])

def stage : List ℤ := [1,1,1,-1,-1,1,1,-1,-1,-1]

def jobs (extra : ℕ) : List ℕ → List ℤ
  | [] => []
  | n :: tail => selector extra ++ (repeatWord stage n ++
      (selector extra ++ (-1 :: -1 :: jobs extra tail)))

/-- Item sizes are encoded by their predecessors. -/
def schedule (extra : ℕ) (sizes : List ℕ) : List ℤ :=
  2 :: (List.replicate (2 * extra + 2) 1 ++
       (jobs extra sizes ++ List.replicate (2 * extra + 4) (-1)))

end LevelWidth
