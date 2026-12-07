module

public import TrinetDecomposition.Model

@[expose] public section

open List

namespace TrinetDecomposition

variable {Shape : Type}

theorem shortest_trace_recovers (actual observed : List Shape) (candidates : List (List Shape))
    (hactual : actual ∈ candidates) (hobserved : observed ∈ candidates)
    (hsublist : ∀ trace ∈ candidates, actual.Sublist trace)
    (hmin : ∀ trace ∈ candidates, observed.length ≤ trace.length) : observed = actual := by
  symm
  exact (hsublist observed hobserved).eq_of_length
    (Nat.le_antisymm (hsublist observed hobserved).length_le (hmin actual hactual))

theorem trim_longest_genuine_suffix (upstream downstream chosen : List Shape)
    (candidates : List (List Shape)) (hfull : downstream ∈ candidates)
    (hchosen : chosen ∈ candidates) (hsuffix : ∀ trace ∈ candidates, trace <:+ downstream)
    (hlongest : ∀ trace ∈ candidates, trace.length ≤ chosen.length) :
    stripSuffix (upstream ++ downstream) chosen.length = upstream := by
  have hlen := Nat.le_antisymm (hsuffix chosen hchosen).length_le (hlongest downstream hfull)
  simp [stripSuffix, hlen]

end TrinetDecomposition
