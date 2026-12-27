module

public import ProtectedBlocks.Defs

set_option autoImplicit false

@[expose] public section

namespace ProtectedBlocksChallenge

open ProtectedBlocks

theorem fiber_norm_invariant_under_pruning (T U : State) (hT : WellFormed T)
    (hU : WellFormed U) (jump : Prune T U) (W : Finset Label) (hW : W ⊆ U.leaves)
    (s : Split) (hs : Internal W s) :
    fiberNorm T W s = fiberNorm U W s := by
  sorry

theorem protected_module_path_attains_sum (P : Template) (hP : ParamsPositive P) :
    ∃ path : List State, Connects (Endpoint P false) (Endpoint P true) path ∧
      pathLength path = Real.sqrt (OptSq P) := by
  sorry

theorem protected_module_distance (P : Template) (hP : ParamsPositive P)
    (hProtect : Protected P) :
    TowerDistance (Endpoint P false) (Endpoint P true) = Real.sqrt (OptSq P) := by
  sorry

theorem two_module_shortcuts_must_be_staggered :
    TowerDistance (Endpoint Example false) (Endpoint Example true) = Real.sqrt 32 ∧
    ∀ path : List State, Connects (Endpoint Example false) (Endpoint Example true) path →
      (∃ T ∈ path, mobile 0 ∉ T.leaves ∧ mobile 1 ∉ T.leaves) →
      Real.sqrt 40 ≤ pathLength path := by
  sorry

end ProtectedBlocksChallenge
