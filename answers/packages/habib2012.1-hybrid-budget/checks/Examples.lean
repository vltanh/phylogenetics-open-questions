import HybridBudget

open HybridBudget

private def fork : Network :=
  ⟨5, 0, {(0,1),(0,4),(4,2),(4,3)},
    fun i => if i.val = 0 ∨ i.val = 4 then none else some i.val⟩

private def diamond : Network :=
  ⟨7, 0, {(0,1),(0,2),(1,3),(1,4),(2,3),(2,5),(3,6)},
    fun i => if 4 ≤ i.val then some (i.val - 3) else none⟩

#guard Solver.optimum {5} ∅ 0 == some 0
#guard Solver.passes {1,2,3} {⟨2,3,1⟩} 0 0 fork
#guard !Solver.passes {1,2,3} {⟨3,1,2⟩} 0 0 fork
#guard !Solver.passes {1,2,3} {⟨1,3,2⟩} 0 1 diamond
#guard !Solver.passes {1,2,3} {⟨1,3,2⟩} 1 0 diamond
#guard Solver.passes {1,2,3} {⟨1,3,2⟩,⟨3,2,1⟩} 1 1 diamond
#guard !Solver.passes {1,2,3} {⟨1,2,3⟩} 1 1 diamond
