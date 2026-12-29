module

public import TripletPareto.SmallData
public import TripletPareto.Main

set_option autoImplicit false

@[expose] public section

namespace TripletPareto
noncomputable section
open scoped Classical

theorem common_sum (t : Tree) (P : List Tree) :
    agreement P t =
      (validTriples.map fun q =>
        (P.map fun s => if Displays s q then 1 else 0).sum *
          if Displays t q then 1 else 0).sum := by
  induction P with
  | nil =>
    simp only [agreement,List.map_nil,List.sum_nil,Nat.zero_mul]
    decide +kernel
  | cons s P ih =>
    unfold agreement at *
    simp only [List.map_cons,List.sum_cons,Nat.add_mul,sum_map_add,ih]
    rw [← ih]
    apply congrArg (fun n => n + (P.map fun x => overlap x t).sum)
    unfold overlap
    apply congrArg List.sum
    refine List.map_congr_left fun q _ => ?_
    by_cases a : Displays s q <;> by_cases b : Displays t q <;> simp [a,b]

/-- `lem:occurrence` Summing common resolutions with each voter gives the multiplicity score. -/
theorem agreement_profile (t : Tree) : agreement profile t = fitScore t := by
  exact common_sum t profile

end
end TripletPareto
