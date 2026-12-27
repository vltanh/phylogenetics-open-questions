module

public import LevelOneCover.Fan
public import LevelOneCover.Binary

set_option autoImplicit false

@[expose] public section

namespace LevelOneCover
open Finset Relation

open Network

noncomputable section

open scoped Classical

variable {N M B H T U P Q : Network} {x y z u v w a b r : ℕ}
variable {A : Finset Arc} {Y Z K : Finset ℕ} {p : Pair} {e : Arc} {S I O : List Pair}

/-- `thm:quartet` -/
theorem stacked_quartet :
    Counter.stack.Binary ∧ Counter.stack.reticulations.card = 2 ∧
    (∃ S, MinimalReduction Counter.stack S) ∧ ¬LevelOne Counter.stack ∧
    TripleCover Counter.stack ∧
    (∀ T, Counter.stack.Displays T → T.leaves = Counter.stack.leaves →
      CommonMinimal Counter.stack T) ∧
    Counter.stack.Displays Counter.quartet ∧ Counter.quartet.leaves.card = 4 ∧
    ¬CommonMinimal Counter.stack Counter.quartet ∧ ¬FiniteCover Counter.stack := by
  have fail : ¬FiniteCover Counter.stack :=
    fun f => Counter.bad (finite_iff.mp f _ Counter.quartet_shown)
  have triples : TripleCover Counter.stack :=
    fun _ d e => Counter.all_other d (by omega)
  have n : ¬LevelOne Counter.stack :=
    fun h => fail ((level_one_finite_cover _ h).2.mp triples)
  have leaf : 0 ∈ Counter.stack.leaves := by decide +kernel
  have d := (Counter.graph.tip_display leaf).displays Counter.graph
  obtain ⟨S,⟨q,s,_⟩,a⟩ := Counter.all_other d (by simp)
  refine ⟨Counter.graph,by decide +kernel,⟨S,q,a,s⟩,n,triples,?_,Counter.quartet_shown,
    by decide +kernel,Counter.bad,fail⟩
  intro T t k
  exact Counter.all_other t (by rw [k];decide +kernel)

/-- `thm:quartet` -/
theorem unique_bad_shape (T : Network) (d : Counter.stack.Displays T) :
    ¬CommonMinimal Counter.stack T ↔ T.leaves = Counter.quartet.leaves ∧
      T.hierarchy T.arcs T.leaves =
        Counter.quartet.hierarchy Counter.quartet.arcs Counter.quartet.leaves := by
  exact Counter.failure d

/-- `prop:root` -/
theorem root_convention_matters :
    Counter.fan.Phylo ∧ Counter.fan.outDegree Counter.fan.root = 3 ∧
    (∃ S, Row false Counter.fan S) ∧
    ¬FiniteOrchardCover false Counter.fan ∧ FiniteOrchardCover true Counter.fan := by
  exact ⟨Counter.fan_phylo,by decide +kernel,Counter.fan_orchard,
    Counter.fan_infinite,Counter.fan_finite⟩

end
end LevelOneCover
