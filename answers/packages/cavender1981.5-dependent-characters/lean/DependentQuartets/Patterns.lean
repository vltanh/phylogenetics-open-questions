module
public import DependentQuartets.Defs
@[expose] public noncomputable section
namespace DependentQuartets
open scoped BigOperators

theorem patterns_univ : (Finset.univ : Finset Pattern) = {![false,false,false,false],![false,false,false,true],![false,false,true,false],![false,false,true,true],![false,true,false,false],![false,true,false,true],![false,true,true,false],![false,true,true,true],![true,false,false,false],![true,false,false,true],![true,false,true,false],![true,false,true,true],![true,true,false,false],![true,true,false,true],![true,true,true,false],![true,true,true,true]} := by
  decide +kernel

theorem sum_patterns (f : Pattern → ℝ) : (∑ x : Pattern, f x) =
    f ![false,false,false,false] +
    f ![false,false,false,true] +
    f ![false,false,true,false] +
    f ![false,false,true,true] +
    f ![false,true,false,false] +
    f ![false,true,false,true] +
    f ![false,true,true,false] +
    f ![false,true,true,true] +
    f ![true,false,false,false] +
    f ![true,false,false,true] +
    f ![true,false,true,false] +
    f ![true,false,true,true] +
    f ![true,true,false,false] +
    f ![true,true,false,true] +
    f ![true,true,true,false] +
    f ![true,true,true,true] := by
  rw [patterns_univ]
  simp (disch := decide +kernel) only [Finset.sum_insert, Finset.sum_singleton]
  ring

end DependentQuartets
