module

public import HaplotypeCuts.Main
public import Mathlib.Data.Fin.VecNotation

@[expose] public section

namespace HaplotypeCuts

def exampleH : Fin 5 → Haplotype (Fin 4) :=
  ![![false, false, false, false], ![true, false, false, false],
    ![false, true, false, false], ![false, false, true, false],
    ![false, false, false, true]]

def exampleG : Fin 6 → Genotype (Fin 4) :=
  ![![2, 0, 0, 0], ![0, 2, 0, 0], ![2, 2, 0, 0],
    ![0, 0, 2, 0], ![0, 0, 0, 2], ![0, 0, 2, 2]]

def exampleA : Fin 6 → Fin 5 := ![0, 0, 1, 0, 0, 3]
def exampleB : Fin 6 → Fin 5 := ![1, 2, 2, 3, 4, 4]

theorem example_valid : Resolves exampleG exampleH exampleA exampleB ∧
    Nontrivial exampleG ∧ Function.Injective exampleG ∧
    Function.Injective exampleH ∧ ColumnBound exampleG 2 := by
  unfold Resolves Nontrivial ColumnBound Function.Injective
  decide

/-- The five exhibited haplotypes are optimal for the six concrete genotypes. -/
theorem example_optimal {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {h : V → Haplotype (Fin 4)} {a b : Fin 6 → V}
    (res : Resolves exampleG h a b) (hh : Function.Injective h) :
    5 ≤ Fintype.card V := by
  have hbound := general_lbsha res example_valid.2.1 example_valid.2.2.1 hh
    example_valid.2.2.2.2
  simp only [Fintype.card_fin] at hbound
  omega

def squareH : Fin 4 → Haplotype (Fin 2) :=
  ![![false, false], ![false, true], ![true, false], ![true, true]]

def squareG : Fin 4 → Genotype (Fin 2) :=
  ![![0, 2], ![1, 2], ![2, 0], ![2, 1]]

def squareA : Fin 4 → Fin 4 := ![0, 2, 0, 1]
def squareB : Fin 4 → Fin 4 := ![1, 3, 2, 3]

theorem square_valid : Resolves squareG squareH squareA squareB ∧
    Nontrivial squareG ∧ Function.Injective squareG ∧
    Function.Injective squareH ∧ ColumnBound squareG 2 := by
  unfold Resolves Nontrivial ColumnBound Function.Injective
  decide

/-- The first two rows cannot share a resolving haplotype, so compatibility is not a clique. -/
theorem square_incompatible : ¬ ∃ u v w : Haplotype (Fin 2),
    blend u v = squareG 0 ∧ blend u w = squareG 1 := by
  decide

/-- The lower bound is attained even when the compatibility graph is not a clique. -/
theorem square_optimal {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {h : V → Haplotype (Fin 2)} {a b : Fin 4 → V}
    (res : Resolves squareG h a b) (hh : Function.Injective h) :
    4 ≤ Fintype.card V := by
  have hbound := general_lbsha res square_valid.2.1 square_valid.2.2.1 hh
    square_valid.2.2.2.2
  simp only [Fintype.card_fin] at hbound
  omega

end HaplotypeCuts
