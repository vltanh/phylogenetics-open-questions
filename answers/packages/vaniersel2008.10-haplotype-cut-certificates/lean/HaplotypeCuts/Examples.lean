module

public import HaplotypeCuts.Main
public import HaplotypeCuts.ExampleDefs

@[expose] public section

namespace HaplotypeCuts

/-- `ex:sharp` The two triangles share one haplotype. -/
theorem example_valid : Resolves exampleG exampleH exampleA exampleB ∧
    Nontrivial exampleG ∧ Function.Injective exampleG ∧
    Function.Injective exampleH ∧ ColumnBound exampleG 2 := by
  unfold Resolves Nontrivial ColumnBound Function.Injective
  decide

/-- `ex:sharp` A resolving set for the triangle example needs at least five members. -/
theorem example_optimal {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {h : V → Haplotype (Fin 4)} {a b : Fin 6 → V}
    (res : Resolves exampleG h a b) (hh : Function.Injective h) :
    5 ≤ Fintype.card V := by
  have hbound := general_lbsha res example_valid.2.1 example_valid.2.2.1 hh
    example_valid.2.2.2.2
  simp only [Fintype.card_fin] at hbound
  omega

/-- `ex:sharp` The square is a binary resolution. -/
theorem square_valid : Resolves squareG squareH squareA squareB ∧
    Nontrivial squareG ∧ Function.Injective squareG ∧
    Function.Injective squareH ∧ ColumnBound squareG 2 := by
  unfold Resolves Nontrivial ColumnBound Function.Injective
  decide

/-- `ex:sharp` Opposing fixed alleles preclude a shared endpoint. -/
theorem square_incompatible : ¬ ∃ u v w : Haplotype (Fin 2),
    blend u v = squareG 0 ∧ blend u w = squareG 1 := by
  decide

/-- `ex:sharp` The square has optimum four for ordinary parsimony. -/
theorem square_optimal {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {h : V → Haplotype (Fin 2)} {a b : Fin 4 → V}
    (res : Resolves squareG h a b) (hh : Function.Injective h) :
    4 ≤ Fintype.card V := by
  have hbound := general_lbsha res square_valid.2.1 square_valid.2.2.1 hh
    square_valid.2.2.2.2
  simp only [Fintype.card_fin] at hbound
  omega

end HaplotypeCuts
