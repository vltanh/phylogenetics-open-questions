module

public import RootBlob.TreeDefs

@[expose] public section

noncomputable section

namespace RootBlob

open scoped BigOperators

/-- A finite probability distribution on concrete, bijectively labelled rooted
binary genealogies. Different outcomes may have different tree shapes. -/
structure GenealogyLaw (α : Type) where
  outcomeCount : ℕ
  weight : Fin outcomeCount → ℝ
  weight_nonneg : ∀ ω, 0 ≤ weight ω
  weight_sum : ∑ ω, weight ω = 1
  tree : Fin outcomeCount → BinaryTree
  label : ∀ ω, α ≃ (tree ω).Leaves

namespace GenealogyLaw

variable {α : Type}

/-- Quartet expectation, with the concrete tree's clone convention. -/
def kernel (G : GenealogyLaw α) (a b c d : α) : ℝ :=
  mixtureKernel G.weight
    (fun ω a b c d => (G.tree ω).quartet
      (G.label ω a) (G.label ω b) (G.label ω c) (G.label ω d)) a b c d

end GenealogyLaw

/-- Arbitrarily large finite samples from two source populations. -/
abbrev GenealogyFamily := (m : ℕ) → 2 ≤ m → GenealogyLaw (Sample m)

/-- The values at sample sizes below two are immaterial and are set to uniform. -/
def familyKernel (G : GenealogyFamily) (m : ℕ) :
    Sample m → Sample m → Sample m → Sample m → ℝ :=
  if hm : 2 ≤ m then (G m hm).kernel
  else fun _a _b _c _d => BinaryTree.quartet .leaf () () () ()

end RootBlob
