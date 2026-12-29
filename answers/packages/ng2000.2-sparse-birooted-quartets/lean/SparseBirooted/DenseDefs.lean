module

public import SparseBirooted.BalanceDefs
public import SparseBirooted.CostDefs

@[expose] public section

namespace SparseBirooted

variable {α : Type}

def block (x z : α) : List α → List (Quartet α)
  | [] => []
  | a :: rest => rest.map (fun b => ⟨x,z,a,b⟩) ++ block x z rest

def denseTaxa (L : List α) : Nat → List (α ⊕ Nat)
  | 0 => L.map Sum.inl
  | i+1 => .inr i :: denseTaxa L i

variable [DecidableEq α]

def ordinary (L : List α) (x y : α) : List α :=
  L.filter (fun a => decide (a ≠ x ∧ a ≠ y))

def denseInput (L : List α) (Q : List (Quartet α)) (x y : α) :
    Nat → List (Quartet (α ⊕ Nat))
  | 0 => Q.map (Quartet.map Sum.inl)
  | i+1 => block (.inl x) (.inr i) (ordinary (denseTaxa L i) (.inl x) (.inl y)) ++
      denseInput L Q x y i

def completeIncidence (L : List α) (Q : List (Quartet α)) (x y : α) : Prop :=
  ∀ u ∈ ordinary L x y, ∀ v ∈ ordinary L x y, u ≠ v → Adjacent x y u v Q

end SparseBirooted
