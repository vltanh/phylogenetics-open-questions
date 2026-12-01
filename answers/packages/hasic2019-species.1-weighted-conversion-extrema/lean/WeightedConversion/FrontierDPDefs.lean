import WeightedConversion.FrontierDefs

namespace WeightedConversion
namespace Frontier

variable {α : Type*} [DecidableEq α]

/-- Native duplications needed to expand all live clades at a terminal species. -/
def leafNative (F : List (Tree α)) : ℕ := (F.map (fun G => G.size-1)).sum

/-- The exact bounded frontier recurrence. Its constructors are its leaf
case and all legal internal transitions; no cost oracle is a parameter.
The cap is checked at every state. Empty states cannot create a lineage. -/
inductive Schedule (cap : ℕ) (d l c : ℝ) :
    (S : Tree α) → List (Tree α) → ℕ → ℝ → Prop
  | leaf {a : α} {F : List (Tree α)} {k : ℕ} :
      (∀ G ∈ F, G.labels ⊆ (Tree.leaf a).labels) → k ≤ cap →
      Schedule cap d l c (.leaf a) F k (General.cellCost d l c (leafNative F) k)
  | split {A B : Tree α} {F J : List (Tree α)}
      {Ps Qs : List (Option (Tree α))} {k q r : ℕ} {vL vR : ℝ} :
      k ≤ cap → Cuts F J q → Routes A B J Ps Qs →
      (F = [] → k = 0 → r = 0) →
      Schedule cap d l c A (taskLive Ps) (taskDead Ps+r) vL →
      Schedule cap d l c B (taskLive Qs) (taskDead Qs+r) vR →
      Schedule cap d l c (.fork A B) F k
        (General.transitionCost d l c q k r+vL+vR)

/-- Values enumerated by the root recurrence, with the proven all-weight cap. -/
def DPValues (S G : Tree α) (d l c : ℝ) : Set ℝ :=
  {v | Schedule (2*G.size-1) d l c S [G] 0 v}

end Frontier
end WeightedConversion
