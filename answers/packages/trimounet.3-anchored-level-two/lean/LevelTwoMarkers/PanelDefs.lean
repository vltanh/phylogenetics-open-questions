module

public import LevelTwoMarkers.NoiseDefs

@[expose] public section

namespace LevelTwoMarkers

variable {L : Type} [DecidableEq L]

def wordOn (B : Finset L) (xs : List L) : Prop :=
  xs.Nodup ∧ ∀ x, x ∈ xs ↔ x ∈ B

def keepWord (q : Finset L) (xs : List L) : List L :=
  projectSide (fun x => decide (x ∈ q)) xs

/-- A marker entirely on the unknown side cannot orient its terminal cherry.
With an external label this model grants the full projected order. -/
def indist (B q : Finset L) (xs ys : List L) : Prop :=
  keepWord q xs = keepWord q ys ∨ (q ⊆ B ∧ ∃ t x y,
    keepWord q xs = t ++ [x,y] ∧ keepWord q ys = t ++ [y,x])

def Separates {Q : Type} (B : Finset L) (queries : Q → Finset L) : Prop :=
  ∀ xs ys, wordOn B xs → wordOn B ys → (∀ i, indist B (queries i) xs ys) → xs = ys

def visible (B q : Finset L) : Finset L :=
  if q ⊆ B then ∅ else B ∩ q

def Covers {Q : Type} (B : Finset L) (queries : Q → Finset L) : Prop :=
  ∀ pair ∈ eligiblePairs B, ∃ i, pair ∈ eligiblePairs (visible B (queries i))

end LevelTwoMarkers
