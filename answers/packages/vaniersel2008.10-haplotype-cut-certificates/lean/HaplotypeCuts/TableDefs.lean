module

public import HaplotypeCuts.GraphDefs

@[expose] public section

namespace HaplotypeCuts

/-- Selection from a nonempty finite input, for instance by a fixed scan order. -/
abbrev Pick (α : Type*) := ∀ s : Finset α, s.Nonempty → ↥s

structure Table (J : Type*) where
  scope : Vertices J
  data : Finset (Vertices J × ℕ)

abbrev Tables (J : Type*) := Multiset (Table J)

variable {J : Type*}

def Fits (V : Vertices J) (E : Edges J) (W : Tables J) : Prop :=
  ∀ t ∈ W, t.scope ⊆ V ∧ (t.scope.card ≤ 1 ∨ t.scope ∈ E)

variable [Fintype J]

def tabulate (N : Vertices J) (f : Vertices J → ℕ) : Table J :=
  ⟨N, N.powerset.image fun X => (X, f X)⟩

def charge (X : Vertices J) (t : Table J) : ℕ :=
  ∑ p ∈ t.data, if p.1 = X ∩ t.scope then p.2 else 0

def total (W : Tables J) (X : Vertices J) : ℕ := (W.map (charge X)).sum

def touching (W : Tables J) (v : Haplotype J) := W.filter fun t => v ∈ t.scope

def separate (W : Tables J) (v : Haplotype J) := W.filter fun t => v ∉ t.scope

def contract (E : Edges J) (W : Tables J) (v : Haplotype J) : Tables J :=
  let U := touching W v
  tabulate (neighbors E v) (fun X => min (total U X) (total U (insert v X))) ::ₘ separate W v

/-- Minimize tables by eliminating a vertex of degree at most two.
Each step stores the minimum on the neighbor set, then reconstructs a minimizing choice. -/
def minimize (pick : Pick (Haplotype J)) (V : Vertices J) (E : Edges J)
    (W : Tables J) : Vertices J :=
  if h : (fringe V E).Nonempty then
    let v := (pick (fringe V E) h).val
    let X := minimize pick (V.erase v) (fill E v) (contract E W v)
    if total W X ≤ total W (insert v X) then X else insert v X
  else ∅
termination_by V.card
decreasing_by
  exact Finset.card_erase_lt_of_mem (Finset.mem_filter.mp (pick (fringe V E) h).property).1

end HaplotypeCuts
