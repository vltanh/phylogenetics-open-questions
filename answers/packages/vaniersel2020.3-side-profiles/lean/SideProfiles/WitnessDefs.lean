module

public import SideProfiles.Defs

@[expose] public section

namespace SideProfiles

/-- An undirected simple graph listed by its edges in either orientation. -/
def listedGraph {m : ℕ} (edges : List (Fin m × Fin m)) : SimpleGraph (Fin m) where
  Adj u v := u ≠ v ∧ ((u, v) ∈ edges ∨ (v, u) ∈ edges)
  symm := ⟨by
    intro u v h
    exact ⟨Ne.symm h.1, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance {m : ℕ} (edges : List (Fin m × Fin m)) : DecidableRel (listedGraph edges).Adj :=
  fun u v => inferInstanceAs (Decidable (u ≠ v ∧ ((u, v) ∈ edges ∨ (v, u) ∈ edges)))

/- Each edge list and taxon map uses the vertex order of its module
   construction in the manuscript. -/

def pairTwoAEdges : List (Fin 12 × Fin 12) :=
  [(0, 3), (0, 4), (0, 7), (1, 2), (1, 3), (1, 5), (2, 4), (2, 6),
   (3, 4), (7, 8), (7, 9), (8, 9), (8, 10), (9, 11)]

def pairTwoALeaves : Fin 4 → Fin 12 := ![5, 6, 10, 11]

def pairTwoAGraph : SimpleGraph (Fin 12) := listedGraph pairTwoAEdges

def pairTwoBEdges : List (Fin 12 × Fin 12) :=
  [(0, 1), (0, 2), (0, 5), (1, 2), (1, 3), (2, 4), (5, 8), (5, 9),
   (6, 7), (6, 8), (6, 10), (7, 9), (7, 11), (8, 9)]

def pairTwoBLeaves : Fin 4 → Fin 12 := ![3, 4, 10, 11]

def pairTwoBGraph : SimpleGraph (Fin 12) := listedGraph pairTwoBEdges

def pairThreeAEdges : List (Fin 14 × Fin 14) :=
  [(0, 4), (0, 5), (0, 9), (1, 2), (1, 4), (1, 6), (2, 3), (2, 7),
   (3, 5), (3, 8), (4, 5), (9, 10), (9, 11), (10, 11), (10, 12), (11, 13)]

def pairThreeALeaves : Fin 5 → Fin 14 := ![6, 7, 8, 12, 13]

def pairThreeAGraph : SimpleGraph (Fin 14) := listedGraph pairThreeAEdges

def pairThreeBEdges : List (Fin 14 × Fin 14) :=
  [(0, 1), (0, 3), (0, 7), (1, 2), (1, 4), (2, 3), (2, 5), (3, 6),
   (7, 10), (7, 11), (8, 9), (8, 10), (8, 12), (9, 11), (9, 13), (10, 11)]

def pairThreeBLeaves : Fin 5 → Fin 14 := ![4, 5, 6, 12, 13]

def pairThreeBGraph : SimpleGraph (Fin 14) := listedGraph pairThreeBEdges

def sixAEdges : List (Fin 20 × Fin 20) :=
  [(0, 1), (0, 2), (0, 17), (1, 2), (1, 3), (2, 4), (5, 6), (5, 7),
   (5, 18), (6, 7), (6, 8), (7, 9), (10, 11), (10, 12), (10, 19), (11, 12),
   (11, 13), (12, 14), (15, 17), (15, 18), (15, 19), (16, 17), (16, 18), (16, 19)]

def sixALeaves : Fin 6 → Fin 20 := ![3, 4, 8, 9, 13, 14]

def sixAGraph : SimpleGraph (Fin 20) := listedGraph sixAEdges

def sixBEdges : List (Fin 22 × Fin 22) :=
  [(0, 3), (0, 4), (0, 21), (1, 2), (1, 3), (1, 5), (2, 4), (2, 6),
   (3, 4), (7, 10), (7, 11), (7, 21), (8, 9), (8, 10), (8, 12), (9, 11),
   (9, 13), (10, 11), (14, 17), (14, 18), (14, 21), (15, 16), (15, 17), (15, 19),
   (16, 18), (16, 20), (17, 18)]

def sixBLeaves : Fin 6 → Fin 22 := ![5, 6, 12, 13, 19, 20]

def sixBGraph : SimpleGraph (Fin 22) := listedGraph sixBEdges

end SideProfiles
