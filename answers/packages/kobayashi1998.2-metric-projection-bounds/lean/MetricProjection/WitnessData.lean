module

public import MetricProjection.Grid

@[expose] public section

namespace MetricProjection

open scoped BigOperators

/-- The two-letter alphabet is encoded by booleans: A=false, B=true. -/
def witnessSequences : Fin 5 → List Bool :=
  ![[false, true], [false, true, false], [true], [true, false, true], [true, false, false]]

def pairPatterns : Fin 10 → Fin 2 → Fin 5 :=
  ![![(canonicalIndex 0), (canonicalIndex 1)], ![(canonicalIndex 0), (canonicalIndex 2)], ![(canonicalIndex 0), (canonicalIndex 3)], ![(canonicalIndex 0), (canonicalIndex 4)], ![(canonicalIndex 1), (canonicalIndex 2)], ![(canonicalIndex 1), (canonicalIndex 3)], ![(canonicalIndex 1), (canonicalIndex 4)], ![(canonicalIndex 2), (canonicalIndex 3)], ![(canonicalIndex 2), (canonicalIndex 4)], ![(canonicalIndex 3), (canonicalIndex 4)]]

def pairValues : Fin 10 → ℚ :=
  ![1, 1, 1, 2, 2, 2, 2, 2, 2, 1]

def pairTables : Fin 10 → Array ℚ :=
  ![#[1, 2, 1, 2, 2, 1, 1, 1, 3, 2, 1, 0, 0, 0, 0, 0],
    #[1, 2, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
    #[1, 0, 1, 2, 2, 1, 0, 1, 3, 2, 1, 0, 0, 0, 0, 0],
    #[2, 1, 1, 2, 2, 2, 1, 1, 3, 2, 1, 0, 0, 0, 0, 0],
    #[2, 3, 0, 0, 1, 2, 0, 0, 1, 1, 0, 0, 1, 0, 0, 0],
    #[2, 1, 2, 3, 1, 2, 1, 2, 2, 1, 1, 1, 3, 2, 1, 0],
    #[2, 1, 2, 3, 1, 1, 1, 2, 2, 1, 0, 1, 3, 2, 1, 0],
    #[2, 1, 0, 1, 3, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[2, 2, 1, 1, 3, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[1, 2, 2, 3, 2, 1, 1, 2, 2, 2, 1, 1, 3, 2, 1, 0]]

def pairPotential (p : Fin 10) (s : GridState 2 3) : ℚ :=
  (pairTables p)[4 * (s 0).val + 1 * (s 1).val]!

def pairPaths : Fin 10 → List (Move 2) :=
  ![[![true, true], ![true, true], ![false, true]],
    [![true, false], ![true, true]],
    [![false, true], ![true, true], ![true, true]],
    [![false, true], ![true, true], ![true, true]],
    [![true, false], ![true, true], ![true, false]],
    [![false, true], ![true, true], ![true, true], ![true, false]],
    [![false, true], ![true, true], ![true, false], ![true, true]],
    [![false, true], ![false, true], ![true, true]],
    [![true, true], ![false, true], ![false, true]],
    [![true, true], ![true, true], ![true, true]]]

def triplePatterns : Fin 10 → Fin 3 → Fin 5 :=
  ![![(canonicalIndex 0), (canonicalIndex 1), (canonicalIndex 2)], ![(canonicalIndex 0), (canonicalIndex 1), (canonicalIndex 3)], ![(canonicalIndex 0), (canonicalIndex 1), (canonicalIndex 4)], ![(canonicalIndex 0), (canonicalIndex 2), (canonicalIndex 3)], ![(canonicalIndex 0), (canonicalIndex 2), (canonicalIndex 4)], ![(canonicalIndex 0), (canonicalIndex 3), (canonicalIndex 4)], ![(canonicalIndex 1), (canonicalIndex 2), (canonicalIndex 3)], ![(canonicalIndex 1), (canonicalIndex 2), (canonicalIndex 4)], ![(canonicalIndex 1), (canonicalIndex 3), (canonicalIndex 4)], ![(canonicalIndex 2), (canonicalIndex 3), (canonicalIndex 4)]]

def tripleValues : Fin 10 → ℚ :=
  ![4, 4, 6, 4, 6, 4, 6, 6, 5, 5]

def tripleTables : Fin 10 → Array ℚ :=
  ![#[4, 6, 0, 0, 4, 6, 0, 0, 4, 4, 0, 0, 4, 4, 0, 0, 4, 6, 0, 0, 2, 4, 0, 0, 2, 3, 0, 0, 2, 2, 0, 0, 6, 6, 0, 0, 4, 4, 0, 0, 3, 2, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[4, 2, 4, 6, 4, 4, 4, 6, 4, 2, 4, 4, 6, 4, 4, 4, 6, 4, 4, 6, 4, 4, 2, 4, 6, 4, 2, 3, 6, 4, 2, 2, 8, 6, 6, 6, 6, 6, 4, 4, 6, 4, 3, 2, 6, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[6, 4, 4, 6, 5, 4, 4, 6, 5, 3, 2, 4, 7, 5, 4, 4, 6, 6, 6, 6, 4, 4, 4, 4, 6, 4, 2, 3, 6, 5, 3, 2, 8, 6, 6, 6, 6, 5, 4, 4, 6, 4, 2, 2, 6, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[4, 2, 2, 4, 6, 4, 4, 4, 0, 0, 0, 0, 0, 0, 0, 0, 4, 2, 0, 2, 6, 4, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 6, 4, 2, 2, 6, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[6, 4, 4, 4, 7, 5, 4, 4, 0, 0, 0, 0, 0, 0, 0, 0, 4, 4, 2, 2, 6, 5, 3, 2, 0, 0, 0, 0, 0, 0, 0, 0, 6, 5, 3, 2, 6, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[4, 4, 4, 6, 4, 2, 2, 4, 6, 4, 4, 4, 7, 5, 4, 4, 5, 6, 6, 6, 6, 4, 4, 4, 4, 4, 2, 2, 6, 5, 3, 2, 7, 7, 6, 6, 7, 5, 4, 4, 6, 5, 3, 2, 6, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[6, 4, 4, 6, 8, 6, 6, 6, 0, 0, 0, 0, 0, 0, 0, 0, 4, 4, 2, 4, 6, 6, 4, 4, 0, 0, 0, 0, 0, 0, 0, 0, 6, 4, 2, 3, 6, 4, 3, 2, 0, 0, 0, 0, 0, 0, 0, 0, 6, 4, 2, 2, 6, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[6, 6, 6, 6, 8, 6, 6, 6, 0, 0, 0, 0, 0, 0, 0, 0, 4, 4, 4, 4, 6, 5, 4, 4, 0, 0, 0, 0, 0, 0, 0, 0, 6, 4, 2, 3, 6, 4, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 6, 5, 3, 2, 6, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[5, 6, 6, 8, 6, 4, 4, 6, 6, 6, 6, 6, 8, 6, 6, 6, 3, 4, 4, 6, 5, 4, 4, 6, 4, 4, 4, 4, 6, 5, 4, 4, 5, 5, 4, 6, 5, 3, 2, 4, 6, 4, 2, 3, 6, 4, 2, 2, 7, 7, 6, 6, 7, 5, 4, 4, 6, 5, 3, 2, 6, 4, 2, 0],
    #[5, 6, 6, 6, 6, 4, 4, 4, 4, 4, 2, 2, 6, 5, 3, 2, 7, 7, 6, 6, 7, 5, 4, 4, 6, 5, 3, 2, 6, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]

def triplePotential (p : Fin 10) (s : GridState 3 3) : ℚ :=
  (tripleTables p)[16 * (s 0).val + 4 * (s 1).val + 1 * (s 2).val]!

def triplePaths : Fin 10 → List (Move 3) :=
  ![[![true, true, false], ![true, true, true], ![false, true, false]],
    [![false, false, true], ![true, true, true], ![true, true, true], ![false, true, false]],
    [![false, false, true], ![true, true, true], ![false, true, false], ![true, true, true]],
    [![false, false, true], ![true, false, true], ![true, true, true]],
    [![false, false, true], ![true, false, true], ![true, true, true]],
    [![false, true, true], ![true, true, true], ![true, true, true]],
    [![false, false, true], ![true, false, true], ![true, true, true], ![true, false, false]],
    [![true, false, false], ![true, true, true], ![false, false, true], ![true, false, true]],
    [![true, false, false], ![true, true, true], ![true, true, true], ![false, true, true]],
    [![true, true, true], ![false, true, true], ![false, true, true]]]

end MetricProjection
