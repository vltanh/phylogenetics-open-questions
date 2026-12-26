module

public import MetricProjection.Grid

@[expose] public section

namespace MetricProjection.HyperWitness

/-- The two-letter alphabet is encoded by booleans: A=false, B=true. -/
def witnessSequences : Fin 5 → List Bool :=
  ![[false, true], [true, true], [true, false], [true], [false]]

def pairPatterns : Fin 10 → Fin 2 → Fin 5 :=
  ![![(canonicalIndex 0), (canonicalIndex 1)], ![(canonicalIndex 0), (canonicalIndex 2)], ![(canonicalIndex 0), (canonicalIndex 3)], ![(canonicalIndex 0), (canonicalIndex 4)], ![(canonicalIndex 1), (canonicalIndex 2)], ![(canonicalIndex 1), (canonicalIndex 3)], ![(canonicalIndex 1), (canonicalIndex 4)], ![(canonicalIndex 2), (canonicalIndex 3)], ![(canonicalIndex 2), (canonicalIndex 4)], ![(canonicalIndex 3), (canonicalIndex 4)]]

def pairValues : Fin 10 → ℚ :=
  ![1, 2, 1, 1, 1, 1, 2, 1, 1, 1]

def pairTables : Fin 10 → Array ℚ :=
  ![#[1, 1, 2, 1, 0, 1, 2, 1, 0],
    #[2, 1, 2, 1, 1, 1, 2, 1, 0],
    #[1, 2, 0, 0, 1, 0, 1, 0, 0],
    #[1, 2, 0, 1, 1, 0, 1, 0, 0],
    #[1, 2, 2, 1, 1, 1, 2, 1, 0],
    #[1, 2, 0, 0, 1, 0, 1, 0, 0],
    #[2, 2, 0, 1, 1, 0, 1, 0, 0],
    #[1, 2, 0, 1, 1, 0, 1, 0, 0],
    #[1, 2, 0, 0, 1, 0, 1, 0, 0],
    #[1, 1, 0, 1, 0, 0, 0, 0, 0]]

def pairPotential (p : Fin 10) (s : GridState 2 2) : ℚ :=
  (pairTables p)[3 * (s 0).val + 1 * (s 1).val]!

def pairPaths : Fin 10 → List (Move 2) :=
  ![[![true, true], ![true, true]],
    [![false, true], ![true, true], ![true, false]],
    [![true, false], ![true, true]],
    [![true, true], ![true, false]],
    [![true, true], ![true, true]],
    [![true, false], ![true, true]],
    [![true, false], ![true, true]],
    [![true, true], ![true, false]],
    [![true, false], ![true, true]],
    [![true, true]]]

def triplePatterns : Fin 10 → Fin 3 → Fin 5 :=
  ![![(canonicalIndex 0), (canonicalIndex 1), (canonicalIndex 2)], ![(canonicalIndex 0), (canonicalIndex 1), (canonicalIndex 3)], ![(canonicalIndex 0), (canonicalIndex 1), (canonicalIndex 4)], ![(canonicalIndex 0), (canonicalIndex 2), (canonicalIndex 3)], ![(canonicalIndex 0), (canonicalIndex 2), (canonicalIndex 4)], ![(canonicalIndex 0), (canonicalIndex 3), (canonicalIndex 4)], ![(canonicalIndex 1), (canonicalIndex 2), (canonicalIndex 3)], ![(canonicalIndex 1), (canonicalIndex 2), (canonicalIndex 4)], ![(canonicalIndex 1), (canonicalIndex 3), (canonicalIndex 4)], ![(canonicalIndex 2), (canonicalIndex 3), (canonicalIndex 4)]]

def tripleValues : Fin 10 → ℚ :=
  ![4, 3, 4, 4, 4, 4, 3, 4, 4, 4]

def tripleTables : Fin 10 → Array ℚ :=
  ![#[4, 4, 5, 4, 4, 4, 6, 4, 4, 3, 4, 4, 2, 2, 2, 4, 3, 2, 5, 5, 4, 4, 3, 2, 4, 2, 0],
    #[3, 5, 0, 2, 4, 0, 4, 4, 0, 2, 4, 0, 0, 2, 0, 2, 2, 0, 4, 4, 0, 2, 2, 0, 2, 0, 0],
    #[4, 5, 0, 4, 4, 0, 4, 4, 0, 4, 4, 0, 2, 2, 0, 3, 2, 0, 5, 4, 0, 3, 2, 0, 2, 0, 0],
    #[4, 6, 0, 4, 4, 0, 4, 4, 0, 2, 4, 0, 2, 3, 0, 2, 2, 0, 4, 4, 0, 3, 2, 0, 2, 0, 0],
    #[4, 6, 0, 2, 4, 0, 4, 4, 0, 4, 4, 0, 2, 3, 0, 3, 2, 0, 4, 4, 0, 2, 2, 0, 2, 0, 0],
    #[4, 4, 0, 4, 4, 0, 0, 0, 0, 2, 2, 0, 3, 2, 0, 0, 0, 0, 3, 2, 0, 2, 0, 0, 0, 0, 0],
    #[3, 5, 0, 4, 5, 0, 4, 4, 0, 2, 4, 0, 2, 3, 0, 2, 2, 0, 4, 4, 0, 3, 2, 0, 2, 0, 0],
    #[4, 5, 0, 4, 5, 0, 5, 4, 0, 4, 4, 0, 2, 3, 0, 3, 2, 0, 4, 4, 0, 2, 2, 0, 2, 0, 0],
    #[4, 4, 0, 5, 4, 0, 0, 0, 0, 2, 2, 0, 3, 2, 0, 0, 0, 0, 3, 2, 0, 2, 0, 0, 0, 0, 0],
    #[4, 4, 0, 4, 4, 0, 0, 0, 0, 2, 3, 0, 2, 2, 0, 0, 0, 0, 3, 2, 0, 2, 0, 0, 0, 0, 0]]

def triplePotential (p : Fin 10) (s : GridState 3 2) : ℚ :=
  (tripleTables p)[9 * (s 0).val + 3 * (s 1).val + 1 * (s 2).val]!

def triplePaths : Fin 10 → List (Move 3) :=
  ![[![true, true, true], ![true, true, true]],
    [![true, true, false], ![true, true, true]],
    [![true, true, true], ![true, true, false]],
    [![true, false, false], ![true, true, true], ![false, true, false]],
    [![false, true, false], ![true, true, true], ![true, false, false]],
    [![true, false, false], ![true, true, true]],
    [![true, true, true], ![true, true, false]],
    [![true, true, false], ![true, true, true]],
    [![true, false, false], ![true, true, true]],
    [![true, false, false], ![true, true, true]]]

end MetricProjection.HyperWitness
