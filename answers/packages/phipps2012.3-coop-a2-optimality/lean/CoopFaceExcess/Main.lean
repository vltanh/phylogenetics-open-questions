import Mathlib



namespace CoopFaceExcess

open scoped BigOperators

abbrev Vertex := ℕ

structure Edge where
  left : Vertex
  right : Vertex
  weight : ℕ
  deriving DecidableEq

abbrev Graph := List Edge

def vertices (G : Graph) : Finset Vertex :=
  (G.flatMap fun e => [e.left, e.right]).toFinset

def Link (G : Graph) (x y : Vertex) (w : ℕ) : Prop :=
  ∃ e ∈ G, e.weight = w ∧
    ((e.left = x ∧ e.right = y) ∨ (e.left = y ∧ e.right = x))

inductive WalkWeight (G : Graph) : Vertex → Vertex → ℕ → Prop
  | nil (x : Vertex) : WalkWeight G x x 0
  | cons {x y z : Vertex} {w w' : ℕ} :
      Link G x y w → WalkWeight G y z w' → WalkWeight G x z (w + w')

def IsDistance (G : Graph) (x y : Vertex) (w : ℕ) : Prop :=
  IsLeast {l | WalkWeight G x y l} w

def faceCount (G : Graph) : ℕ := G.length + 1 - (vertices G).card

def splitGaps : Fin 12 → ℕ × ℕ :=
  ![(0, 5), (0, 7), (1, 3), (1, 4), (1, 5), (2, 4),
    (2, 5), (2, 6), (3, 6), (3, 7), (5, 7), (5, 8)]

def splitWeights : Fin 12 → ℕ := ![3, 11, 11, 1, 6, 5, 6, 1, 5, 6, 1, 6]

def originalSide (i : Fin 12) (x : Fin 9) : Bool :=
  decide ((splitGaps i).1 < x.val ∧ x.val ≤ (splitGaps i).2)

def metric (x y : Fin 9) : ℕ :=
  ∑ i, if originalSide i x ≠ originalSide i y then splitWeights i else 0

def onArc (x y z : ℕ) : Prop :=
  if x < y then x < z ∧ z < y else x < z ∨ z < y

instance (x y z : ℕ) : Decidable (onArc x y z) := by
  unfold onArc
  split <;> infer_instance

def gapSet (i : Fin 12) : Finset ℕ := {(splitGaps i).1, (splitGaps i).2}

def Cross (i j : Fin 12) : Prop :=
  Disjoint (gapSet i) (gapSet j) ∧
  decide (onArc (splitGaps i).1 (splitGaps i).2 (splitGaps j).1) ≠
    decide (onArc (splitGaps i).1 (splitGaps i).2 (splitGaps j).2)

instance (i j : Fin 12) : Decidable (Cross i j) := by unfold Cross; infer_instance

def Incident (i j : Fin 12) : Prop := Cross i j ∨ ¬ Disjoint (gapSet i) (gapSet j)

instance (i j : Fin 12) : Decidable (Incident i j) := by unfold Incident; infer_instance

def endpointPositions : Fin 12 → ℕ × ℕ :=
  ![(4, 42), (2, 60), (12, 24), (10, 34), (8, 40), (20, 32),
    (18, 38), (16, 52), (28, 50), (26, 58), (46, 56), (44, 64)]

def endpoints (i : Fin 12) : Finset ℕ :=
  {(endpointPositions i).1, (endpointPositions i).2}

def extendedSide (i : Fin 12) (x : ℕ) : Bool :=
  decide (onArc (endpointPositions i).1 (endpointPositions i).2 x)

def extendedMetric (x y : ℕ) : ℕ :=
  ∑ i, if extendedSide i x ≠ extendedSide i y then splitWeights i else 0

def partition : Finset ℕ := {6, 17, 39, 59}

def admissible (Q : Finset ℕ) : Prop :=
  Q.Nonempty ∧
  (∀ x ∈ Q, x < 66 ∧ ∀ i, x ∉ endpoints i) ∧
  ∀ l ∈ Q, ∀ r ∈ Q, (∀ x ∈ Q, ¬ onArc l r x) →
    ∀ i j : Fin 12, i ≠ j →
      (∃ x ∈ endpoints i, onArc l r x) →
      (∃ y ∈ endpoints j, onArc l r y) → Incident i j

instance (Q : Finset ℕ) : Decidable (admissible Q) := by
  unfold admissible
  infer_instance

def endpointLabels : Fin 24 → Fin 12 :=
  ![1, 0, 4, 3, 2, 7, 6, 5, 2, 9, 8, 5, 3, 6, 4, 0, 11, 10, 8, 7, 10, 9, 1, 11]

def labelAt (j : ℕ) : Fin 12 :=
  endpointLabels ⟨j % 24, Nat.mod_lt _ (by decide)⟩

def greedyScan : List ℕ :=
  ((List.range 24).foldl (fun (state : List ℕ × List (Fin 12)) k =>
    let j := k + 6
    let next := labelAt j
    if state.2.any (fun i => decide (¬ Incident i next)) then
      (state.1 ++ [(j - 1) % 24], [next])
    else
      (state.1, next :: state.2)) ([5], [])).1

def cycleEdges (cycle : List Vertex) (W : List ℕ) : Graph :=
  let through := cycle.tail ++ cycle.take 1
  (List.zip (List.zip cycle through) W).map fun ((u, v), w) => ⟨u, v, w⟩

def a2Cycle : List Vertex := [0, 1, 2, 9, 3, 4, 5, 10, 6, 7, 11, 8]

def a2Positions : Fin 12 → ℕ := ![0, 6, 14, 22, 30, 36, 48, 54, 62, 17, 39, 59]

def a2Outer : Graph := cycleEdges a2Cycle [14, 18, 1, 11, 22, 6, 6, 16, 6, 7, 11, 6]

def a2Inner : Graph := [⟨1, 12, 7⟩, ⟨9, 12, 12⟩, ⟨10, 12, 11⟩, ⟨11, 1, 9⟩]

def a2 : Graph := a2Outer ++ a2Inner

def referenceCycle : List Vertex := List.range 10

def alternative : Graph :=
  cycleEdges referenceCycle [14, 6, 12, 12, 22, 6, 22, 6, 18, 6] ++
    [⟨1, 8, 16⟩, ⟨2, 6, 18⟩]

def referenceTaxon : Fin 9 → Vertex := ![0, 1, 3, 4, 5, 6, 7, 8, 9]

def boundaryWeight (x y : ℕ) : ℕ :=
  ∑ i, ((endpoints i).filter (onArc x y)).card * splitWeights i

def a2Potentials : Fin 9 → List ℕ := ![
  [0, 14, 32, 44, 44, 38, 30, 24, 6, 33, 32, 17, 21],
  [14, 0, 18, 30, 30, 24, 22, 16, 20, 19, 18, 9, 7],
  [32, 18, 0, 12, 34, 30, 40, 34, 38, 1, 24, 27, 13],
  [44, 30, 12, 0, 22, 28, 50, 46, 50, 11, 34, 39, 23],
  [44, 30, 34, 22, 0, 6, 28, 34, 50, 33, 12, 39, 23],
  [38, 24, 30, 28, 6, 0, 22, 28, 44, 29, 6, 33, 17],
  [30, 22, 40, 50, 28, 22, 0, 6, 24, 39, 16, 13, 27],
  [24, 16, 34, 46, 34, 28, 6, 0, 18, 35, 22, 7, 23],
  [6, 20, 38, 50, 50, 44, 24, 18, 0, 39, 38, 11, 27]]

def a2Paths : Fin 9 → List (List (ℕ × ℕ)) := ![
  [[], [(1, 14)], [(1, 14), (2, 18)], [(1, 14), (2, 18), (9, 1), (3, 11)], [(1, 14), (12, 7), (10, 11), (5, 6), (4, 6)], [(1, 14), (12, 7), (10, 11), (5, 6)], [(8, 6), (11, 11), (7, 7), (6, 6)], [(8, 6), (11, 11), (7, 7)], [(8, 6)]],
  [[(0, 14)], [], [(2, 18)], [(2, 18), (9, 1), (3, 11)], [(12, 7), (10, 11), (5, 6), (4, 6)], [(12, 7), (10, 11), (5, 6)], [(11, 9), (7, 7), (6, 6)], [(11, 9), (7, 7)], [(0, 14), (8, 6)]],
  [[(1, 18), (0, 14)], [(1, 18)], [], [(9, 1), (3, 11)], [(9, 1), (3, 11), (4, 22)], [(9, 1), (12, 12), (10, 11), (5, 6)], [(9, 1), (12, 12), (10, 11), (6, 16)], [(1, 18), (11, 9), (7, 7)], [(1, 18), (11, 9), (8, 11)]],
  [[(9, 11), (12, 12), (1, 7), (0, 14)], [(9, 11), (12, 12), (1, 7)], [(9, 11), (2, 1)], [], [(4, 22)], [(4, 22), (5, 6)], [(4, 22), (5, 6), (10, 6), (6, 16)], [(9, 11), (12, 12), (1, 7), (11, 9), (7, 7)], [(9, 11), (12, 12), (1, 7), (11, 9), (8, 11)]],
  [[(5, 6), (10, 6), (12, 11), (1, 7), (0, 14)], [(5, 6), (10, 6), (12, 11), (1, 7)], [(3, 22), (9, 11), (2, 1)], [(3, 22)], [], [(5, 6)], [(5, 6), (10, 6), (6, 16)], [(5, 6), (10, 6), (6, 16), (7, 6)], [(5, 6), (10, 6), (12, 11), (1, 7), (11, 9), (8, 11)]],
  [[(10, 6), (12, 11), (1, 7), (0, 14)], [(10, 6), (12, 11), (1, 7)], [(10, 6), (12, 11), (9, 12), (2, 1)], [(4, 6), (3, 22)], [(4, 6)], [], [(10, 6), (6, 16)], [(10, 6), (6, 16), (7, 6)], [(10, 6), (12, 11), (1, 7), (11, 9), (8, 11)]],
  [[(7, 6), (11, 7), (8, 11), (0, 6)], [(7, 6), (11, 7), (1, 9)], [(7, 6), (11, 7), (1, 9), (2, 18)], [(10, 16), (12, 11), (9, 12), (3, 11)], [(10, 16), (5, 6), (4, 6)], [(10, 16), (5, 6)], [], [(7, 6)], [(7, 6), (11, 7), (8, 11)]],
  [[(11, 7), (8, 11), (0, 6)], [(11, 7), (1, 9)], [(11, 7), (1, 9), (2, 18)], [(11, 7), (1, 9), (2, 18), (9, 1), (3, 11)], [(6, 6), (10, 16), (5, 6), (4, 6)], [(6, 6), (10, 16), (5, 6)], [(6, 6)], [], [(11, 7), (8, 11)]],
  [[(0, 6)], [(11, 11), (1, 9)], [(11, 11), (1, 9), (2, 18)], [(11, 11), (1, 9), (2, 18), (9, 1), (3, 11)], [(11, 11), (1, 9), (12, 7), (10, 11), (5, 6), (4, 6)], [(11, 11), (1, 9), (12, 7), (10, 11), (5, 6)], [(11, 11), (7, 7), (6, 6)], [(11, 11), (7, 7)], []]]

def alternativePotentials : Fin 9 → List ℕ := ![
  [0, 14, 20, 32, 44, 44, 38, 30, 24, 6],
  [14, 0, 6, 18, 30, 30, 24, 22, 16, 20],
  [32, 18, 12, 0, 12, 34, 30, 40, 34, 38],
  [44, 30, 24, 12, 0, 22, 28, 50, 46, 50],
  [44, 30, 24, 34, 22, 0, 6, 28, 34, 50],
  [38, 24, 18, 30, 28, 6, 0, 22, 28, 44],
  [30, 22, 28, 40, 50, 28, 22, 0, 6, 24],
  [24, 16, 22, 34, 46, 34, 28, 6, 0, 18],
  [6, 20, 26, 38, 50, 50, 44, 24, 18, 0]]

def alternativePaths : Fin 9 → List (List (ℕ × ℕ)) := ![
  [[], [(1, 14)], [(1, 14), (2, 6), (3, 12)], [(1, 14), (2, 6), (3, 12), (4, 12)], [(1, 14), (2, 6), (6, 18), (5, 6)], [(1, 14), (2, 6), (6, 18)], [(9, 6), (8, 18), (7, 6)], [(9, 6), (8, 18)], [(9, 6)]],
  [[(0, 14)], [], [(2, 6), (3, 12)], [(2, 6), (3, 12), (4, 12)], [(2, 6), (6, 18), (5, 6)], [(2, 6), (6, 18)], [(8, 16), (7, 6)], [(8, 16)], [(0, 14), (9, 6)]],
  [[(2, 12), (1, 6), (0, 14)], [(2, 12), (1, 6)], [], [(4, 12)], [(4, 12), (5, 22)], [(2, 12), (6, 18)], [(2, 12), (1, 6), (8, 16), (7, 6)], [(2, 12), (1, 6), (8, 16)], [(2, 12), (1, 6), (0, 14), (9, 6)]],
  [[(3, 12), (2, 12), (1, 6), (0, 14)], [(3, 12), (2, 12), (1, 6)], [(3, 12)], [], [(5, 22)], [(5, 22), (6, 6)], [(5, 22), (6, 6), (7, 22)], [(3, 12), (2, 12), (1, 6), (8, 16)], [(3, 12), (2, 12), (1, 6), (0, 14), (9, 6)]],
  [[(6, 6), (2, 18), (1, 6), (0, 14)], [(6, 6), (2, 18), (1, 6)], [(4, 22), (3, 12)], [(4, 22)], [], [(6, 6)], [(6, 6), (7, 22)], [(6, 6), (7, 22), (8, 6)], [(6, 6), (2, 18), (1, 6), (0, 14), (9, 6)]],
  [[(2, 18), (1, 6), (0, 14)], [(2, 18), (1, 6)], [(2, 18), (3, 12)], [(5, 6), (4, 22)], [(5, 6)], [], [(7, 22)], [(7, 22), (8, 6)], [(2, 18), (1, 6), (0, 14), (9, 6)]],
  [[(8, 6), (9, 18), (0, 6)], [(8, 6), (1, 16)], [(8, 6), (1, 16), (2, 6), (3, 12)], [(6, 22), (5, 6), (4, 22)], [(6, 22), (5, 6)], [(6, 22)], [], [(8, 6)], [(8, 6), (9, 18)]],
  [[(9, 18), (0, 6)], [(1, 16)], [(1, 16), (2, 6), (3, 12)], [(1, 16), (2, 6), (3, 12), (4, 12)], [(7, 6), (6, 22), (5, 6)], [(7, 6), (6, 22)], [(7, 6)], [], [(9, 18)]],
  [[(0, 6)], [(0, 6), (1, 14)], [(0, 6), (1, 14), (2, 6), (3, 12)], [(0, 6), (1, 14), (2, 6), (3, 12), (4, 12)], [(0, 6), (1, 14), (2, 6), (6, 18), (5, 6)], [(0, 6), (1, 14), (2, 6), (6, 18)], [(8, 18), (7, 6)], [(8, 18)], []]]

def interiorPotentials : Fin 4 → List ℕ := ![
  [999, 0, 999, 999, 999, 999, 999, 999, 999, 19, 18, 9, 7],
  [999, 19, 999, 999, 999, 999, 999, 999, 999, 0, 23, 28, 12],
  [999, 18, 999, 999, 999, 999, 999, 999, 999, 23, 0, 27, 11],
  [999, 9, 999, 999, 999, 999, 999, 999, 999, 28, 27, 0, 16]]

def interiorPaths : Fin 4 → List (List (ℕ × ℕ)) := ![
  [[], [(12, 7), (9, 12)], [(12, 7), (10, 11)], [(11, 9)]],
  [[(12, 12), (1, 7)], [], [(12, 12), (10, 11)], [(12, 12), (1, 7), (11, 9)]],
  [[(12, 11), (1, 7)], [(12, 11), (9, 12)], [], [(12, 11), (1, 7), (11, 9)]],
  [[(1, 9)], [(1, 9), (12, 7), (9, 12)], [(1, 9), (12, 7), (10, 11)], []]]

def deletionCertificate : Fin 16 → Fin 9 × Fin 9 × List ℕ := ![
  (0, 1, [0, 26, 44, 56, 56, 50, 30, 24, 6, 45, 44, 17, 33]),
  (0, 2, [0, 14, 34, 44, 44, 38, 30, 24, 6, 33, 32, 17, 21]),
  (2, 3, [32, 18, 0, 48, 48, 42, 40, 34, 38, 37, 36, 27, 25]),
  (0, 3, [0, 14, 32, 66, 44, 38, 30, 24, 6, 33, 32, 17, 21]),
  (2, 4, [32, 18, 0, 12, 36, 30, 40, 34, 38, 1, 24, 27, 13]),
  (0, 4, [0, 14, 32, 44, 66, 38, 30, 24, 6, 33, 32, 17, 21]),
  (0, 4, [0, 14, 32, 44, 66, 72, 30, 24, 6, 33, 32, 17, 21]),
  (3, 6, [44, 30, 12, 0, 22, 28, 52, 46, 50, 11, 34, 39, 23]),
  (0, 6, [0, 14, 32, 44, 44, 38, 48, 24, 6, 33, 32, 17, 21]),
  (0, 6, [0, 14, 32, 44, 44, 38, 48, 54, 6, 33, 32, 17, 21]),
  (0, 6, [0, 14, 32, 44, 44, 38, 36, 30, 6, 33, 32, 23, 21]),
  (0, 6, [0, 14, 32, 44, 44, 38, 36, 30, 34, 33, 32, 23, 21]),
  (0, 4, [0, 14, 32, 44, 58, 52, 30, 24, 6, 33, 46, 17, 45]),
  (2, 5, [32, 18, 0, 12, 34, 40, 40, 34, 38, 1, 36, 27, 25]),
  (0, 4, [0, 14, 32, 44, 58, 52, 30, 24, 6, 33, 46, 17, 21]),
  (1, 6, [14, 0, 18, 30, 30, 24, 34, 38, 20, 19, 18, 31, 7])]

def edgeAvailable (G : Graph) (x y w : ℕ) : Bool :=
  G.any fun e => decide (e.weight = w ∧
    ((e.left = x ∧ e.right = y) ∨ (e.left = y ∧ e.right = x)))

private theorem available_sound {G : Graph} {x y w : ℕ} (h : edgeAvailable G x y w) :
    Link G x y w := by
  obtain ⟨e, he, hmatch⟩ := List.any_eq_true.mp h
  exact ⟨e, he, of_decide_eq_true hmatch⟩

def walkCertificate (G : Graph) (x y w : ℕ) : List (ℕ × ℕ) → Bool
  | [] => decide (x = y ∧ w = 0)
  | (z, edgeWeight) :: rest =>
    edgeAvailable G x z edgeWeight && decide (edgeWeight ≤ w) &&
      walkCertificate G z y (w - edgeWeight) rest

private theorem walk_certificate_sound {G : Graph} {x y w : ℕ} {path : List (ℕ × ℕ)}
    (h : walkCertificate G x y w path) : WalkWeight G x y w := by
  induction path generalizing x w with
  | nil =>
    obtain ⟨rfl, rfl⟩ := of_decide_eq_true h
    exact .nil x
  | cons step rest ih =>
    obtain ⟨z, edgeWeight⟩ := step
    simp only [walkCertificate, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hLink, hWeight⟩, hRest⟩ := h
    have hw := WalkWeight.cons (available_sound hLink) (ih hRest)
    simpa only [Nat.add_sub_of_le hWeight] using hw

def potential (values : List ℕ) (x : ℕ) : ℕ := values[x]?.getD 0

def feasiblePotential (G : Graph) (values : List ℕ) : Bool :=
  G.all fun e => decide
    (potential values e.right ≤ potential values e.left + e.weight ∧
     potential values e.left ≤ potential values e.right + e.weight)

private theorem walk_lower_bound {G : Graph} {values : List ℕ}
    (h : feasiblePotential G values) {x y w : ℕ} (walk : WalkWeight G x y w) :
    potential values y ≤ potential values x + w := by
  induction walk with
  | nil => simp
  | @cons a b c wt wr hLink hWalk ih =>
    obtain ⟨e, he, rfl, hEnds⟩ := hLink
    have hBoth := of_decide_eq_true (List.all_eq_true.mp h e he)
    have hEdge : potential values b ≤ potential values a + e.weight := by
      rcases hEnds with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hBoth.1
      · exact hBoth.2
    omega

def distanceCertificate (G : Graph) (values : List ℕ) (x y w : ℕ)
    (path : List (ℕ × ℕ)) : Bool :=
  walkCertificate G x y w path && feasiblePotential G values &&
    decide (potential values x = 0 ∧ potential values y = w)

private theorem distance_certificate_sound {G : Graph} {values : List ℕ} {x y w : ℕ}
    {path : List (ℕ × ℕ)} (h : distanceCertificate G values x y w path) :
    IsDistance G x y w := by
  simp only [distanceCertificate, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hWalk, hPotential⟩, hZero, hTarget⟩ := h
  refine ⟨walk_certificate_sound hWalk, ?_⟩
  intro z walk
  have bound := walk_lower_bound hPotential walk
  omega

set_option maxRecDepth 12000
set_option maxHeartbeats 10000000

theorem realize_same_metric (i j : Fin 9) :
    IsDistance a2 i.val j.val (metric i j) ∧
    IsDistance alternative (referenceTaxon i) (referenceTaxon j) (metric i j) := by
  have cert : ∀ i j : Fin 9,
      distanceCertificate a2 (a2Potentials i) i.val j.val (metric i j)
        ((a2Paths i)[j.val]?.getD []) &&
      distanceCertificate alternative (alternativePotentials i)
        (referenceTaxon i) (referenceTaxon j) (metric i j)
        ((alternativePaths i)[j.val]?.getD []) := by decide +kernel
  have checked := cert i j
  simp only [Bool.and_eq_true] at checked
  exact ⟨distance_certificate_sound checked.1, distance_certificate_sound checked.2⟩

theorem no_edge_pruning (e : Edge) (he : e ∈ a2) :
    ∃ i j : Fin 9, ¬ IsDistance (a2.filter (· ≠ e)) i.val j.val (metric i j) := by
  have cert : ∀ k : Fin a2.length,
      let e := a2[k.val]
      let i := (deletionCertificate k).1
      let j := (deletionCertificate k).2.1
      let values := (deletionCertificate k).2.2
      feasiblePotential (a2.filter (· ≠ e)) values &&
        decide (potential values i.val + metric i j < potential values j.val) := by
    decide +kernel
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp he
  let i := (deletionCertificate ⟨k, hk⟩).1
  let j := (deletionCertificate ⟨k, hk⟩).2.1
  refine ⟨i, j, ?_⟩
  intro hDistance
  have checked := cert ⟨k, hk⟩
  simp only [Bool.and_eq_true] at checked
  have bound := walk_lower_bound checked.1 hDistance.1
  exact (not_lt_of_ge bound) (of_decide_eq_true checked.2)

def interiorTaxon : Fin 4 → Fin 12 := ![1, 9, 10, 11]

theorem source_construction :
    (∀ e ∈ a2Outer, ∃ (u v : Fin 12), u.val = e.left ∧ v.val = e.right ∧
      e.weight = boundaryWeight (a2Positions u) (a2Positions v)) ∧
    (∀ (u v : Fin 12), a2Positions u ∈ partition → a2Positions v ∈ partition →
      IsDistance a2Inner u.val v.val (extendedMetric (a2Positions u) (a2Positions v))) := by
  have outer : ∀ k : Fin a2Outer.length,
      let e := a2Outer[k.val]
      ∃ u v : Fin 12, u.val = e.left ∧ v.val = e.right ∧
        e.weight = boundaryWeight (a2Positions u) (a2Positions v) := by decide +kernel
  have in_partition : ∀ u : Fin 12, a2Positions u ∈ partition →
      ∃ i : Fin 4, interiorTaxon i = u := by decide +kernel
  have inner : ∀ i j : Fin 4,
      let u := interiorTaxon i
      let v := interiorTaxon j
      distanceCertificate a2Inner (interiorPotentials i) u.val v.val
        (extendedMetric (a2Positions u) (a2Positions v))
        ((interiorPaths i)[j.val]?.getD []) := by decide +kernel
  refine ⟨?_, ?_⟩
  · intro e he
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp he
    exact outer ⟨k, hk⟩
  · intro u v hu hv
    obtain ⟨i, rfl⟩ := in_partition u hu
    obtain ⟨j, rfl⟩ := in_partition v hv
    exact distance_certificate_sound (inner i j)

theorem face_counts : faceCount a2 = 4 ∧ faceCount alternative = 3 := by decide +kernel

theorem greedy_scan : greedyScan = [5, 13, 21, 1] := by decide +kernel

private theorem consecutive_without_cut {Q : Finset ℕ} (hn : Q.Nonempty) {x y : ℕ}
    (hxy : x < y) (hx : x ∉ Q) (hy : y ∉ Q)
    (hNoCut : ∀ z ∈ Q, ¬ (x < z ∧ z < y)) :
    ∃ l ∈ Q, ∃ r ∈ Q, (∀ z ∈ Q, ¬ onArc l r z) ∧ onArc l r x ∧ onArc l r y := by
  let low := Q.filter (· < x)
  let high := Q.filter (y < ·)
  have side (z : ℕ) (hz : z ∈ Q) : z < x ∨ y < z := by
    have hzx : z ≠ x := fun h => hx (h ▸ hz)
    have hzy : z ≠ y := fun h => hy (h ▸ hz)
    have hh := hNoCut z hz
    omega
  by_cases hLow : low.Nonempty
  · let l := low.max' hLow
    have hLeft : l ∈ Q ∧ l < x := Finset.mem_filter.mp (Finset.max'_mem low hLow)
    by_cases hHigh : high.Nonempty
    · let r := high.min' hHigh
      have hRight : r ∈ Q ∧ y < r := Finset.mem_filter.mp (Finset.min'_mem high hHigh)
      have hlr : l < r := by omega
      refine ⟨l, hLeft.1, r, hRight.1, ?_, ?_, ?_⟩
      · intro z hz
        rw [onArc, ite_eq_left hlr]
        rcases side z hz with hzLow | hzHigh
        · have bound := Finset.le_max' low z (Finset.mem_filter.mpr ⟨hz, hzLow⟩)
          omega
        · have bound := Finset.min'_le high z (Finset.mem_filter.mpr ⟨hz, hzHigh⟩)
          omega
      · rw [onArc, ite_eq_left hlr]
        omega
      · rw [onArc, ite_eq_left hlr]
        omega
    · let r := Q.min' hn
      have hRight : r ∈ Q := Finset.min'_mem Q hn
      have hlr : ¬ l < r := not_lt_of_ge (Finset.min'_le Q l hLeft.1)
      refine ⟨l, hLeft.1, r, hRight, ?_, ?_, ?_⟩
      · intro z hz
        rw [onArc, ite_eq_right hlr]
        have hS := side z hz
        have hzr := Finset.min'_le Q z hz
        have hzLow : z < x := hS.resolve_right fun h =>
          hHigh ⟨z, Finset.mem_filter.mpr ⟨hz, h⟩⟩
        have bound := Finset.le_max' low z (Finset.mem_filter.mpr ⟨hz, hzLow⟩)
        omega
      · rw [onArc, ite_eq_right hlr]
        omega
      · rw [onArc, ite_eq_right hlr]
        omega
  · let l := Q.max' hn
    have hLeft : l ∈ Q := Finset.max'_mem Q hn
    have hHigh : high.Nonempty := by
      refine ⟨l, Finset.mem_filter.mpr ⟨hLeft, ?_⟩⟩
      exact (side l hLeft).resolve_left fun h => hLow ⟨l, Finset.mem_filter.mpr ⟨hLeft, h⟩⟩
    let r := high.min' hHigh
    have hRight : r ∈ Q ∧ y < r := Finset.mem_filter.mp (Finset.min'_mem high hHigh)
    have hlr : ¬ l < r := not_lt_of_ge (Finset.le_max' Q r hRight.1)
    refine ⟨l, hLeft, r, hRight.1, ?_, ?_, ?_⟩
    · intro z hz
      rw [onArc, ite_eq_right hlr]
      have hzl := Finset.le_max' Q z hz
      have hzHigh : y < z := (side z hz).resolve_left fun h =>
        hLow ⟨z, Finset.mem_filter.mpr ⟨hz, h⟩⟩
      have bound := Finset.min'_le high z (Finset.mem_filter.mpr ⟨hz, hzHigh⟩)
      omega
    · rw [onArc, ite_eq_right hlr]
      omega
    · rw [onArc, ite_eq_right hlr]
      omega

private theorem cut_between_nonincident {Q : Finset ℕ} (hQ : admissible Q)
    {i j : Fin 12} {x y : ℕ} (hne : i ≠ j) (hNoInc : ¬ Incident i j)
    (hx : x ∈ endpoints i) (hy : y ∈ endpoints j) (hxy : x < y) :
    ∃ z ∈ Q, x < z ∧ z < y := by
  by_contra hNoCut
  have hxQ : x ∉ Q := fun h => (hQ.2.1 x h).2 i hx
  have hyQ : y ∉ Q := fun h => (hQ.2.1 y h).2 j hy
  obtain ⟨l, hl, r, hr, hEmpty, hlx, hly⟩ :=
    consecutive_without_cut hQ.1 hxy hxQ hyQ
      (fun z hz h => hNoCut ⟨z, hz, h⟩)
  exact hNoInc (hQ.2.2 l hl r hr hEmpty i j hne ⟨x, hx, hlx⟩ ⟨y, hy, hly⟩)

theorem incompatibility_component :
    (∀ j, Relation.ReflTransGen Cross 0 j) ∧ ¬ Incident 1 4 := by
  refine ⟨?_, by decide⟩
  have h7 : Relation.ReflTransGen Cross 0 7 := .single (by decide)
  have h8 : Relation.ReflTransGen Cross 0 8 := .single (by decide)
  have h9 : Relation.ReflTransGen Cross 0 9 := .single (by decide)
  have h2 : Relation.ReflTransGen Cross 0 2 := h7.tail (by decide)
  have h3 : Relation.ReflTransGen Cross 0 3 := h7.tail (by decide)
  have h4 : Relation.ReflTransGen Cross 0 4 := h7.tail (by decide)
  have h10 : Relation.ReflTransGen Cross 0 10 := h7.tail (by decide)
  have h11 : Relation.ReflTransGen Cross 0 11 := h7.tail (by decide)
  have h5 : Relation.ReflTransGen Cross 0 5 := h8.tail (by decide)
  have h6 : Relation.ReflTransGen Cross 0 6 := h8.tail (by decide)
  have h1 : Relation.ReflTransGen Cross 0 1 := h11.tail (by decide)
  intro j
  fin_cases j
  exacts [.refl, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]

theorem minimum_greedy_partition :
    admissible partition ∧ (∀ Q, admissible Q → partition.card ≤ Q.card) ∧
    greedyScan = [5, 13, 21, 1] := by
  refine ⟨by decide +kernel, ?_, greedy_scan⟩
  intro Q hQ
  obtain ⟨a, ha, haL, haR⟩ := cut_between_nonincident hQ (i := 1) (j := 4)
    (x := 2) (y := 8) (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨b, hb, hbL, hbR⟩ := cut_between_nonincident hQ (i := 4) (j := 5)
    (x := 8) (y := 20) (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨c, hc, hcL, hcR⟩ := cut_between_nonincident hQ (i := 5) (j := 4)
    (x := 32) (y := 40) (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨d, hd, hdL, hdR⟩ := cut_between_nonincident hQ (i := 7) (j := 1)
    (x := 52) (y := 60) (by decide) (by decide) (by decide) (by decide) (by decide)
  have subset : ({a, b, c, d} : Finset ℕ) ⊆ Q := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl
    exacts [ha, hb, hc, hd]
  have hCard : ({a, b, c, d} : Finset ℕ).card = 4 := by
    have hab : a ≠ b := by omega
    have hac : a ≠ c := by omega
    have had : a ≠ d := by omega
    have hbc : b ≠ c := by omega
    have hbd : b ≠ d := by omega
    have hcd : c ≠ d := by omega
    simp [Finset.card_insert_of_notMem, hab, hac, had, hbc, hbd, hcd]
  have hh := Finset.card_le_card subset
  rw [hCard] at hh
  exact hh


abbrev Point := ℚ × ℚ

def OnSegment (p a b : Point) : Prop :=
  ∃ t : ℚ, 0 ≤ t ∧ t ≤ 1 ∧ p.1 = (1 - t) * a.1 + t * b.1 ∧
    p.2 = (1 - t) * a.2 + t * b.2

def orientation (a b p : Point) : ℚ :=
  (b.1 - a.1) * (p.2 - a.2) - (b.2 - a.2) * (p.1 - a.1)

private theorem orientation_at_segment {p c d : Point} {t : ℚ}
    (hx : p.1 = (1 - t) * c.1 + t * d.1) (hy : p.2 = (1 - t) * c.2 + t * d.2)
    (a b : Point) :
    orientation a b p = (1 - t) * orientation a b c + t * orientation a b d := by
  simp only [orientation, hx, hy]
  ring

private theorem orientation_zero_of_onSegment {p a b : Point} (h : OnSegment p a b) :
    orientation a b p = 0 := by
  obtain ⟨t, _, _, hx, hy⟩ := h
  rw [orientation_at_segment hx hy]
  unfold orientation
  ring

def StrictSeparation (pos : Vertex → Point) (e f : Edge) : Prop :=
  let c := orientation (pos e.left) (pos e.right) (pos f.left)
  let d := orientation (pos e.left) (pos e.right) (pos f.right)
  ((0 ≤ c ∧ 0 ≤ d) ∨ (c ≤ 0 ∧ d ≤ 0)) ∧
  (c ≠ 0 ∨ d ≠ 0) ∧
  (c = 0 → f.left = e.left ∨ f.left = e.right) ∧
  (d = 0 → f.right = e.left ∨ f.right = e.right)

instance (pos : Vertex → Point) (e f : Edge) : Decidable (StrictSeparation pos e f) := by
  unfold StrictSeparation
  infer_instance

private theorem separated_intersection {pos : Vertex → Point} {e f : Edge} {p : Point}
    (hSep : StrictSeparation pos e f)
    (he : OnSegment p (pos e.left) (pos e.right))
    (hf : OnSegment p (pos f.left) (pos f.right)) :
    ∃ v, (v = e.left ∨ v = e.right) ∧ (v = f.left ∨ v = f.right) ∧ p = pos v := by
  obtain ⟨t, ht0, ht1, hx, hy⟩ := hf
  have hZero := orientation_zero_of_onSegment he
  rw [orientation_at_segment hx hy] at hZero
  obtain ⟨hsame, hnonzero, hleft, hright⟩ := hSep
  let c := orientation (pos e.left) (pos e.right) (pos f.left)
  let d := orientation (pos e.left) (pos e.right) (pos f.right)
  change (1 - t) * c + t * d = 0 at hZero
  change (0 ≤ c ∧ 0 ≤ d) ∨ (c ≤ 0 ∧ d ≤ 0) at hsame
  change c ≠ 0 ∨ d ≠ 0 at hnonzero
  have hWeights : (1 - t) * c = 0 ∧ t * d = 0 := by
    have htSub : 0 ≤ 1 - t := by linarith
    rcases hsame with ⟨hc, hd⟩ | ⟨hc, hd⟩
    · have hc' := mul_nonneg htSub hc
      have hd' := mul_nonneg ht0 hd
      constructor <;> linarith
    · have hc' := mul_nonpos_of_nonneg_of_nonpos htSub hc
      have hd' := mul_nonpos_of_nonneg_of_nonpos ht0 hd
      constructor <;> linarith
  rcases hnonzero with hc | hd
  · have ht : t = 1 := by
      have hh := (mul_eq_zero.mp hWeights.1).resolve_right hc
      linarith
    have hdz : d = 0 := (mul_eq_zero.mp hWeights.2).resolve_left (by simp [ht])
    refine ⟨f.right, hright hdz, Or.inr rfl, Prod.ext ?_ ?_⟩
    · simpa [ht] using hx
    · simpa [ht] using hy
  · have ht : t = 0 := (mul_eq_zero.mp hWeights.2).resolve_right hd
    have hcz : c = 0 := (mul_eq_zero.mp hWeights.1).resolve_left (by simp [ht])
    refine ⟨f.left, hleft hcz, Or.inl rfl, Prod.ext ?_ ?_⟩
    · simpa [ht] using hx
    · simpa [ht] using hy

def boundaryPairs (cycle : List Vertex) : List (Vertex × Vertex) :=
  List.zip cycle (cycle.tail ++ cycle.take 1)

def COOPDrawing (G : Graph) (pos : Vertex → Point) (cycle : List Vertex) : Prop :=
  cycle.Nodup ∧
  (∀ uv ∈ boundaryPairs cycle, ∃ w, Link G uv.1 uv.2 w) ∧
  (∀ uv ∈ boundaryPairs cycle, ∀ p ∈ vertices G, p ≠ uv.1 → p ≠ uv.2 →
    0 < orientation (pos uv.1) (pos uv.2) (pos p)) ∧
  (∀ u ∈ vertices G, ∀ v ∈ vertices G, pos u = pos v → u = v) ∧
  (∀ e ∈ G, ∀ v ∈ vertices G, OnSegment (pos v) (pos e.left) (pos e.right) →
    v = e.left ∨ v = e.right) ∧
  ∀ e ∈ G, ∀ f ∈ G, e ≠ f → ∀ p,
    OnSegment p (pos e.left) (pos e.right) → OnSegment p (pos f.left) (pos f.right) →
      ∃ v, (v = e.left ∨ v = e.right) ∧ (v = f.left ∨ v = f.right) ∧ p = pos v

def drawingCertificate (G : Graph) (pos : Vertex → Point) (cycle : List Vertex) : Prop :=
  cycle.Nodup ∧
  (∀ uv ∈ boundaryPairs cycle,
    ∃ e ∈ G, (e.left = uv.1 ∧ e.right = uv.2) ∨ (e.left = uv.2 ∧ e.right = uv.1)) ∧
  (∀ uv ∈ boundaryPairs cycle, ∀ p ∈ vertices G, p ≠ uv.1 → p ≠ uv.2 →
    0 < orientation (pos uv.1) (pos uv.2) (pos p)) ∧
  (∀ u ∈ vertices G, ∀ v ∈ vertices G, pos u = pos v → u = v) ∧
  (∀ e ∈ G, ∀ v ∈ vertices G, orientation (pos e.left) (pos e.right) (pos v) = 0 →
    v = e.left ∨ v = e.right) ∧
  ∀ e ∈ G, ∀ f ∈ G, e ≠ f → StrictSeparation pos e f ∨ StrictSeparation pos f e

instance (G : Graph) (pos : Vertex → Point) (cycle : List Vertex) :
    Decidable (drawingCertificate G pos cycle) := by
  unfold drawingCertificate
  infer_instance

private theorem drawing_sound {G : Graph} {pos : Vertex → Point} {cycle : List Vertex}
    (h : drawingCertificate G pos cycle) : COOPDrawing G pos cycle := by
  obtain ⟨hNoDup, hBoundary, hOrientation, hPoints, hVertex, hSep⟩ := h
  refine ⟨hNoDup, ?_, hOrientation, hPoints, ?_, ?_⟩
  · intro uv huv
    obtain ⟨e, he, hh⟩ := hBoundary uv huv
    exact ⟨e.weight, e, he, rfl, hh⟩
  · intro e he v hv onseg
    exact hVertex e he v hv (orientation_zero_of_onSegment onseg)
  · intro e he f hf distinct p onE onF
    rcases hSep e he f hf distinct with hSepEF | hSepFE
    · exact separated_intersection hSepEF onE onF
    · obtain ⟨v, hF, hE, hp⟩ := separated_intersection hSepFE onF onE
      exact ⟨v, hE, hF, hp⟩

def parabola (i : ℕ) : Point := (i, (i : ℚ)^2)

def a2Point (v : Vertex) : Point :=
  if v = 12 then ((37 : ℚ) / 10, (197 : ℚ) / 10)
  else parabola (a2Cycle.idxOf v)

theorem planar_face_counts :
    COOPDrawing a2 a2Point a2Cycle ∧ COOPDrawing alternative parabola referenceCycle ∧
    faceCount a2 = 4 ∧ faceCount alternative = 3 :=
  ⟨drawing_sound (by decide +kernel), drawing_sound (by decide +kernel), face_counts⟩

theorem terminals_in_order :
    a2Cycle.filter (· < 9) = List.range 9 ∧
    referenceCycle.filter (fun v => v ∈ List.ofFn referenceTaxon) =
      List.ofFn referenceTaxon := by decide +kernel

end CoopFaceExcess
