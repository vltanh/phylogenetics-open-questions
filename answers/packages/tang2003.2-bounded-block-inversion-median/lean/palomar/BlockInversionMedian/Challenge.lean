import Mathlib

set_option autoImplicit false

namespace BlockInversionMedianChallenge

abbrev Genome := List ℤ

def markers (g : Genome) : Finset ℕ :=
  (g.map Int.natAbs).toFinset

def ValidOn (labels : Finset ℕ) (g : Genome) : Prop :=
  (g.map Int.natAbs).Nodup ∧ markers g = labels ∧ 0 ∉ labels

def labelsOfSize (n : ℕ) : Finset ℕ :=
  (Finset.range n).image Nat.succ

def Valid (n : ℕ) (g : Genome) : Prop :=
  g.length = n ∧ ValidOn (labelsOfSize n) g

def slice (g : Genome) (i j : ℕ) : Genome :=
  (g.drop i).take (j - i)

def invert (g : Genome) (i j : ℕ) : Genome :=
  g.take i ++ ((slice g i j).reverse.map Neg.neg) ++ g.drop j

def Inversion (g h : Genome) : Prop :=
  ∃ i j : ℕ, i < j ∧ j ≤ g.length ∧ h = invert g i j

inductive Walk : Genome → Genome → ℕ → Prop
  | nil (g : Genome) : Walk g g 0
  | append {g h q : Genome} {k : ℕ} :
      Walk g h k → Inversion h q → Walk g q (k + 1)

noncomputable def distance (g h : Genome) : ℕ :=
  sInf { k : ℕ | Walk g h k }

noncomputable def score (a b c x : Genome) : ℕ :=
  distance x a + distance x b + distance x c

noncomputable def optimumOn (labels : Finset ℕ) (a b c : Genome) : ℕ :=
  sInf { k : ℕ | ∃ x : Genome, ValidOn labels x ∧ score a b c x = k }

def extremities (g : Genome) : List ℕ :=
  [0] ++ g.flatMap (fun marker =>
    let low := 2 * marker.natAbs - 1
    let high := 2 * marker.natAbs
    if marker < 0 then [high, low] else [low, high]) ++ [2 * g.length + 1]

def adjacentPairs : List ℕ → List (ℕ × ℕ)
  | u :: v :: rest => (u, v) :: adjacentPairs rest
  | _ => []

def Adjacent (g : Genome) (u v : ℕ) : Prop :=
  (u, v) ∈ adjacentPairs (extremities g) ∨
    (v, u) ∈ adjacentPairs (extremities g)

def AlternatingComponentEdge (a b : Genome) (u v : ℕ) : Prop :=
  Adjacent a u v ∨ Adjacent b u v

/-- For two valid orders of the same size, each component is one alternating
cycle. A pair of identical adjacencies gives a component with two vertices. -/
noncomputable def cycleCount (a b : Genome) : ℕ := by
  classical
  let vertices := Finset.range (2 * a.length + 2)
  exact (vertices.filter (fun u => ∀ v ∈ vertices,
    Relation.ReflTransGen (AlternatingComponentEdge a b) u v → u ≤ v)).card

noncomputable def cycleBound (a b : Genome) : ℕ :=
  a.length + 1 - cycleCount a b

noncomputable def lowerBound (a b c : Genome) : ℕ :=
  (cycleBound a b + cycleBound a c + cycleBound b c + 1) / 2

def CommonCut (a b c : Genome) (i : ℕ) : Prop :=
  i ≤ a.length ∧ markers (a.take i) = markers (b.take i) ∧
    markers (a.take i) = markers (c.take i)

noncomputable def blockScore (a b c : Genome) (i j : ℕ) : ℕ :=
  optimumOn (markers (slice a i j)) (slice a i j) (slice b i j) (slice c i j)

/-- A feasible prefix partition together with a choice of each local median. -/
inductive LocalPieces (a b c : Genome) (width : ℕ) : ℕ → List Genome → ℕ → Prop
  | empty : LocalPieces a b c width 0 [] 0
  | add {i j k : ℕ} {parts : List Genome} {median : Genome} :
      LocalPieces a b c width i parts k →
      CommonCut a b c j → i < j → j - i ≤ width →
      ValidOn (markers (slice a i j)) median →
      score (slice a i j) (slice b i j) (slice c i j) median =
        blockScore a b c i j →
      LocalPieces a b c width j (parts ++ [median]) (k + blockScore a b c i j)

noncomputable def Recurrence (a b c : Genome) (width : ℕ)
    (values : ℕ → Option ℕ) : Prop := by
  classical
  exact values 0 = some 0 ∧ ∀ j : ℕ, 0 < j → CommonCut a b c j →
    let options := { total : ℕ | ∃ i prev : ℕ, i < j ∧ j - i ≤ width ∧
      CommonCut a b c i ∧ values i = some prev ∧ total = prev + blockScore a b c i j }
    values j = if options.Nonempty then some (sInf options) else none

def familyA (m : ℕ) : Genome :=
  (List.range m).flatMap fun i =>
    let t : ℤ := 4 * (i : ℤ)
    [-(t + 2), -(t + 1), t + 3, t + 4]

def familyB (m : ℕ) : Genome :=
  (List.range m).flatMap fun i =>
    let t : ℤ := 4 * (i : ℤ)
    [t + 1, -(t + 3), -(t + 2), t + 4]

def familyC (m : ℕ) : Genome :=
  (List.range m).flatMap fun i =>
    let t : ℤ := 4 * (i : ℤ)
    [-(t + 3), -(t + 2), -(t + 1), t + 4]

/-- Lemma 1, the alternating-cycle bound on signed reversal distance. -/
theorem cycle_bound_le_distance (n : ℕ) (a b : Genome)
    (ha : Valid n a) (hb : Valid n b) : cycleBound a b ≤ distance a b := by
  sorry

/-- Lemma 1, summing the three triangle inequalities. -/
theorem lower_bound_le_optimum (n : ℕ) (a b c : Genome)
    (ha : Valid n a) (hb : Valid n b) (hc : Valid n c) :
    lowerBound a b c ≤ optimumOn (labelsOfSize n) a b c := by
  sorry

/-- Theorem 2, the recurrence recovers exactly the best local-path score. -/
theorem recurrence_minimizes (n width : ℕ) (a b c : Genome)
    (ha : Valid n a) (hb : Valid n b) (hc : Valid n c) (hw : 0 < width) :
    ∃ values : ℕ → Option ℕ, Recurrence a b c width values ∧
      (values n = none ↔ ¬ ∃ (parts : List Genome) (cost : ℕ),
        LocalPieces a b c width n parts cost) ∧
      ∀ u : ℕ, values n = some u →
        (∃ parts : List Genome, LocalPieces a b c width n parts u) ∧
        ∀ (parts : List Genome) (k : ℕ), LocalPieces a b c width n parts k → u ≤ k := by
  sorry

/-- Theorem 2, the bounds apply to every assembled candidate. -/
theorem assembled_certificate (n width u : ℕ) (a b c : Genome) (parts : List Genome)
    (ha : Valid n a) (hb : Valid n b) (hc : Valid n c)
    (hparts : LocalPieces a b c width n parts u) :
    let opt := optimumOn (labelsOfSize n) a b c
    let lower := lowerBound a b c
    let x := parts.flatten
    Valid n x ∧ lower ≤ opt ∧ opt ≤ score a b c x ∧ score a b c x ≤ u ∧
      score a b c x - opt ≤ u - lower ∧ (lower = u → score a b c x = opt) := by
  sorry

/-- Theorem 3, a family whose pairwise distances grow at fixed width. -/
theorem width_three_family (m : ℕ) (hm : 0 < m) :
    let a := familyA m
    let b := familyB m
    let c := familyC m
    Valid (4 * m) a ∧ Valid (4 * m) b ∧ Valid (4 * m) c ∧
      distance a b = 2 * m ∧ distance a c = 2 * m ∧ distance b c = 2 * m ∧
      lowerBound a b c = 3 * m ∧
      (∃ parts : List Genome, LocalPieces a b c 3 (4 * m) parts (3 * m)) ∧
      (∀ (parts : List Genome) (k : ℕ), LocalPieces a b c 3 (4 * m) parts k → 3 * m ≤ k) := by
  sorry

end BlockInversionMedianChallenge
