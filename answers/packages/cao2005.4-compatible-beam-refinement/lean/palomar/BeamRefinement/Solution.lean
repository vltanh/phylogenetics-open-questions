import Mathlib

namespace BeamRefinement
open scoped BigOperators

structure Beam (k : ℕ) where
  width : ℕ
  start : Fin k → Option ℕ

abbrev Placement (k : ℕ) := Fin k → ℕ → ℕ

def height {k : ℕ} (b : Beam k) : ℕ :=
  (Finset.univ.filter fun r => (b.start r).isSome).card

def WellPlaced {k : ℕ} (lengths : Fin k → ℕ) (b : Beam k) : Prop :=
  0 < b.width ∧ 2 ≤ height b ∧
    ∀ r p, b.start r = some p → p + b.width ≤ lengths r

def FullHeight {k : ℕ} (b : Beam k) : Prop :=
  ∀ r, ∃ p, b.start r = some p

def ValidAlignment {k : ℕ} (lengths : Fin k → ℕ) (L : ℕ) (pos : Placement k) : Prop :=
  (∀ r j, j < lengths r → pos r j < L) ∧
  (∀ r i j, i < j → j < lengths r → pos r i < pos r j) ∧
  ∀ c, c < L → ∃ r j, j < lengths r ∧ pos r j = c

def Realizes {k : ℕ} (pos : Placement k) (b : Beam k) : Prop :=
  ∃ c, ∀ r p i, b.start r = some p → i < b.width → pos r (p+i) = c+i

def RowDisjoint {k : ℕ} (a b : Beam k) : Prop :=
  ∀ r x y, a.start r = some x → b.start r = some y →
    x + a.width ≤ y ∨ y + b.width ≤ x

def BeforeInRow {k : ℕ} (r : Fin k) (a b : Beam k) : Prop :=
  ∃ x y, a.start r = some x ∧ b.start r = some y ∧ x + a.width ≤ y

def BeforeSomewhere {k : ℕ} (a b : Beam k) : Prop :=
  ∃ r, BeforeInRow r a b

def BeforeEverywhere {k : ℕ} (a b : Beam k) : Prop :=
  ∀ r, BeforeInRow r a b

variable {V : Type} [DecidableEq V] {k : ℕ}

def DisjointPool (beams : V → Beam k) (picked : Finset V) : Prop :=
  ∀ a ∈ picked, ∀ b ∈ picked, a ≠ b → RowDisjoint (beams a) (beams b)

def HasAlignment (lengths : Fin k → ℕ) (beams : V → Beam k) (picked : Finset V) : Prop :=
  DisjointPool beams picked ∧
    ∃ L pos, ValidAlignment lengths L pos ∧ ∀ b ∈ picked, Realizes pos (beams b)

def AcyclicOn (edge : V → V → Prop) (picked : Finset V) : Prop :=
  ∀ b, ¬ Relation.TransGen (fun a c => a ∈ picked ∧ c ∈ picked ∧ edge a c) b b

def SameComponent (edge : V → V → Prop) (a b : V) : Prop :=
  Relation.ReflTransGen edge a b ∧ Relation.ReflTransGen edge b a

noncomputable def componentSlice (edge : V → V → Prop) (picked : Finset V) (b : V) :
    Finset V := by
  classical
  exact picked.filter (fun c => SameComponent edge b c)

def adjacent (beams : V → Beam k) (library : Finset V) (a b : V) : Prop :=
  ∃ r, a ∈ library ∧ b ∈ library ∧ BeforeInRow r (beams a) (beams b) ∧
    ¬ ∃ c ∈ library, BeforeInRow r (beams a) (beams c) ∧ BeforeInRow r (beams c) (beams b)

def gapLength (lengths : Fin k → ℕ) (beams : V → Beam k) (a b : Option V) : ℕ :=
  Finset.univ.sup fun r =>
    let upper := match b with
      | none => lengths r
      | some x => ((beams x).start r).getD 0
    let lower := match a with
      | none => 0
      | some x => ((beams x).start r).getD 0 + (beams x).width
    upper - lower

def widthSum (beams : V → Beam k) (chain : List V) : ℕ :=
  (chain.map (fun b => (beams b).width)).sum

def chainLength (lengths : Fin k → ℕ) (beams : V → Beam k) (chain : List V) : ℕ :=
  let nodes := chain.map some
  widthSum beams chain +
    (((none :: nodes).zip (nodes ++ [none])).map
      (fun (a,b) => gapLength lengths beams a b)).sum

def graphRows (vertices : List V) (edges : List (V × V)) : List (List V) :=
  let doubles := edges.flatMap (fun (a,b) => [[a,b], [b,a]])
  doubles ++ vertices.flatMap (fun v =>
    List.replicate (6 - (doubles.filter (fun row => decide (v ∈ row))).length) [v])

def graphBeam (rows : List (List V)) (v : V) : Beam rows.length :=
  ⟨1, fun r =>
    let row := rows.get r
    if v ∈ row then some (row.idxOf v) else none⟩

def rowLengths (rows : List (List V)) : Fin rows.length → ℕ :=
  fun r => (rows.get r).length

def rowTotal (l : Fin k → ℕ) : ℕ :=
  ∑ r : Fin k, l r

def railLengths (lengths : Fin k → ℕ) : Fin (k+1) → ℕ :=
  fun r => if h : r.val < k then lengths ⟨r.val,h⟩ else rowTotal lengths

def railBeam (beam : Beam k) : Beam (k+1) :=
  ⟨beam.width, fun r => if h : r.val < k then beam.start ⟨r.val,h⟩ else none⟩

end BeamRefinement
namespace BeamRefinementChallenge
open BeamRefinement

variable {V : Type} [DecidableEq V] {k : ℕ}

theorem full_height_chain_characterization
    (lengths : Fin k → ℕ) (beams : V → Beam k) (picked : Finset V)
    (placed : ∀ x ∈ picked, WellPlaced lengths (beams x))
    (full : ∀ x ∈ picked, FullHeight (beams x)) :
    HasAlignment lengths beams picked ↔ ∃ chain : List V,
      chain.Nodup ∧ (∀ x, x ∈ chain ↔ x ∈ picked) ∧
      chain.Pairwise (fun a b => BeforeEverywhere (beams a) (beams b)) := by
  sorry

theorem full_height_minimum_length
    (lengths : Fin k → ℕ) (beams : V → Beam k) (chain : List V)
    (placed : ∀ b ∈ chain, WellPlaced lengths (beams b))
    (full : ∀ b ∈ chain, FullHeight (beams b))
    (ordered : chain.Pairwise (fun a b => BeforeEverywhere (beams a) (beams b))) :
    (∃ pos, ValidAlignment lengths (chainLength lengths beams chain) pos ∧
      ∀ b ∈ chain, Realizes pos (beams b)) ∧
    ∀ L pos, ValidAlignment lengths L pos → (∀ b ∈ chain, Realizes pos (beams b)) →
      chainLength lengths beams chain ≤ L := by
  sorry

theorem threshold_equivalence (width L : ℕ) (positive : 0 < L) (q : ℚ) :
    q ≤ (width : ℚ) / (L : ℚ) ↔ 0 ≤ (width : ℚ) - q * (L : ℚ) := by
  sorry

theorem ratio_separation (N a b c d : ℕ) (hb : 0 < b ∧ b ≤ N) (hd : 0 < d ∧ d ≤ N)
    (different : (a : ℚ) / (b : ℚ) ≠ (c : ℚ) / (d : ℚ)) :
    1 / (N : ℚ)^2 ≤ |(a : ℚ) / (b : ℚ) - (c : ℚ) / (d : ℚ)| := by
  sorry

theorem compatible_iff_acyclic
    (lengths : Fin k → ℕ) (beams : V → Beam k) (picked : Finset V)
    (valid : ∀ b ∈ picked, WellPlaced lengths (beams b))
    (disjoint : DisjointPool beams picked) :
    HasAlignment lengths beams picked ↔
      AcyclicOn (fun a b => BeforeSomewhere (beams a) (beams b)) picked := by
  sorry

theorem sparse_reachability (lengths : Fin k → ℕ) (beams : V → Beam k)
    (library : Finset V) (valid : ∀ b ∈ library, WellPlaced lengths (beams b))
    (disjoint : DisjointPool beams library) (a b : V) :
    Relation.TransGen (adjacent beams library) a b ↔
      Relation.TransGen (fun x y => x ∈ library ∧ y ∈ library ∧
        BeforeSomewhere (beams x) (beams y)) a b := by
  sorry

theorem acyclicity_factors_by_component (edge : V → V → Prop) (picked : Finset V) :
    AcyclicOn edge picked ↔ ∀ v : V,
      AcyclicOn edge (componentSlice edge picked v) := by
  classical
  sorry

theorem graph_reduction (vertices : List V) (edges : List (V × V))
    (distinct : vertices.Nodup) (noLoops : ∀ e ∈ edges, e.1 ≠ e.2)
    (valid : ∀ e ∈ edges, e.1 ∈ vertices ∧ e.2 ∈ vertices)
    (degree : ∀ v, (edges.filter (fun e => decide (v = e.1 ∨ v = e.2))).length ≤ 3)
    (chosen : Finset V) (inside : ∀ v ∈ chosen, v ∈ vertices) :
    let rows := graphRows vertices edges
    (∀ v ∈ vertices, height (graphBeam rows v) = 6) ∧
    (HasAlignment (rowLengths rows) (graphBeam rows) chosen ↔
      ∀ e ∈ edges, ¬ (e.1 ∈ chosen ∧ e.2 ∈ chosen)) := by
  sorry

theorem rail_forces_minimum_length
    (lengths : Fin k → ℕ) (beams : V → Beam k) (chosen : Finset V)
    (placed : ∀ b ∈ chosen, WellPlaced lengths (beams b))
    (existsAlignment : HasAlignment lengths beams chosen) :
    (∃ pos, ValidAlignment (railLengths lengths) (rowTotal lengths) pos ∧
      ∀ b ∈ chosen, Realizes pos (railBeam (beams b))) ∧
    ∀ L pos, ValidAlignment (railLengths lengths) L pos → rowTotal lengths ≤ L := by
  sorry

end BeamRefinementChallenge
