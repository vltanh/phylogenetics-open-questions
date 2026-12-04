module

public import Mathlib

@[expose] public section

namespace SankoffLoopsChallenge

open scoped BigOperators

noncomputable section

abbrev Cost := WithTop ℝ
abbrev Positions (r : ℕ) := Fin r → ℕ
abbrev Column (r : ℕ) := Fin r → Option ℕ

structure Arc where
  left : ℕ
  right : ℕ
deriving DecidableEq

def inside (inner outer : Arc) : Prop :=
  outer.left < inner.left ∧ inner.left < inner.right ∧ inner.right < outer.right

def nestedIn (inner outer : Arc) : Prop := inner = outer ∨ inside inner outer

def validArc (length : ℕ) (p : Arc) : Prop :=
  1 ≤ p.left ∧ p.left < p.right ∧ p.right ≤ length

structure Model (r : ℕ) where
  length : Positions r
  symbol : Fin r → ℕ → Fin 4
  hairpin : Fin r → Arc → Cost
  unary : Fin r → Arc → Arc → Cost
  initiation : Fin r → Arc → Cost
  childCharge : Fin r → Arc → Cost
  gapCharge : Fin r → ℕ → ℕ → Cost
  columnCost : (Fin r → Option (Fin 4)) → ℝ

def columnValue {r : ℕ} (m : Model r) (col : Column r) : Cost :=
  (m.columnCost (fun t => (col t).map (m.symbol t)) : Cost)

def anchorValue {r : ℕ} (m : Model r) (p : Positions r) : Cost :=
  columnValue m (fun t => some (p t))

def validFold (length : ℕ) (f : List Arc) : Prop :=
  (∀ p ∈ f, validArc length p) ∧
  f.Pairwise (fun p q => p.left < q.left ∧ (p.right < q.left ∨ q.right < p.right))

def directChild (f : List Arc) (parent child : Arc) : Prop :=
  child ∈ f ∧ inside child parent ∧
  ¬ ∃ middle ∈ f, inside child middle ∧ inside middle parent

def children (f : List Arc) (p : Arc) : List Arc := by
  classical
  exact f.filter (fun c => decide (directChild f p c))

def marked (f : List Arc) : List Arc := by
  classical
  exact f.filter (fun p => decide
    ((¬ ∃ q ∈ f, inside p q) ∨
      ∃ q ∈ f, directChild f q p ∧ 2 ≤ (children f q).length))

def endpoints (f : List Arc) : List ℕ :=
  ((marked f).flatMap (fun p => [p.left, p.right])).mergeSort (fun a b => decide (a ≤ b))

def shape (f : List Arc) : List (ℕ × ℕ) :=
  (marked f).map (fun p =>
    (((endpoints f).filter (fun a => decide (a < p.left))).length,
      ((endpoints f).filter (fun a => decide (a < p.right))).length))

def gapEnergy {r : ℕ} (m : Model r) (t : Fin r) (previous closing : ℕ) :
    List Arc → Cost
  | [] => m.gapCharge t (previous + 1) (closing - 1)
  | c :: cs =>
    m.gapCharge t (previous + 1) (c.left - 1) + gapEnergy m t c.right closing cs

def loopEnergy {r : ℕ} (m : Model r) (t : Fin r) (f : List Arc) (p : Arc) : Cost :=
  match children f p with
  | [] => m.hairpin t p
  | [c] => m.unary t p c
  | c :: d :: more =>
    m.initiation t p + ((c :: d :: more).map (m.childCharge t)).sum +
      gapEnergy m t p.left p.right (c :: d :: more)

def foldEnergy {r : ℕ} (m : Model r) (t : Fin r) (f : List Arc) : Cost :=
  (f.map (loopEnergy m t f)).sum

def interval (a b : ℕ) : List ℕ := (List.range (b + 1 - a)).map (a + ·)

def alignedBox {r : ℕ} (a b : Positions r) (alignment : List (Column r)) : Prop :=
  (∀ t, (alignment.filterMap (fun col => col t)) = interval (a t) (b t)) ∧
  ∀ col ∈ alignment, ∃ t p, col t = some p

def admissible {r : ℕ} (m : Model r) (folds : Fin r → List Arc)
    (alignment : List (Column r)) : Prop :=
  (∀ t, validFold (m.length t) (folds t)) ∧
  (∀ t u, shape (folds t) = shape (folds u)) ∧
  alignedBox (fun _ => 1) m.length alignment ∧
  ∀ t k, k < (endpoints (folds t)).length →
    ∃ col ∈ alignment, ∀ u, col u = (endpoints (folds u))[k]?

def jointValue {r : ℕ} (m : Model r) (folds : Fin r → List Arc)
    (alignment : List (Column r)) : Cost :=
  (∑ t, foldEnergy m t (folds t)) + (alignment.map (columnValue m)).sum

def least (choices : Set Cost) (value : Cost) : Prop :=
  IsLeast (insert ⊤ choices) value

def shiftUp {r : ℕ} (v : Positions r) : Positions r := fun t => v t + 1
def shiftDown {r : ℕ} (v : Positions r) : Positions r := fun t => v t - 1

def validBox {r : ℕ} (m : Model r) (a b : Positions r) : Prop :=
  ∀ t, 1 ≤ a t ∧ a t ≤ b t + 1 ∧ b t ≤ m.length t

def arcBox {r : ℕ} (m : Model r) (a b : Positions r) : Prop :=
  ∀ t, validArc (m.length t) ⟨a t, b t⟩

structure Tables (r : ℕ) where
  D : Positions r → Positions r → Cost
  chain : Fin r → Arc → Arc → Cost
  hairpin : Fin r → Arc → Cost
  wrapper : Fin r → Arc → ℕ → ℕ → Cost
  G1 : Positions r → Positions r → Cost
  G2 : Positions r → Positions r → Cost
  F : Positions r → Positions r → Cost
  exterior : Positions r → Cost

def editChoices {r : ℕ} (m : Model r) (v : Tables r) (a b : Positions r) : Set Cost :=
  { z | ((∀ t, b t < a t) ∧ z = 0) ∨
    ∃ move : Fin r → Bool, (∃ t, move t = true) ∧
      (∀ t, move t = true → a t ≤ b t) ∧
      z = columnValue m (fun t => if move t then some (a t) else none) +
        v.D (fun t => if move t then a t + 1 else a t) b }

def chainChoices {r : ℕ} (m : Model r) (v : Tables r)
    (t : Fin r) (P U : Arc) : Set Cost :=
  {z | (U = P ∧ z = 0) ∨
    ∃ C, inside C P ∧ nestedIn U C ∧ z = m.unary t P C + v.chain t C U}

def terminalChoices {r : ℕ} (m : Model r) (v : Tables r)
    (t : Fin r) (P : Arc) : Set Cost :=
  {z | ∃ U, nestedIn U P ∧ z = v.chain t P U + m.hairpin t U}

def wrapperChoices {r : ℕ} (m : Model r) (v : Tables r)
    (t : Fin r) (P : Arc) (i j : ℕ) : Set Cost :=
  {z | ∃ U, nestedIn U P ∧ U.left < i ∧ j < U.right ∧
    z = v.chain t P U + m.initiation t U +
      m.gapCharge t (U.left + 1) (i - 1) + m.gapCharge t (j + 1) (U.right - 1)}

def childWeight {r : ℕ} (m : Model r) (v : Tables r) (a b : Positions r) : Cost :=
  v.F a b + ∑ t, m.childCharge t ⟨a t, b t⟩

def groupChoices {r : ℕ} (m : Model r) (v : Tables r) (i j : Positions r) : Set Cost :=
  {z | ∃ (previous following : Positions r),
    (∀ t, i t < previous t ∧ previous t < following t ∧ following t < j t) ∧
    z = v.G1 i previous + v.D (shiftUp previous) (shiftDown following) +
      (∑ t, m.gapCharge t (previous t + 1) (following t - 1)) +
      childWeight m v following j }

def foldChoices {r : ℕ} (m : Model r) (v : Tables r) (a b : Positions r) : Set Cost :=
  insert
    (anchorValue m a + anchorValue m b +
      (∑ t, v.hairpin t ⟨a t, b t⟩) + v.D (shiftUp a) (shiftDown b))
    {z | ∃ (i j : Positions r), (∀ t, a t < i t ∧ i t < j t ∧ j t < b t) ∧
      z = anchorValue m a + anchorValue m b + v.G2 i j +
        v.D (shiftUp a) (shiftDown i) + v.D (shiftUp j) (shiftDown b) +
        (∑ t, v.wrapper t ⟨a t, b t⟩ (i t) (j t))}

def exteriorChoices {r : ℕ} (m : Model r) (v : Tables r) (e : Positions r) : Set Cost :=
  insert (v.D (shiftUp e) m.length)
    {z | ∃ (a b : Positions r), (∀ t, e t < a t ∧ a t < b t ∧ b t ≤ m.length t) ∧
      z = v.D (shiftUp e) (shiftDown a) + v.F a b + v.exterior b}

def recurrences {r : ℕ} (m : Model r) (v : Tables r) : Prop :=
  (∀ a b, validBox m a b → least (editChoices m v a b) (v.D a b)) ∧
  (∀ t P U, validArc (m.length t) P → nestedIn U P →
    least (chainChoices m v t P U) (v.chain t P U)) ∧
  (∀ t P, validArc (m.length t) P →
    least (terminalChoices m v t P) (v.hairpin t P)) ∧
  (∀ t P i j, validArc (m.length t) P → P.left < i → i ≤ j → j < P.right →
    least (wrapperChoices m v t P i j) (v.wrapper t P i j)) ∧
  (∀ i j, arcBox m i j → least (groupChoices m v i j) (v.G2 i j)) ∧
  (∀ i j, arcBox m i j → least {childWeight m v i j, v.G2 i j} (v.G1 i j)) ∧
  (∀ a b, arcBox m a b → least (foldChoices m v a b) (v.F a b)) ∧
  ∀ e, (∀ t, e t ≤ m.length t) →
    least (exteriorChoices m v e) (v.exterior e)

theorem tables_exact {r : ℕ} (rows : 2 ≤ r) (m : Model r) :
    (∃ v, recurrences m v) ∧
    ∀ v, recurrences m v →
      least {z | ∃ folds alignment, admissible m folds alignment ∧
          z = jointValue m folds alignment} (v.exterior (fun _ => 0)) ∧
      (v.exterior (fun _ => 0) ≠ ⊤ →
        ∃ folds alignment, admissible m folds alignment ∧
          jointValue m folds alignment = v.exterior (fun _ => 0)) := by
  sorry

/-- Upper counts of table entries and recurrence alternatives. -/
def storageBound (r n : ℕ) : ℕ :=
  4 * (n + 1) ^ (2 * r) + r * (2 * (n + 1) ^ 4 + (n + 1) ^ 2) + (n + 1) ^ r

def workBound (r n : ℕ) : ℕ :=
  (2 ^ r + 3) * (n + 1) ^ (2 * r) + 2 * (n + 1) ^ (4 * r) +
    r * (2 * (n + 1) ^ 6 + (n + 1) ^ 4) + (n + 1) ^ (3 * r) + (n + 1) ^ r

theorem recurrence_exponents (r n : ℕ) (rows : 2 ≤ r) :
    storageBound r n ≤ (5 + 3 * r) * (n + 1) ^ (2 * r) ∧
    workBound r n ≤ (2 ^ r + 7 + 3 * r) * (n + 1) ^ (4 * r) := by
  sorry

/-- The terminal labels and edge-cost sum for Sankoff's specified phylogeny. -/
structure PhylogenyCost (r w : ℕ) where
  edgeList : List (Fin w × Fin w)
  terminal : Fin r → Fin w
  substitution : ℝ
  indel : ℝ

abbrev Assignment (w : ℕ) := Fin w → Option (Fin 4)

def assignmentCost {r w : ℕ} (tree : PhylogenyCost r w) (a : Assignment w) : ℝ :=
  (tree.edgeList.map (fun edge =>
    if a edge.1 = a edge.2 then 0
    else if (a edge.1).isNone || (a edge.2).isNone then tree.indel
    else tree.substitution)).sum

def correctTerminalLabels {r w : ℕ} (tree : PhylogenyCost r w)
    (col : Fin r → Option (Fin 4)) (a : Assignment w) : Prop :=
  ∀ t, a (tree.terminal t) = col t

theorem reconstruct_ancestral_columns {r w : ℕ} (m : Model r)
    (tree : PhylogenyCost r w) (alignment : List (Column r))
    (scoreIsMinimum : ∀ col, IsLeast
      {z | ∃ a, correctTerminalLabels tree col a ∧ z = assignmentCost tree a}
      (m.columnCost col)) :
    ∃ assignments : List (Assignment w),
      List.Forall₂ (fun col a =>
        let labels := fun t => (col t).map (m.symbol t)
        correctTerminalLabels tree labels a ∧ assignmentCost tree a = m.columnCost labels)
        alignment assignments := by
  sorry

def witnessA : List Arc := [⟨1, 16⟩, ⟨3, 8⟩]
def witnessB : List Arc := [⟨1, 16⟩, ⟨10, 15⟩]

def unpairedIn (f : List Arc) (p : Arc) (i : ℕ) : Prop :=
  p.left < i ∧ i < p.right ∧ ∀ c ∈ children f p, i < c.left ∨ c.right < i

theorem identity_crosses_loops :
    validFold 16 witnessA ∧ validFold 16 witnessB ∧
    shape witnessA = shape witnessB ∧
    endpoints witnessA = [1, 16] ∧ endpoints witnessB = [1, 16] ∧
    unpairedIn witnessA ⟨1, 16⟩ 2 ∧ unpairedIn witnessA ⟨1, 16⟩ 11 ∧
    unpairedIn witnessB ⟨1, 16⟩ 2 ∧ unpairedIn witnessB ⟨10, 15⟩ 11 ∧
    ¬ ∃ i, unpairedIn witnessA ⟨3, 8⟩ i ∧ unpairedIn witnessB ⟨10, 15⟩ i := by
  sorry

end

end SankoffLoopsChallenge
