module

public import Mathlib

@[expose] public section

open scoped BigOperators

namespace OmaParallelChallenge

abbrev Mask (k : ℕ) := Fin k → Bool
abbrev PairMove := Bool × Bool

def zeroMask (k : ℕ) : Mask k := fun _ => false

structure Prefix (k : ℕ) where
  consumed : Fin k → ℕ
  previous : Mask k
  deriving DecidableEq

structure AlignmentInput (k : ℕ) where
  word : Fin k → List ℕ
  matrix : Option ℕ → Option ℕ → ℤ
  weight : Fin k → Fin k → ℤ
  opening : ℤ

def sourcePrefix (k : ℕ) : Prefix k := ⟨fun _ => 0, zeroMask k⟩

def lengthRank {k : ℕ} (x : Prefix k) : ℕ := ∑ i, x.consumed i

def totalLength {k : ℕ} (p : AlignmentInput k) : ℕ := ∑ i, (p.word i).length

def completePrefix {k : ℕ} (p : AlignmentInput k) (x : Prefix k) : Prop :=
  ∀ i, x.consumed i = (p.word i).length

def pairMove {k : ℕ} (a : Mask k) (i j : Fin k) : PairMove := (a i, a j)

def openingFlag (old next : PairMove) : ℤ :=
  if next.1 ≠ next.2 ∧ next ≠ old then 1 else 0

def destination {k : ℕ} (x : Prefix k) (a : Mask k) : Prefix k :=
  ⟨fun i => x.consumed i + (a i).toNat, a⟩

def allowed {k : ℕ} (p : AlignmentInput k) (x : Prefix k) (a : Mask k) : Prop :=
  a ≠ zeroMask k ∧ ∀ i, (destination x a).consumed i ≤ (p.word i).length

def takeLetter (word : List ℕ) (use : Bool) : Option ℕ :=
  if use then word.head? else none

def remainder (word : List ℕ) (use : Bool) : List ℕ :=
  if use then word.drop 1 else word

def pairStep (matrix : Option ℕ → Option ℕ → ℤ) (opening : ℤ)
    (a b : List ℕ) (old next : PairMove) : ℤ :=
  matrix (takeLetter a next.1) (takeLetter b next.2) + opening * openingFlag old next

def pairPathCost (matrix : Option ℕ → Option ℕ → ℤ) (opening : ℤ) :
    List ℕ → List ℕ → PairMove → List PairMove → ℤ
  | _, _, _, [] => 0
  | a, b, old, next :: moves =>
    pairStep matrix opening a b old next +
      pairPathCost matrix opening (remainder a next.1) (remainder b next.2) next moves

def pairPlans : ℕ → ℕ → ℕ → List (List PairMove)
  | 0, 0, 0 => [[]]
  | 0, _, _ => []
  | _ + 1, 0, 0 => [[]]
  | fuel + 1, n + 1, 0 => (pairPlans fuel n 0).map ((true, false) :: ·)
  | fuel + 1, 0, m + 1 => (pairPlans fuel 0 m).map ((false, true) :: ·)
  | fuel + 1, n + 1, m + 1 =>
      (pairPlans fuel n (m + 1)).map ((true, false) :: ·) ++
      (pairPlans fuel (n + 1) m).map ((false, true) :: ·) ++
      (pairPlans fuel n m).map ((true, true) :: ·)

def minimumScore : List ℤ → ℤ
  | [] => 0
  | a :: rest => rest.foldl min a

def suffixCost (matrix : Option ℕ → Option ℕ → ℤ) (opening : ℤ)
    (a b : List ℕ) (old : PairMove) : ℤ :=
  minimumScore ((pairPlans (a.length + b.length) a.length b.length).map
    (pairPathCost matrix opening a b old))

def stepCost {k : ℕ} (p : AlignmentInput k) (x : Prefix k) (a : Mask k) : ℤ :=
  ∑ i, ∑ j, if i < j then
    p.weight i j * pairStep p.matrix p.opening
      ((p.word i).drop (x.consumed i)) ((p.word j).drop (x.consumed j))
      (pairMove x.previous i j) (pairMove a i j)
    else 0

def lowerBound {k : ℕ} (p : AlignmentInput k) (x : Prefix k) : ℤ :=
  ∑ i, ∑ j, if i < j then
    p.weight i j * suffixCost p.matrix p.opening
      ((p.word i).drop (x.consumed i)) ((p.word j).drop (x.consumed j))
      (pairMove x.previous i j)
    else 0

abbrev Priority := ℤ × ℕ

def earlier (a b : Priority) : Prop :=
  a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 < b.2)

instance (a b : Priority) : Decidable (earlier a b) := by
  unfold earlier
  infer_instance

def priorityMin (a b : Priority) : Priority :=
  if earlier a b then a else b

structure SearchGraph (V : Type) where
  vertices : List V
  arcs : V → List (V × ℤ)
  rank : V → ℕ
  heuristic : V → ℤ
  identity : V → ℕ
  targetRank : ℕ

structure Label (V : Type) where
  state : V
  cost : ℤ
  parent : Option V

def key {V : Type} (G : SearchGraph V) (e : Label V) : Priority :=
  (e.cost + G.heuristic e.state, G.rank e.state)

def parentIdentity {V : Type} (G : SearchGraph V) (s : Option V) : ℕ :=
  match s with
  | none => 0
  | some v => G.identity v + 1

def chooseLabel {V : Type} (G : SearchGraph V) (a b : Label V) : Label V :=
  if a.cost < b.cost ∨
    (a.cost = b.cost ∧ parentIdentity G a.parent < parentIdentity G b.parent)
  then a else b

def combined {V : Type} (G : SearchGraph V) :
    Option (Label V) → Option (Label V) → Option (Label V)
  | none, value => value
  | value, none => value
  | some a, some b => some (chooseLabel G a b)

def reduceLabels {V : Type} [DecidableEq V] (G : SearchGraph V)
    (labels : List (Label V)) : List (Label V) :=
  G.vertices.filterMap fun v =>
    (labels.filter fun e => decide (e.state = v)).foldl
      (fun best e => combined G best (some e)) none

def successors {V : Type} (G : SearchGraph V) (bound : Option ℤ)
    (e : Label V) : List (Label V) :=
  (G.arcs e.state).filterMap fun (v, weight) =>
    let candidate : Label V := ⟨v, e.cost + weight, some e.state⟩
    if bound.all (fun upper => decide ((key G candidate).1 ≤ upper))
    then some candidate else none

def minPriority {V : Type} (G : SearchGraph V) (labels : List (Label V)) :
    Option Priority :=
  (labels.map (key G)).foldl
    (fun best entry => some (best.elim entry (priorityMin entry))) none

def smallestState {V : Type} (G : SearchGraph V)
    (batch : List (Label V)) : Option (Label V) :=
  batch.foldl (fun best e =>
    some (best.elim e (fun b => if G.identity e.state < G.identity b.state then e else b))) none

structure Result (V : Type) where
  goal : Option (Label V)
  settled : List (Label V)

def search {V : Type} [DecidableEq V] (G : SearchGraph V) (bound : Option ℤ)
    {shards : ℕ} (owner : V → Fin shards) (wholeBatch : Bool) :
    ℕ → List (Label V) → List (Label V) → Result V
  | 0, _, done => ⟨none, done⟩
  | fuel + 1, pending, done =>
    match minPriority G pending with
    | none => ⟨none, done⟩
    | some p =>
      let same := pending.filter fun e => decide (key G e = p)
      if p.2 = G.targetRank then ⟨smallestState G same, done⟩
      else
        let chosen := if wholeBatch then same else (smallestState G same).toList
        let remaining := pending.filter fun e =>
          !(chosen.any fun c => decide (c.state = e.state))
        let routed := (List.ofFn fun i : Fin shards =>
          chosen.filter (fun e => decide (owner e.state = i))).flatten
        let proposals := routed.flatMap (successors G bound)
        search G bound owner wholeBatch fuel (reduceLabels G (remaining ++ proposals))
          (done ++ chosen)

inductive Route {V : Type} (G : SearchGraph V) (s : V) :
    V → ℤ → List V → Prop
  | initial : Route G s s 0 [s]
  | extend {u v : V} {g c : ℤ} {path : List V} :
    Route G s u g path → (v, c) ∈ G.arcs u → Route G s v (g + c) (path ++ [v])

def traceParents {V : Type} [DecidableEq V] (settled : List (Label V)) :
    ℕ → Label V → List V
  | 0, _ => []
  | fuel + 1, candidate =>
    match candidate.parent with
    | none => [candidate.state]
    | some parent =>
      match settled.find? (fun e => decide (e.state = parent)) with
      | none => []
      | some entry => traceParents settled fuel entry ++ [candidate.state]

def wellFormed {V : Type} (G : SearchGraph V) : Prop :=
  G.vertices.Nodup ∧ (∀ v, v ∈ G.vertices) ∧ Function.Injective G.identity ∧
  (∀ v, G.rank v ≤ G.targetRank) ∧
  (∀ v, G.rank v = G.targetRank → G.heuristic v = 0) ∧
  (∀ u v c, (v, c) ∈ G.arcs u →
    G.rank u < G.rank v ∧ G.heuristic u ≤ c + G.heuristic v)

def feasible {V : Type} (G : SearchGraph V) (bound : Option ℤ) (s : V) : Prop :=
  ∃ v g path, Route G s v g path ∧ G.rank v = G.targetRank ∧
    bound.all (fun b => decide (g ≤ b)) = true

abbrev GridState {k : ℕ} (p : AlignmentInput k) :=
  (∀ i : Fin k, Fin ((p.word i).length + 1)) × Mask k

def gridPrefix {k : ℕ} {p : AlignmentInput k} (u : GridState p) : Prefix k :=
  ⟨fun i => (u.1 i).val, u.2⟩

def gridSource {k : ℕ} (p : AlignmentInput k) : GridState p :=
  (fun _ => ⟨0, Nat.zero_lt_succ _⟩, zeroMask k)

def gridIdentity {k : ℕ} {p : AlignmentInput k} (u : GridState p) : ℕ :=
  (∑ i : Fin k, (u.1 i).val *
      ∏ j : Fin k, if j < i then (p.word j).length + 1 else 1) * 2 ^ k +
    ∑ i : Fin k, (u.2 i).toNat * 2 ^ (i.val)

noncomputable def gridGraph {k : ℕ} (p : AlignmentInput k) : SearchGraph (GridState p) := by
  classical
  exact {
    vertices := (Finset.univ : Finset (GridState p)).toList
    arcs := fun u => (Finset.univ : Finset (Mask k)).toList.filterMap fun a =>
      if h : allowed p (gridPrefix u) a then
        some ((fun i => ⟨(destination (gridPrefix u) a).consumed i,
          Nat.lt_succ_of_le (h.2 i)⟩, a), stepCost p (gridPrefix u) a)
      else none
    rank := fun u => lengthRank (gridPrefix u)
    heuristic := fun u => lowerBound p (gridPrefix u)
    identity := gridIdentity
    targetRank := totalLength p }

def firstLabels {V : Type} (s : V) : List (Label V) := [⟨s, 0, none⟩]

def run {V : Type} [DecidableEq V] (G : SearchGraph V) (bound : Option ℤ) (s : V)
    {shards : ℕ} (owner : V → Fin shards) (wholeBatch : Bool) : Result V :=
  search G bound owner wholeBatch (G.vertices.length + 1) (firstLabels s) []

def isOptimal {V : Type} (G : SearchGraph V) (start : V) (result : Label V) : Prop :=
  G.rank result.state = G.targetRank ∧ ∃ path, Route G start result.state result.cost path ∧
    ∀ other c trace, G.rank other = G.targetRank → Route G start other c trace → result.cost ≤ c

end OmaParallelChallenge
