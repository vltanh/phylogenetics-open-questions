import Mathlib

namespace GuardedBlocks

open scoped BigOperators

abbrev Bits (m : ℕ) := Fin m → Bool

structure MoveModel (m : ℕ) (G : Type*) where
  encode : Bits m → G
  feature : G → Fin m → Fin 4 → Bool
  move : G → G → ℝ → Prop

variable {m : ℕ} {G V : Type*} [DecidableEq V]

def FeatureCount (M : MoveModel m G) (a b : G) : ℕ :=
  ∑ i : Fin m, ∑ j : Fin 4, if M.feature a i j = M.feature b i j then 0 else 1

def InFamily (M : MoveModel m G) (g : G) : Prop := ∃ s, M.encode s = g

def Flip (s t : Bits m) : Prop := ∃ i, s i ≠ t i ∧ ∀ j ≠ i, s j = t j

def ExactEncoding (M : MoveModel m G) : Prop :=
  ∀ s i j, M.feature (M.encode s) i j =
    if j.val < 2 then !(s i) else s i

def UnitFlips (M : MoveModel m G) : Prop :=
  ∀ s t, Flip s t → M.move (M.encode s) (M.encode t) 1

def LowerBound (M : MoveModel m G) (ρ : ℝ) : Prop :=
  ∀ a b c, M.move a b c → ρ * (FeatureCount M a b : ℝ) / 4 ≤ c

def TightFlip (M : MoveModel m G) : Prop :=
  ∀ s b c, M.move (M.encode s) b c → c = (FeatureCount M (M.encode s) b : ℝ) / 4 →
    ∃ t, Flip s t ∧ b = M.encode t

def ExitCost (M : MoveModel m G) : Prop :=
  ∀ s b c, M.move (M.encode s) b c → ¬ InFamily M b →
    (FeatureCount M (M.encode s) b : ℝ) / 4 + 1 / 2 ≤ c

inductive Walk (M : MoveModel m G) : G → G → ℝ → Prop
  | nil (a) : Walk M a a 0
  | cons {a b c x y} : M.move a b x → Walk M b c y → Walk M a c (x + y)

structure Problem (m : ℕ) (V : Type*) [DecidableEq V] where
  edges : Finset (V × V)
  weight : V × V → ℝ
  nonnegative : ∀ e ∈ edges, 0 ≤ weight e
  observed : Finset V
  terminal : V → Bits m

def HasPath (P : Problem m V) (a b : V) : Prop :=
  Relation.ReflTransGen (fun x y => (x,y) ∈ P.edges ∨ (y,x) ∈ P.edges) a b

def BinaryCost (P : Problem m V) (x : V → Bool) : ℝ :=
  ∑ e ∈ P.edges, if x e.1 = x e.2 then 0 else P.weight e

def BinaryOptimum (P : Problem m V) (i : Fin m) (v : ℝ) : Prop :=
  (∃ x : V → Bool, (∀ u ∈ P.observed, x u = P.terminal u i) ∧ BinaryCost P x = v) ∧
  ∀ x : V → Bool, (∀ u ∈ P.observed, x u = P.terminal u i) → v ≤ BinaryCost P x

structure History (M : MoveModel m G) (P : Problem m V) where
  assignment : V → G
  fixed : ∀ v ∈ P.observed, assignment v = M.encode (P.terminal v)
  edgeCost : V × V → ℝ
  paths : ∀ e ∈ P.edges, Walk M (assignment e.1) (assignment e.2) (edgeCost e)

def Score {M : MoveModel m G} {P : Problem m V} (h : History M P) : ℝ :=
  ∑ e ∈ P.edges, P.weight e * h.edgeCost e

abbrev Sign (n : ℕ) := Fin n × Bool
abbrev Extremity (n : ℕ) := Fin n × Bool
abbrev Adjacency (n : ℕ) := Finset (Extremity n)

def WordOK {n : ℕ} (w : List (Sign n)) : Prop :=
  (w.map Prod.fst).Nodup ∧ w.length = n

abbrev LinearGenome (n : ℕ) := {w : List (Sign n) // WordOK w}

def ReverseSigned {n : ℕ} (w : List (Sign n)) : List (Sign n) :=
  w.reverse.map fun a => (a.1, !a.2)

def Assemble {n m : ℕ} (guards : Fin (m+1) → List (Sign n))
    (blocks : Fin m → List (Sign n)) (s : Bits m) : List (Sign n) :=
  (List.ofFn fun i : Fin m =>
    guards i.castSucc ++ if s i then ReverseSigned (blocks i) else blocks i).flatten
      ++ guards (Fin.last m)

structure Layout (n m : ℕ) where
  guards : Fin (m+1) → List (Sign n)
  blocks : Fin m → List (Sign n)
  guard_nonempty : ∀ i, guards i ≠ []
  block_nonempty : ∀ i, blocks i ≠ []
  valid : ∀ s, WordOK (Assemble guards blocks s)

def Joint {n : ℕ} (a b : Sign n) : Adjacency n := {(a.1, !a.2), (b.1, b.2)}

def LinearAdj {n : ℕ} (g : LinearGenome n) : Finset (Adjacency n) :=
  ((g.val.zip g.val.tail).map fun p => Joint p.1 p.2).toFinset

def LayoutEdge {n m : ℕ} (L : Layout n m) (i : Fin m) (j : Fin 4) :
    Option (Adjacency n) := do
  let w := if j.val < 2 then L.blocks i else ReverseSigned (L.blocks i)
  if j.val % 2 = 0 then
    let a ← (L.guards i.castSucc).getLast?
    let b ← w.head?
    return Joint a b
  else
    let a ← w.getLast?
    let b ← (L.guards i.succ).head?
    return Joint a b

def LinearMove {n : ℕ} (a b : LinearGenome n) (c : ℝ) : Prop :=
  c = 1 ∧ ∃ i j : ℕ, i < j ∧ j ≤ a.val.length ∧
    b.val = a.val.take i ++ ReverseSigned ((a.val.drop i).take (j-i)) ++ a.val.drop j

def LinearModel {n m : ℕ} (L : Layout n m) : MoveModel m (LinearGenome n) where
  encode := fun s => ⟨Assemble L.guards L.blocks s, L.valid s⟩
  feature := fun g i j =>
    ((LayoutEdge L i j).map fun f => decide (f ∈ LinearAdj g)).getD false
  move := LinearMove


def MatchingOK {n : ℕ} (J : Finset (Adjacency n)) : Prop :=
  (∀ a ∈ J, a.card = 2) ∧
  ∀ a ∈ J, ∀ b ∈ J, a ≠ b → Disjoint a b

abbrev DCJGenome (n : ℕ) := {J : Finset (Adjacency n) // MatchingOK J}

def UsedEnds {n : ℕ} (J : Finset (Adjacency n)) : Finset (Extremity n) :=
  J.biUnion id

/-- The four standard DCJ cases in the partial matching representation. -/
def DCJMove {n : ℕ} (a b : DCJGenome n) (c : ℝ) : Prop :=
  let removed := a.val \ b.val
  let added := b.val \ a.val
  c = 1 ∧
    ((removed.card = 2 ∧ added.card = 2 ∧ UsedEnds removed = UsedEnds added) ∨
     (removed.card = 1 ∧ added.card = 1 ∧ ((UsedEnds removed) ∩ (UsedEnds added)).card = 1) ∨
     (removed.card = 1 ∧ added.card = 0) ∨ (removed.card = 0 ∧ added.card = 1))

def DCJModel {n m : ℕ} (L : Layout n m)
    (wellFormed : ∀ s, MatchingOK (LinearAdj ((LinearModel L).encode s))) :
    MoveModel m (DCJGenome n) where
  encode := fun s => ⟨LinearAdj ((LinearModel L).encode s), wellFormed s⟩
  feature := fun g i j =>
    ((LayoutEdge L i j).map fun f => decide (f ∈ g.val)).getD false
  move := DCJMove

end GuardedBlocks
