module
public import Mathlib
@[expose] public section
-- BEGIN SHARED DEFINITIONS
namespace GuideQuartet
open Finset
abbrev Col := Fin 4 → Fin 4
abbrev Shape := Fin 3
abbrev Weights := Col → ℚ
def order (h : Shape) : Fin 4 → Fin 4 :=
  if h = 0 then ![0,1,2,3] else if h = 1 then ![0,2,1,3] else ![0,3,1,2]
def change (a b : Fin 4) : ℕ := if a = b then 0 else 1
def mismatch (f : Col) (i j : Fin 4) := change (f i) (f j)
def states (f : Col) := (Finset.univ.image f).card
def supports (h : Shape) (f : Col) : Prop :=
  let v := fun i => f (order h i)
  v 0 = v 1 ∧ v 2 = v 3 ∧ v 0 ≠ v 2
instance (h : Shape) (f : Col) : Decidable (supports h f) := by
  unfold supports
  infer_instance
def neutral (f : Col) := ∀ h : Shape, ¬supports h f
instance (f : Col) : Decidable (neutral f) := by
  unfold neutral
  infer_instance
def siteCost (h : Shape) (f : Col) : ℕ :=
  let v := fun i => f (order h i)
  Finset.univ.inf' Finset.univ_nonempty (fun a : Fin 4 =>
    Finset.univ.inf' Finset.univ_nonempty (fun b : Fin 4 =>
      change a (v 0) + change a (v 1) + change a b + change b (v 2) + change b (v 3)))
def pairDist (w : Weights) (i j : Fin 4) : ℚ := ∑ f : Col, w f * mismatch f i j
def nuisance (w : Weights) (i j : Fin 4) : ℚ :=
  ∑ f : Col, if neutral f then w f * mismatch f i j else 0
def supportW (w : Weights) (h : Shape) : ℚ := ∑ f : Col, if supports h f then w f else 0
def signal (w : Weights) : ℚ := ∑ h : Shape, supportW w h
def neutralW (w : Weights) : ℚ := ∑ f : Col, if neutral f then w f * (states f - 1 : ℕ) else 0
def lengthOn (w : Weights) (h : Shape) : ℚ := ∑ f : Col, w f * siteCost h f
def minPair (d : Fin 4 → Fin 4 → ℚ) (h : Shape) : ℚ :=
  let t := order h
  min (d (t 0) (t 1)) (d (t 2) (t 3))
def guided (w : Weights) (g : Shape) := ∀ t, minPair (pairDist w) g ≤ minPair (pairDist w) t
def uniquePair (w : Weights) (g : Shape) :=
  ∃ (i j : Fin 4), i < j ∧ ({i,j} = ({order g 0,order g 1} : Finset (Fin 4)) ∨
    {i,j} = ({order g 2,order g 3} : Finset (Fin 4))) ∧
    ∀ a b : Fin 4, a < b → (a,b) ≠ (i,j) → pairDist w i j < pairDist w a b
def optimal (w : Weights) (g : Shape) := ∀ t, lengthOn w g ≤ lengthOn w t
def update (w : Weights) (g : Shape) : Weights :=
  fun f => w f * (states f : ℚ) / ((siteCost g f : ℚ) + 1)
def counts (a : List Col) : Weights := fun f => (a.count f : ℚ)
def variableSites (a : List Col) := a.countP (fun f => decide (1 < states f))
def family (k b : ℕ) : List Col :=
  List.replicate k ![1,1,0,0] ++ List.replicate b ![0,1,0,0] ++ List.replicate b ![0,0,0,1]
def threeSites : List Col := [![0,0,1,1],![0,1,0,2],![0,1,0,2]]

/-- A global alignment is the list of paired indices. Unpaired indices are gaps. -/
structure Matching (n : ℕ) where
  pairs : Finset (Fin n × Fin n)
  ordered : ∀ a ∈ pairs, ∀ b ∈ pairs, (a.1 < b.1 ↔ a.2 < b.2)
  singleL : ∀ a ∈ pairs, ∀ b ∈ pairs, a.1 = b.1 → a.2 = b.2
  singleR : ∀ a ∈ pairs, ∀ b ∈ pairs, a.2 = b.2 → a.1 = b.1

def diagonal (n : ℕ) : Finset (Fin n × Fin n) := Finset.univ.image fun i => (i,i)
def guarded {n : ℕ} (slots : Finset (Fin n)) (pay : Fin n → Fin n → ℚ) : Prop :=
  (∀ i ∈ slots, ∀ j ∈ slots, i < j → slots.card < j.val - i.val) ∧
  (∀ i j, 0 ≤ pay i j ∧ pay i j ≤ 1) ∧
  (∀ i, i ∉ slots → pay i i = 1) ∧
  (∀ i j, ((i ∈ slots) ↔ j ∉ slots) → pay i j = 0)

inductive Tree where
  | leaf : ℕ → Tree
  | join : Tree → Tree → Tree
  deriving DecidableEq

def leaves : Tree → Finset ℕ
  | .leaf i => {i}
  | .join a b => leaves a ∪ leaves b

def fitch (site : ℕ → Bool) : Tree → (Finset Bool × ℕ)
  | .leaf i => ({site i},0)
  | .join a b =>
    let (s,u) := fitch site a
    let (t,v) := fitch site b
    if (s ∩ t).Nonempty then (s ∩ t,u+v) else (s ∪ t,u+v+1)

def clades : Tree → Finset (Finset ℕ)
  | .leaf _ => ∅
  | .join a b => insert (leaves a ∪ leaves b) (clades a ∪ clades b)
def key (t : Tree) : Finset (Finset ℕ) :=
  ((clades t).image fun a => if 0 ∈ a then leaves t \ a else a).filter
    fun a => 1 < a.card ∧ 1 < (leaves t \ a).card

abbrev Site := ℕ → Bool
def localState (pattern : Fin 4) (i : ℕ) : Bool :=
  if pattern = 0 then true
  else if pattern = 1 then decide (i = 0 ∨ i = 1)
  else if pattern = 2 then decide (i = 1)
  else decide (i = 3)

def groupSite (g : ℕ) (pattern : Fin 4) : Site :=
  fun i => if i/4 = g then localState pattern (i%4) else false

def siteCopies (k : ℕ) (pattern : Fin 4) : ℕ :=
  if pattern = 0 then 3*k+3 else if pattern = 1 then k else k+1

def groupData (m k : ℕ) : List Site := (List.range m).flatMap fun g =>
  List.replicate (siteCopies k 0) (groupSite g 0) ++
  List.replicate (siteCopies k 1) (groupSite g 1) ++
  List.replicate (siteCopies k 2) (groupSite g 2) ++
  List.replicate (siteCopies k 3) (groupSite g 3)

def groupLength (m k : ℕ) (t : Tree) : ℕ := ((groupData m k).map fun f => (fitch f t).2).sum
def matrix (m k : ℕ) (base : Option Tree) (i j : ℕ) : ℚ :=
  ((groupData m k).map fun f =>
    let weight : ℚ := match base with
      | none => 1
      | some t => (((Finset.range (4*m)).image f).card : ℚ) / ((fitch f t).2 + 1 : ℚ)
    if f i = f j then 0 else weight).sum

def meanDist (d : ℕ → ℕ → ℚ) (a b : Tree) : ℚ :=
  (∑ i ∈ leaves a, ∑ j ∈ leaves b, d i j) / ((leaves a).card * (leaves b).card : ℚ)

inductive Agglomerates (d : ℕ → ℕ → ℚ) : Finset Tree → Tree → Prop
  | done (a : Tree) : Agglomerates d {a} a
  | step {f : Finset Tree} {a b t : Tree} (ha : a ∈ f) (hb : b ∈ f) (hab : a ≠ b)
      (hmin : ∀ u ∈ f, ∀ v ∈ f, u ≠ v → meanDist d a b ≤ meanDist d u v)
      (next : Agglomerates d (insert (.join a b) ((f.erase a).erase b)) t) :
      Agglomerates d f t

def runs (m k : ℕ) (base : Option Tree) (t : Tree) :=
  Agglomerates (matrix m k base) ((Finset.range (4*m)).image Tree.leaf) t
def wellFormed : Tree → Prop
  | .leaf _ => True
  | .join a b => wellFormed a ∧ wellFormed b ∧ Disjoint (leaves a) (leaves b)

end GuideQuartet
-- END SHARED DEFINITIONS
