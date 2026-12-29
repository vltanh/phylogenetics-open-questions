module

public import FoldingGap.GeneDefs

@[expose] public section

noncomputable section
namespace FoldingGap
open Finset
open scoped Classical BigOperators

variable {V W S : Type}

def TreePoint (N : Graph V S) (p : V) := 2 ≤ (N.children p).length
def Hybrid (N : Graph V S) (p : V) := 2 ≤ (N.parents p).length
abbrev Trunk (N : Graph V S) := {v : V // TreePoint N v}

def sire (N : Graph V S) (a : S) := (N.parents (N.leaf a)).headD N.root

def socket (N : Graph V S) (a : S) :=
  if Hybrid N (sire N a) then sire N a else N.leaf a

def Matches (N : Graph V S) (M : Graph W S) :=
  ∃ e : V ≃ W, e N.root = M.root ∧ (∀ a, e (N.leaf a) = M.leaf a) ∧
    ∀ p q, Arc N p q ↔ Arc M (e p) (e q)

variable [Fintype V] [Fintype S]

def crown (N : Graph V S) (p : V) := univ.filter fun a => Reach N p (N.leaf a)

def Valid.openTree {N : Graph V S} (ok : Valid N) : Gene (Trunk N) S where
  root := ⟨N.top,ok.top_branches⟩
  branch i := univ.filter fun j => Arc N i.val j.val
  buds i := (univ.filter fun a => Arc N i.val (socket N a)).toList
  tick i := N.rank i.val
  colors i := crown N i.val
  spec _ := False

def outputs (N : Graph V S) := ∃ (I : Type) (_ : Fintype I) (T : Gene I S),
  T.Good ∧ T.well ∧ Matches T.network N

def trees (N : Graph V S) := (univ.filter (TreePoint N)).card

def hybrids (N : Graph V S) := (univ.filter (Hybrid N)).card

def arcCount (N : Graph V S) := ∑ v, (N.parents v).length

def excess (N : Graph V S) := ∑ v, ((N.parents v).length - 1)

/-- Connectivity in the undirected graph with z removed.
The endpoints are supplied separately and must differ from z. -/
def avoiding (N : Graph V S) (z : V) := Relation.ReflTransGen
  (fun x y => x ≠ z ∧ y ≠ z ∧ (Arc N x y ∨ Arc N y x))

def together (N : Graph V S) (u v : V) :=
  ∀ z, u ≠ z → v ≠ z → avoiding N z u v

def commonBlock (N : Graph V S) (B : Finset V) :=
  (∀ u ∈ B, Hybrid N u) ∧ ∀ u ∈ B, ∀ v ∈ B, together N u v

def level (N : Graph V S) :=
  (univ.filter (commonBlock N)).sup card

structure Costs where
  h : ℕ
  r : ℕ
  t : ℕ
  v : ℕ
  e : ℕ
  l : ℕ
  deriving DecidableEq, Repr

instance : LE Costs where
  le c d := c.h ≤ d.h ∧ c.r ≤ d.r ∧ c.t ≤ d.t ∧ c.v ≤ d.v ∧ c.e ≤ d.e ∧ c.l ≤ d.l

def costs (N : Graph V S) := Costs.mk (hybrids N) (excess N) (trees N) (Fintype.card V)
  (arcCount N) (level N)

def floorCost (s : ℕ) (positive : Bool) :=
  if positive then Costs.mk 1 1 2 (s+4) (s+4) 1 else Costs.mk 0 0 1 (s+2) (s+1) 0

def ceilingCost (s g : ℕ) :=
  let m := min s (g-s)
  Costs.mk m (g-s) (g-1) (g+s+m) (2*g-1+m) m

def NoTree {I : Type} (T : Gene I S) := ∀ (W : Type) [Fintype W] (N : Graph W S),
  Valid N → Reconciles T N → 1 ≤ hybrids N

end FoldingGap
