module

public import Mathlib

@[expose] public section

/-!
The semantic objects are finite, explicitly tagged unfoldings.  No hypothesis
asserting correctness of a dynamic program or switching correspondence occurs
in these definitions.  `At` is a recursive LCA embedding: either both child
roots coincide with the host root, one does and the other is strictly below,
or they occupy different host branches.  `Down` continues an entering lineage.

The graph-to-unfolding representation and memoized graph implementation are
discussed separately in the manuscript; the formal claims use this exact model.
-/

namespace WeightedLoss

abbrev Literal := ℕ × Bool
abbrev Switching := ℕ → Bool
abbrev Score := ℕ × ℕ

def Literal.neg (x : Literal) : Literal := (x.1, !x.2)

def Satisfied (θ : Switching) (xs : List Literal) : Prop :=
  ∀ x ∈ xs, θ x.1 = x.2

inductive Tag where
  | solid
  | optionalLeft (keep : Literal)
  | optionalRight (keep : Literal)
  deriving DecidableEq

def Tag.keepReq : Tag → List Literal
  | .solid => []
  | .optionalLeft x | .optionalRight x => [x]

def Tag.directLeft : Tag → List Literal
  | .optionalLeft x => [x]
  | _ => []

def Tag.directRight : Tag → List Literal
  | .optionalRight x => [x]
  | _ => []

def Tag.leftReq : Tag → List Literal
  | .solid => []
  | .optionalLeft x => [x]
  | .optionalRight x => [x.neg]

def Tag.rightReq : Tag → List Literal
  | .solid => []
  | .optionalLeft x => [x.neg]
  | .optionalRight x => [x]

def Tag.leftWeight : Tag → ℕ
  | .optionalRight _ => 0
  | _ => 1

def Tag.rightWeight : Tag → ℕ
  | .optionalLeft _ => 0
  | _ => 1

inductive Host where
  | leaf (species : ℕ)
  | unary (child : Host)
  | branch (tag : Tag) (left right : Host)
  deriving DecidableEq

inductive Gene where
  | leaf (species : ℕ)
  | fork (left right : Gene)
  deriving DecidableEq

def Gene.nodes : Gene → ℕ
  | .leaf _ => 1
  | .fork a b => a.nodes + b.nodes + 1

def Gene.leaves : Gene → ℕ
  | .leaf _ => 1
  | .fork a b => a.leaves + b.leaves

def Gene.internals : Gene → ℕ
  | .leaf _ => 0
  | .fork a b => a.internals + b.internals + 1

def Host.nodes : Host → ℕ
  | .leaf _ => 1
  | .unary a => a.nodes + 1
  | .branch _ a b => a.nodes + b.nodes + 1

def Host.prune (θ : Switching) : Host → Host
  | .leaf a => .leaf a
  | .unary h => h.prune θ
  | .branch .solid a b => .branch .solid (a.prune θ) (b.prune θ)
  | .branch (.optionalLeft x) a b =>
      if θ x.1 = x.2 then .branch .solid (a.prune θ) (b.prune θ) else b.prune θ
  | .branch (.optionalRight x) a b =>
      if θ x.1 = x.2 then .branch .solid (a.prune θ) (b.prune θ) else a.prune θ

def RootKept (θ : Switching) : Host → Prop
  | .leaf _ => True
  | .unary _ => False
  | .branch .solid _ _ => True
  | .branch (.optionalLeft x) _ _ | .branch (.optionalRight x) _ _ => θ x.1 = x.2

def joinScore (p q : Score) (d l : ℕ) : Score := (p.1 + q.1 + d, p.2 + q.2 + l)
def shiftLoss (p : Score) (l : ℕ) : Score := (p.1, p.2 + l)

mutual
  inductive At : Gene → Host → Type
    | leaf (x : ℕ) : At (.leaf x) (.leaf x)
    | both {a b : Gene} {h : Host} (left : At a h) (right : At b h) : At (.fork a b) h
    | oneLL {a b : Gene} {t : Tag} {l r : Host}
        (left : At a (.branch t l r)) (right : Down b l) : At (.fork a b) (.branch t l r)
    | oneLR {a b : Gene} {t : Tag} {l r : Host}
        (left : At a (.branch t l r)) (right : Down b r) : At (.fork a b) (.branch t l r)
    | oneRL {a b : Gene} {t : Tag} {l r : Host}
        (left : Down a l) (right : At b (.branch t l r)) : At (.fork a b) (.branch t l r)
    | oneRR {a b : Gene} {t : Tag} {l r : Host}
        (left : Down a r) (right : At b (.branch t l r)) : At (.fork a b) (.branch t l r)
    | split {a b : Gene} {t : Tag} {l r : Host}
        (left : Down a l) (right : Down b r) : At (.fork a b) (.branch t l r)
    | splitRev {a b : Gene} {t : Tag} {l r : Host}
        (left : Down a r) (right : Down b l) : At (.fork a b) (.branch t l r)

  inductive Down : Gene → Host → Type
    | here {g : Gene} {h : Host} (root : At g h) : Down g h
    | unary {g : Gene} {h : Host} (down : Down g h) : Down g (.unary h)
    | left {g : Gene} {t : Tag} {l r : Host} (down : Down g l) : Down g (.branch t l r)
    | right {g : Gene} {t : Tag} {l r : Host} (down : Down g r) : Down g (.branch t l r)
end

mutual
  def At.score : {g : Gene} → {h : Host} → At g h → Score
    | _, _, .leaf _ => (0, 0)
    | _, _, .both a b => joinScore a.score b.score 1 0
    | _, _, .oneLL a b => joinScore a.score b.score 1 1
    | _, _, .oneLR a b => joinScore a.score b.score 1 1
    | _, _, .oneRL a b => joinScore a.score b.score 1 1
    | _, _, .oneRR a b => joinScore a.score b.score 1 1
    | _, _, .split a b => joinScore a.score b.score 0 0
    | _, _, .splitRev a b => joinScore a.score b.score 0 0

  def Down.score : {g : Gene} → {h : Host} → Down g h → Score
    | _, _, .here a => a.score
    | _, _, .unary a => a.score
    | _, .branch t _ _, .left a => shiftLoss a.score t.leftWeight
    | _, .branch t _ _, .right a => shiftLoss a.score t.rightWeight
end

mutual
  def At.requirements : {g : Gene} → {h : Host} → At g h → List Literal
    | _, _, .leaf _ => []
    | _, _, .both a b => a.requirements ++ b.requirements
    | _, .branch t _ _, .oneLL a b => (a.requirements ++ b.requirements) ++ t.directLeft
    | _, .branch t _ _, .oneLR a b => (a.requirements ++ b.requirements) ++ t.directRight
    | _, .branch t _ _, .oneRL a b => (a.requirements ++ b.requirements) ++ t.directLeft
    | _, .branch t _ _, .oneRR a b => (a.requirements ++ b.requirements) ++ t.directRight
    | _, .branch t _ _, .split a b => (a.requirements ++ b.requirements) ++ t.keepReq
    | _, .branch t _ _, .splitRev a b => (a.requirements ++ b.requirements) ++ t.keepReq

  def Down.requirements : {g : Gene} → {h : Host} → Down g h → List Literal
    | _, _, .here a => a.requirements
    | _, _, .unary a => a.requirements
    | _, .branch t _ _, .left a => a.requirements ++ t.leftReq
    | _, .branch t _ _, .right a => a.requirements ++ t.rightReq
end

def SameDupLeLoss (p q : Score) : Prop := p.1 = q.1 ∧ p.2 ≤ q.2

def AtScores (g : Gene) (h : Host) : Set Score := {p | ∃ a : At g h, a.score = p}
def DownScores (g : Gene) (h : Host) : Set Score := {p | ∃ a : Down g h, a.score = p}

def weightedCost (α β : ℝ) (p : Score) : ℝ := α * p.1 + β * p.2

def pareto (A : Set Score) : Set Score :=
  {p | p ∈ A ∧ ∀ q ∈ A, q.1 ≤ p.1 → q.2 ≤ p.2 → q = p}

def profile (A : Set Score) : Set Score :=
  {p | p ∈ A ∧ ∀ q ∈ A, q.1 = p.1 → p.2 ≤ q.2}

def convolution (A B : Set Score) (d l : ℕ) : Set Score :=
  {p | ∃ a ∈ A, ∃ b ∈ B, p = joinScore a b d l}

inductive Subhost : Host → Host → Prop
  | here (h : Host) : Subhost h h
  | unary {h k : Host} (hsub : Subhost h k) : Subhost (.unary h) k
  | left {t : Tag} {l r k : Host} (hsub : Subhost l k) : Subhost (.branch t l r) k
  | right {t : Tag} {l r k : Host} (hsub : Subhost r k) : Subhost (.branch t l r) k

def Refines (A B : Set Score) : Prop :=
  B ⊆ A ∧ ∀ p ∈ A, ∃ q ∈ B, SameDupLeLoss q p

def Gene.crossWork : Gene → ℕ
  | .leaf _ => 0
  | .fork a b => a.crossWork + b.crossWork + a.leaves * b.leaves

def Gene.scanWork : Gene → ℕ
  | .leaf _ => 1
  | .fork a b => a.scanWork + b.scanWork + a.leaves + b.leaves

def calls : ℕ → ℕ
  | 0 => 1
  | k + 1 => 2 * calls k + 1

structure Event where
  leftDistance : ℕ
  rightDistance : ℕ
  duplicate : Bool
  deriving DecidableEq

def Event.dup (e : Event) : ℤ := if e.duplicate then 1 else 0

def Event.dc (e : Event) : ℤ := (e.leftDistance : ℤ) + e.rightDistance - 2

def Event.loss (e : Event) : ℤ :=
  if e.duplicate then (e.leftDistance : ℤ) + e.rightDistance
  else (e.leftDistance : ℤ) + e.rightDistance - 2

end WeightedLoss
