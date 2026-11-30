module

public import Mathlib

@[expose] public section

-- BEGIN SHARED DEFINITIONS
namespace QuotientHash

inductive Base where
  | A | C | G | T
  deriving DecidableEq, Fintype

inductive Merge where
  | AC | AG | AT | CG
  deriving DecidableEq, Fintype

def complement : Base → Base
  | .A => .T
  | .C => .G
  | .G => .C
  | .T => .A

def replace (p : Merge) (b : Base) : Base :=
  match p, b with
  | .AC, .A => .C
  | .AG, .A => .G
  | .AT, .A => .T
  | .CG, .C => .G
  | _, _ => b

def digit (p : Merge) (b : Base) : Fin 3 :=
  match p, b with
  | .AC, .A | .AC, .C => 0
  | .AC, .G => 1
  | .AC, .T => 2
  | .AG, .A | .AG, .G => 0
  | .AG, .C => 1
  | .AG, .T => 2
  | .AT, .A | .AT, .T => 0
  | .AT, .C => 1
  | .AT, .G => 2
  | .CG, .C | .CG, .G => 0
  | .CG, .A => 1
  | .CG, .T => 2

def decode (p : Merge) (d : Fin 3) : Base :=
  match p, d.val with
  | .AC, 0 => .C
  | .AC, 1 => .G
  | .AC, _ => .T
  | .AG, 0 => .G
  | .AG, 1 => .C
  | .AG, _ => .T
  | .AT, 0 => .T
  | .AT, 1 => .C
  | .AT, _ => .G
  | .CG, 0 => .G
  | .CG, 1 => .A
  | .CG, _ => .T

def reverseComplement (w : List Base) : List Base :=
  (w.map complement).reverse

def radix : List (Fin 3) → ℕ
  | [] => 0
  | d :: w => d.val + 3 * radix w

/-- The length component distinguishes words of different lengths. -/
def key (w : List (Fin 3)) : ℕ × ℕ := (w.length, radix w)

def twoStrands (S : Finset (List Base)) : Finset (List Base) :=
  S ∪ S.image reverseComplement

def projected (p : Merge) (S : Finset (List Base)) : Finset (List (Fin 3)) :=
  S.image (List.map (digit p))

def literalSet (p : Merge) (S : Finset (List Base)) : Finset (List Base) :=
  (twoStrands S).image (List.map (replace p))

def oneStrandLiteral (p : Merge) (S : Finset (List Base)) : Finset (List Base) :=
  S.image (List.map (replace p))

def encoded (p : Merge) (S : Finset (List Base)) : Finset (ℕ × ℕ) :=
  (projected p (twoStrands S)).image key

/-- One pass over a list of words, retaining both projected orientations. -/
def streamKeys (p : Merge) : List (List Base) → Finset (ℕ × ℕ)
  | [] => ∅
  | w :: ws => insert (key (w.map (digit p)))
      (insert (key ((reverseComplement w).map (digit p))) (streamKeys p ws))

def setStats {α : Type*} [DecidableEq α] (S T : Finset α) : ℕ × ℕ × ℕ × ℕ :=
  (S.card, T.card, (S ∩ T).card, (S ∪ T).card)

/-- Empty/empty is assigned 1; the source statistic concerns nonempty unions. -/
def jaccard {α : Type*} [DecidableEq α] (S T : Finset α) : ℚ :=
  if (S ∪ T).card = 0 then 1 else ((S ∩ T).card : ℚ) / (S ∪ T).card

end QuotientHash
-- END SHARED DEFINITIONS
