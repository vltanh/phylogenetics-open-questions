import Mathlib

namespace PrimeCertificates

open scoped BigOperators

abbrev Value := WithBot ℤ
abbrev Glyph := Option ℕ
abbrev Coord := ℕ × ℕ

inductive Move
  | both | left | right
  deriving DecidableEq, Fintype

abbrev Edge := Coord × Move
abbrev GapState (L : ℕ) := Option (Bool × Fin L)
abbrev Joint (d L : ℕ) := Fin d → GapState L
abbrev Event := Option Move

structure Lines (L : ℕ) where
  slope : Fin L → ℕ
  opening : Fin L → ℕ

structure Profile (m n L : ℕ) where
  left : Fin m → List Glyph
  right : Fin n → List Glyph
  widthLeft : ℕ
  widthRight : ℕ
  weight : Fin m → Fin n → ℕ
  substitution : ℕ → ℕ → ℤ
  lines : Lines L

def Profile.valid {m n L : ℕ} (P : Profile m n L) : Prop :=
  (∀ i, (P.left i).length = P.widthLeft) ∧
  (∀ j, (P.right j).length = P.widthRight)

def delta : Move → Coord
  | .both => (1, 1)
  | .left => (1, 0)
  | .right => (0, 1)

def advance (x : Coord) (a : Move) : Coord := (x.1 + (delta a).1, x.2 + (delta a).2)

def vertices (x : Coord) : List Move → List Coord
  | [] => [x]
  | a :: as => x :: vertices (advance x a) as

def edges (x : Coord) : List Move → List Edge
  | [] => []
  | a :: as => (x, a) :: edges (advance x a) as

def complete {m n L : ℕ} (P : Profile m n L) (as : List Move) : Prop :=
  as.foldl advance (0, 0) = (P.widthLeft, P.widthRight)

def legalEdge {m n L : ℕ} (P : Profile m n L) (edge : Edge) : Prop :=
  (advance edge.1 edge.2).1 ≤ P.widthLeft ∧ (advance edge.1 edge.2).2 ≤ P.widthRight

def glyph (row : List Glyph) (i : ℕ) : Glyph :=
  (row[i]?).getD none

def symbols {m n L : ℕ} (P : Profile m n L) (p : Fin m) (q : Fin n) (e : Edge) :
    Glyph × Glyph :=
  (if (delta e.2).1 = 0 then none else glyph (P.left p) e.1.1,
   if (delta e.2).2 = 0 then none else glyph (P.right q) e.1.2)

def pairEvent (a b : Glyph) : Event :=
  match a, b with
  | none, none => none
  | some _, none => some .left
  | none, some _ => some .right
  | some _, some _ => some .both

def eventAt {m n L : ℕ} (P : Profile m n L) (p : Fin m) (q : Fin n) (e : Edge) : Event :=
  pairEvent (symbols P p q e).1 (symbols P p q e).2

def orientation : Move → Option Bool
  | .left => some false
  | .right => some true
  | .both => none

noncomputable def gapReward {L : ℕ} (g : Lines L) (len : ℕ) : ℤ :=
  if len = 0 then 0 else
    (Finset.univ.sup fun i : Fin L => ((-((g.slope i * len + g.opening i : ℕ) : ℤ) : ℤ) : Value)).unbotD 0

noncomputable def gapsFrom {L : ℕ} (g : Lines L) (d : Option Bool) (k : ℕ) :
    List Event → ℤ
  | [] => gapReward g k
  | none :: fs => gapsFrom g d k fs
  | some .both :: fs => gapReward g k + gapsFrom g none 0 fs
  | some .left :: fs =>
      if d = some false then gapsFrom g d (k + 1) fs
      else gapReward g k + gapsFrom g (some false) 1 fs
  | some .right :: fs =>
      if d = some true then gapsFrom g d (k + 1) fs
      else gapReward g k + gapsFrom g (some true) 1 fs

noncomputable def pairGaps {m n L : ℕ} (P : Profile m n L) (p : Fin m) (q : Fin n)
    (as : List Move) : ℤ :=
  gapsFrom P.lines none 0 ((edges (0, 0) as).map (eventAt P p q))

def subScore {m n L : ℕ} (P : Profile m n L) (p : Fin m) (q : Fin n)
    (as : List Move) : ℤ :=
  ((edges (0, 0) as).map fun e =>
    match symbols P p q e with
    | (some a, some b) => P.substitution a b
    | _ => 0).sum

noncomputable def crossScore {m n L : ℕ} (P : Profile m n L) (as : List Move) : ℤ :=
  ∑ p, ∑ q, (P.weight p q : ℤ) * (pairGaps P p q as + subScore P p q as)

def classWeight {m n L a b : ℕ} (P : Profile m n L)
    (leftClass : Fin m → Fin a) (rightClass : Fin n → Fin b) (i : Fin a) (j : Fin b) : ℕ :=
  ∑ p ∈ Finset.univ.filter (fun p => leftClass p = i),
    ∑ q ∈ Finset.univ.filter (fun q => rightClass q = j), P.weight p q

noncomputable def groupedScore {m n L a b : ℕ} (P : Profile m n L)
    (leftClass : Fin m → Fin a) (rightClass : Fin n → Fin b)
    (leftRep : Fin a → Fin m) (rightRep : Fin b → Fin n) (as : List Move) : ℤ :=
  (∑ i, ∑ j, (classWeight P leftClass rightClass i j : ℤ) *
    pairGaps P (leftRep i) (rightRep j) as) +
  (∑ p, ∑ q, (P.weight p q : ℤ) * subScore P p q as)

def regimeCost {L : ℕ} (g : Lines L) (w : ℕ) (e : Event)
    (a b : GapState L) : Value :=
  match e with
  | none => if a = b then 0 else ⊥
  | some .both => if b = none then 0 else ⊥
  | some v =>
      match b with
      | none => ⊥
      | some (direction, line) =>
          if orientation v ≠ some direction then ⊥
          else if a = b then ((-((w * g.slope line : ℕ) : ℤ) : ℤ) : Value)
          else if a.map Prod.fst = some direction then ⊥
          else ((-((w * (g.slope line + g.opening line) : ℕ) : ℤ) : ℤ) : Value)

noncomputable def pairTrace {L : ℕ} (g : Lines L) (w : ℕ) (s : GapState L) :
    List Event → Value
  | [] => 0
  | e :: es => Finset.univ.sup (fun t => regimeCost g w e s t + pairTrace g w t es)

noncomputable def groupedTraceScore {m n L a b : ℕ} (P : Profile m n L)
    (lc : Fin m → Fin a) (rc : Fin n → Fin b)
    (lr : Fin a → Fin m) (rr : Fin b → Fin n) (as : List Move) : Value :=
  (∑ i, ∑ j, pairTrace P.lines (classWeight P lc rc i j) none
    ((edges (0, 0) as).map (eventAt P (lr i) (rr j)))) +
  ((∑ p, ∑ q, (P.weight p q : ℤ) * subScore P p q as : ℤ) : Value)

noncomputable def jointStep {d L : ℕ} (g : Lines L) (w : Fin d → ℕ)
    (e : Fin d → Event) (s t : Joint d L) : Value :=
  ∑ i, regimeCost g (w i) (e i) (s i) (t i)

noncomputable def applyAxis {d L : ℕ} (g : Lines L) (w : Fin d → ℕ)
    (e : Fin d → Event) (V : Joint d L → Value) (i : Fin d) (t : Joint d L) : Value :=
  Finset.univ.sup (fun old => V (Function.update t i old) + regimeCost g (w i) (e i) old (t i))

noncomputable def jointBlock {d L : ℕ} (g : Lines L) (w : Fin d → ℕ) (s t : Joint d L) :
    List (Fin d → Event) → Value
  | [] => if s = t then 0 else ⊥
  | e :: es => Finset.univ.sup (fun u => jointStep g w e s u + jointBlock g w u t es)

def words : ℕ → Finset (List Move)
  | 0 => {[]}
  | k + 1 => insert [] (Finset.univ.biUnion fun a : Move => (words k).image (List.cons a))

noncomputable def optimum {m n L : ℕ} (P : Profile m n L) : Value := by
  classical
  exact ((words (P.widthLeft + P.widthRight)).filter (complete P)).sup
    (fun as => (crossScore P as : Value))

def ungapped (row : List Glyph) : List Glyph := row.filter Option.isSome

def singlePair {m n L : ℕ} (P : Profile m n L) (p : Fin m) (q : Fin n) : Profile 1 1 L where
  left _ := ungapped (P.left p)
  right _ := ungapped (P.right q)
  widthLeft := (ungapped (P.left p)).length
  widthRight := (ungapped (P.right q)).length
  weight _ _ := 1
  substitution := P.substitution
  lines := P.lines

def residuePosition (row : List Glyph) (i : ℕ) : ℕ := (ungapped (row.take i)).length

def pairNode {m n L : ℕ} (P : Profile m n L) (p : Fin m) (q : Fin n) (x : Coord) :
    Coord :=
  (residuePosition (P.left p) x.1, residuePosition (P.right q) x.2)

def passes (as : List Move) (x : Coord) (e : Event) : Prop :=
  match e with
  | none => x ∈ vertices (0, 0) as
  | some a => (x, a) ∈ edges (0, 0) as

noncomputable def pairThrough {m n L : ℕ} (P : Profile m n L) (p : Fin m) (q : Fin n)
    (e : Edge) : Value := by
  classical
  let Q := singlePair P p q
  exact ((words (Q.widthLeft + Q.widthRight)).filter fun as =>
    complete Q as ∧ passes as (pairNode P p q e.1) (eventAt P p q e)).sup
      (fun as => (crossScore Q as : Value))

noncomputable def throughBound {m n L : ℕ} (P : Profile m n L) (e : Edge) : Value :=
  ∑ p, ∑ q ∈ Finset.univ.filter (fun q => P.weight p q > 0),
    P.weight p q • pairThrough P p q e

noncomputable def splitBound {m n L : ℕ} (P : Profile m n L) : Value :=
  ∑ p, ∑ q ∈ Finset.univ.filter (fun q => P.weight p q > 0),
    P.weight p q • optimum (singlePair P p q)

end PrimeCertificates
