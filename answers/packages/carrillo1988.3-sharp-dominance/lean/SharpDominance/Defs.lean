module
public import Mathlib
@[expose] public section
noncomputable section

namespace SharpDominance
abbrev Row (k : Nat) := Fin k
abbrev Col (k : Nat) (α : Type) := Row k → Option α
abbrev Aln (k : Nat) (α : Type) := List (Col k α)
abbrev Event (α : Type) := Option α × Option α

inductive Dir where | left | tie | right deriving DecidableEq, Repr
open Dir

def sign (a b : Nat) : Dir := if a > b then left else if b > a then right else tie

structure Edge (k : Nat) (α : Type) where
  i : Row k
  j : Row k
  i_ne_j : i ≠ j
  leftOpen : ℝ
  rightOpen : ℝ
  left_nonneg : 0 ≤ leftOpen
  right_nonneg : 0 ≤ rightOpen
  atom : Event α → ℝ

def price (e : Edge k α) : Dir → ℝ
  | left => e.leftOpen
  | right => e.rightOpen
  | tie => 0

def eventDir (p : Event α) := sign p.1.isSome.toNat p.2.isSome.toNat

def project (e : Edge k α) (P : Aln k α) : List (Event α) :=
  (P.map (fun c => (c e.i, c e.j))).filter (fun u => u.1.isSome || u.2.isSome)

def run (e : Edge k α) (d : Dir) : List (Event α) → ℝ
  | [] => 0
  | u :: us => e.atom u + (if eventDir u = d then 0 else price e (eventDir u)) +
      run e (eventDir u) us

def score (E : List (Edge k α)) (P : Aln k α) : ℝ :=
  (E.map (fun e => run e tie (project e P))).sum

def valid (A : Aln k α) := ∀ c ∈ A, ∃ i, (c i).isSome = true
def rowWord (A : Aln k α) (i : Row k) := A.filterMap (fun c => c i)
def spells (A : Aln k α) (w : Row k → List α) := valid A ∧ ∀ i, rowWord A i = w i

def lastRank : Aln k α → Row k → Nat
  | [], _ => 0
  | c :: cs, i =>
    let h := lastRank cs i
    if h = 0 then (c i).isSome.toNat else h + 1

def past (e : Edge k α) (P : Aln k α) := sign (lastRank P e.i) (lastRank P e.j)
def first (e : Edge k α) (R : Aln k α) := past e R.reverse

def rebate (e : Edge k α) (p f : Dir) := if p = f then price e f else 0

def gain (e : Edge k α) (P Q : Aln k α) (f : Dir) :=
  rebate e (past e Q) f - rebate e (past e P) f

def bothLive (e : Edge k α) (w : Row k → List α) : Bool :=
  !(w e.i).isEmpty && !(w e.j).isEmpty

def forcedDir (e : Edge k α) (w : Row k → List α) :=
  sign (!(w e.i).isEmpty).toNat (!(w e.j).isEmpty).toNat

def freeGain (E : List (Edge k α)) (P Q : Aln k α) (w : Row k → List α) : ℝ :=
  (E.map fun e => gain e P Q (if bothLive e w then past e Q else forcedDir e w)).sum

def projectedSpells (z : List (Event α)) (x y : List α) :=
  z.filterMap Prod.fst = x ∧ z.filterMap Prod.snd = y ∧
  ∀ u ∈ z, (u.1.isSome || u.2.isSome) = true

def lowerBounds (E : List (Edge k α)) (P : Aln k α) (w : Row k → List α)
    (L : Edge k α → ℝ) := ∀ e ∈ E, ∀ z, projectedSpells z (w e.i) (w e.j) →
      L e ≤ run e (past e P) z

def sameCell (P Q : Aln k α) := ∀ i, rowWord P i = rowWord Q i

def covered (allowed : Aln k α → Prop) (E : List (Edge k α)) (rep all : Set (Aln k α)) :=
  ∀ Q ∈ all, ∃ P ∈ rep, sameCell P Q ∧ ∀ R, allowed R → score E (P++R) ≤ score E (Q++R)

def fullDiffs (E : List (Edge k α)) (P Q : Aln k α) (allowed : Aln k α → Prop) : Set ℝ :=
  {z | ∃ R, allowed R ∧ z = score E (P++R) - score E (Q++R)}

def unite (x y : Col k α) : Col k α := fun i => (x i) <|> (y i)

inductive Merge {k : Nat} {α : Type} : Aln k α → Aln k α → Aln k α → Prop where
  | nil : Merge [] [] []
  | fromLeft : Merge a b r → Merge (x::a) b (x::r)
  | fromRight : Merge a b r → Merge a (y::b) (y::r)
  | together : Merge a b r → Merge (x::a) (y::b) (unite x y::r)

def supported (side : Finset (Row k)) (A : Aln k α) :=
  valid A ∧ ∀ c ∈ A, ∀ i, (c i).isSome = true → i ∈ side

def suffixWords (A B : Aln k α) (i : Row k) := rowWord A i ++ rowWord B i

def firstBlocks (seen : Finset (Row k)) : Aln k α → List (Finset (Row k))
  | [] => []
  | x::xs =>
    let g := (Finset.univ.filter (fun i => (x i).isSome)) \ seen
    let tail := firstBlocks (seen ∪ g) xs
    if g = ∅ then tail else g::tail

def unionGroups (g : List (Finset (Row k))) := g.foldr (· ∪ ·) ∅

def blockPay (E : List (Edge k α)) (P Q : Aln k α)
    (a b : Finset (Row k)) (d : Dir) : ℝ :=
  (E.map fun e => if e.i ∈ a ∧ e.j ∈ b then gain e P Q d else 0).sum

def grid (E : List (Edge k α)) (P Q : Aln k α) :
    List (Finset (Row k)) → List (Finset (Row k)) → ℝ
  | [], _ => 0
  | _ :: _, [] => 0
  | a::as, b::bs =>
    max (blockPay E P Q a (b ∪ unionGroups bs) left + grid E P Q as (b::bs))
      (max (blockPay E P Q (a ∪ unionGroups as) b right + grid E P Q (a::as) bs)
        (blockPay E P Q a (unionGroups bs) left + blockPay E P Q (unionGroups as) b right
          + grid E P Q as bs))
termination_by as bs => as.length + bs.length
decreasing_by all_goals simp_wf <;> omega

def profileGain (E : List (Edge k α)) (P Q A B : Aln k α) :=
  let w := suffixWords A B
  let forced := (E.map fun e => if bothLive e w then 0 else gain e P Q (forcedDir e w)).sum
  forced + grid E P Q (firstBlocks ∅ A) (firstBlocks ∅ B)

def typeCol (m : Nat) (g : List Nat) : Col (4*m) Unit :=
  fun i => if i.val % 4 ∈ g then some () else none

def copyRow (m : Nat) (i : Fin m) (t : Fin 4) : Row (4*m) :=
  ⟨4 * i.val + t.val, by omega⟩

theorem copyRow_type (m : Nat) (i : Fin m) (t : Fin 4) :
    (copyRow m i t).val % 4 = t.val := by
  change (4 * i.val + t.val) % 4 = t.val
  omega

def copyEdge (m : Nat) (i j : Fin m) (s t : Fin 4) (hst : s ≠ t) : Edge (4*m) Unit where
  i := copyRow m i s
  j := copyRow m j t
  i_ne_j := by
    intro hij
    apply hst
    apply Fin.ext
    simpa only [copyRow_type] using congrArg (fun q : Row (4*m) => q.val % 4) hij
  leftOpen := 1
  rightOpen := 1
  left_nonneg := by norm_num
  right_nonneg := by norm_num
  atom := fun _ => 0

def copies (m : Nat) : List (Edge (4*m) Unit) :=
  (List.finRange m).flatMap fun i => (List.finRange m).flatMap fun j =>
    [copyEdge m i j 0 2 (by decide), copyEdge m i j 0 3 (by decide),
     copyEdge m i j 1 2 (by decide), copyEdge m i j 1 3 (by decide)]

end SharpDominance
