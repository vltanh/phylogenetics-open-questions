module

public import AllLevelsAPX.PathDefs

@[expose] public section

noncomputable section
namespace AllLevelsAPX
open Finset
open scoped Classical BigOperators

def touches (t : Triple) (a : ℕ) := a = t.1 ∨ a = t.2.1 ∨ a = t.2.2

def stamp (k g x z : ℕ) : ℕ → ℕ :=
  fun i => if i = slotX k then x else if i = slotZ k then z else privateTaxon g i

inductive Packet
  | direct
  | anchored
  | link

def packet (k g a b c d : ℕ) : Packet → Finset Triple
  | .direct => guards k g a c ∪ guards k g a d
  | .anchored => guards k g a b ∪ guards k g a c ∪ guards k g a d
  | .link => guards k g a b ∪ guards k g a c ∪ guards k g d c

def regular (g a b c d : ℕ) : Prop :=
  a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
    ∀ s, a ≠ privateTaxon g s ∧ b ≠ privateTaxon g s ∧
      c ≠ privateTaxon g s ∧ d ≠ privateTaxon g s

def comparison (j u v : ℕ) : Triple := query (masterX j) (vertex v) (vertex u)

def packetSize (k : ℕ) (extra : Bool) :=
  (packet k 0 (masterX 0) (masterZ 0) (vertex 0) (vertex 1)
      (if extra then .anchored else .direct)).card

def quad (extra : Bool) (k g x y u v : ℕ) :=
  packet k g x y u v (if extra then .anchored else .direct)

def arcAt (A : List (ℕ × ℕ)) (i : ℕ) := A[i]?.getD (0, 0)

def anchor (separate : Bool) (i : ℕ) := if separate then i else 0

def data (D : Digraph) (separate : Bool) (i : ℕ) :=
  comparison (anchor separate i) (arcAt D.A i).1 (arcAt D.A i).2

def localGuards (k : ℕ) (D : Digraph) (extra separate : Bool) (i : ℕ) :=
  quad extra k i (masterX (anchor separate i)) (masterZ (anchor separate i))
    (vertex (arcAt D.A i).1) (vertex (arcAt D.A i).2)

def cell (k : ℕ) (D : Digraph) (extra separate : Bool) (i : ℕ) :=
  insert (data D separate i) (localGuards k D extra separate i)

def cells (k : ℕ) (D : Digraph) (extra separate : Bool) :=
  (range D.A.length).biUnion (cell k D extra separate)

def plug (k m j h : ℕ) :=
  let e := arcAt (links m) j
  linkGroup k (m+5*j+h) e.1 e.2

def junction (k m j : ℕ) := (range 5).biUnion (plug k m j)

def junctions (k m : ℕ) := (range (links m).length).biUnion (junction k m)

def direct (k : ℕ) (D : Digraph) := cells k D false true

def baseDirect (k : ℕ) (D : Digraph) := packetSize k false * D.A.length

def incident (L : List (ℕ × ℕ)) (t : ℕ) :=
  (L.filter (fun e => decide (e.1 = t ∨ e.2 = t))).length

def slotH (k : ℕ) := if k = 1 then 0 else 4*k-3

def Active (k : ℕ) : Prop :=
  ∀ i < (markerSides k).length, ∃ a ∈ pattern k, touches a i

def slot (k t : ℕ) :=
  if t%3 = 2 then (Nat.unpair (t/3)).2 else if t%6 = 1 then slotX k else slotZ k

def Proper (a : Triple) : Prop :=
  a.1 < a.2.1 ∧ a.1 ≠ a.2.2 ∧ a.2.1 ≠ a.2.2

def WellFormed (T : Finset Triple) := ∀ a ∈ T, Proper a

def dense (T : Finset Triple) (i : ℕ) := ((support T).filter (· < i)).card

def accepts (N : Network) (T : Finset Triple) (a : Triple) :=
  displayed N (rename a (dense T))

def atSlot (k s : ℕ) := (pattern k).filter (fun t => touches t s)
def busiest (k : ℕ) :=
  (range (markerSides k).length).sup fun i => (atSlot k i).card
def frequency (k Δ : ℕ) :=
  max (Δ*((atSlot k (slotZ k)).card+1)) (min (packetSize k false+1) (2*busiest k+1))

def recovered (N : Network) (T : Finset Triple) (D : Digraph) :=
  orderOf N D.n (fun v => dense T (vertex v))

def earns (D : Digraph) (r : ℕ → ℕ) (i : ℕ) :=
  r (arcAt D.A i).1 < r (arcAt D.A i).2

def localValue (N : Network) (T : Finset Triple) (k : ℕ) (D : Digraph)
    (e b : Bool) (i : ℕ) := ((cell k D e b i).filter (accepts N T)).card

def guarded (N : Network) (T : Finset Triple) (k : ℕ) (D : Digraph)
    (e b : Bool) (i : ℕ) := ∀ a ∈ localGuards k D e b i, accepts N T a

def crossing (m : ℕ) (U : Finset ℕ) :=
  (range (links m).length).filter fun i =>
    let e := arcAt (links m) i
    (e.1 ∈ U ∧ e.2 ∉ U) ∨ (e.2 ∈ U ∧ e.1 ∉ U)

def CutEstimate (m : ℕ) :=
  ∀ U ⊆ range (sideLength m ^ 2), 2*U.card ≤ sideLength m ^ 2 →
    (U.card : ℝ)*((8 - 5 * Real.sqrt 2)/2) ≤ (crossing m U).card

end AllLevelsAPX
