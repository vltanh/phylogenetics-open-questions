module
public import Mathlib
@[expose] public section

-- BEGIN SHARED DEFINITIONS
namespace CladeTriplets
open Finset
open scoped Classical BigOperators
noncomputable section

abbrev Clade (n : ℕ) := Finset (Fin n)

/-- All descendant sets, including the root and the singleton taxa. -/
structure Tree (n : ℕ) where
  nodes : Finset (Clade n)
  root_mem : univ ∈ nodes
  leaf_mem : ∀ i : Fin n, {i} ∈ nodes
  inhabited_nodes : ∀ U ∈ nodes, U.Nonempty
  laminar : ∀ U ∈ nodes, ∀ V ∈ nodes, U ⊆ V ∨ V ⊆ U ∨ Disjoint U V

def edges {n : ℕ} (T : Tree n) := T.nodes.filter (fun U => U ≠ univ ∧ 2 ≤ U.card)

def leastCover {n : ℕ} (T : Tree n) (U : Clade n) (strict : Bool) : Clade n :=
  let eligible := fun V : Clade n => V ∈ T.nodes ∧ U ⊆ V ∧ (strict = true → U ≠ V)
  if h : ∃ V, eligible V ∧ ∀ W, eligible W → V ⊆ W then h.choose else univ

def cover {n : ℕ} (T : Tree n) (U : Clade n) := leastCover T U false
def parent {n : ℕ} (T : Tree n) (U : Clade n) := leastCover T U true
def children {n : ℕ} (T : Tree n) (U : Clade n) :=
  T.nodes.filter (fun H => H ≠ univ ∧ parent T H = U)

def crosses {n : ℕ} (U V : Clade n) : Prop :=
  (U ∩ V).Nonempty ∧ ¬ U ⊆ V ∧ ¬ V ⊆ U

def neighbors {n : ℕ} (T : Tree n) (U : Clade n) :=
  T.nodes.filter (crosses U)

def quantity {n : ℕ} (w : Fin n → ℚ) (U : Clade n) := ∑ i ∈ U, w i
def pairWeight {n : ℕ} (w : Fin n → ℚ) (U : Clade n) :=
  ((quantity w U)^2 - quantity (fun i => w i ^ 2) U) / 2

def strips {n : ℕ} (T S : Tree n) (w : Fin n → ℚ) (U V : Clade n) : ℚ :=
  pairWeight w (U ∩ V) * quantity w ((parent T U \ U) ∩ (parent S V \ V))

def opposite {n : ℕ} (T S : Tree n) (w : Fin n → ℚ) (U V : Clade n) : ℚ :=
  quantity w (U ∩ V) * quantity w (U ∩ (parent S V \ V)) *
    quantity w (V ∩ (parent T U \ U))

def nested {n : ℕ} (T S : Tree n) (w : Fin n → ℚ) : ℚ :=
  ∑ U ∈ edges T, pairWeight w U * quantity w (parent T U \ cover S U)

def equalCorrection {n : ℕ} (T S : Tree n) (w : Fin n → ℚ) : ℚ :=
  ∑ U ∈ edges T ∩ edges S, pairWeight w U * quantity w ((parent T U ∩ parent S U) \ U)

def sparseSame {n : ℕ} (T S : Tree n) (w : Fin n → ℚ) : ℚ :=
  nested T S w + nested S T w - equalCorrection T S w +
    ∑ U ∈ edges T, ∑ V ∈ neighbors S U, strips T S w U V

def sparseOpp {n : ℕ} (T S : Tree n) (w : Fin n → ℚ) : ℚ :=
  ∑ U ∈ edges T, ∑ V ∈ neighbors S U, opposite T S w U V

def resolved {n : ℕ} (T : Tree n) (w : Fin n → ℚ) : ℚ :=
  ∑ U ∈ edges T, pairWeight w U * quantity w (parent T U \ U)

def shows {n : ℕ} (T : Tree n) (a b c : Fin n) : Prop :=
  ∃ U ∈ T.nodes, a ∈ U ∧ b ∈ U ∧ c ∉ U

def shape {n : ℕ} (T : Tree n) (a b c : Fin n) : ℕ :=
  if shows T a b c then 1 else if shows T a c b then 2 else if shows T b c a then 3 else 0

def tripleWeight {n : ℕ} (T S : Tree n) (w : Fin n → ℚ) (test : ℕ → ℕ → Prop) : ℚ :=
  ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n,
    if a < b ∧ b < c ∧ test (shape T a b c) (shape S a b c) then w a*w b*w c else 0

def paths {n : ℕ} (T S : Tree n) (U : Clade n) :=
  S.nodes.filter (fun V => V ⊂ cover S U ∧ ∃ H ∈ children T U, cover S H ⊆ V)

def edgeCount {n : ℕ} (T S : Tree n) := ∑ U ∈ T.nodes, (neighbors S U).card

def catDist (n : ℕ) (rank : ℕ → ℕ) : ℕ :=
  ∑ a ∈ range n, ∑ b ∈ range n, ∑ c ∈ range n,
    if a < b ∧ b < c ∧ (rank b < rank a ∨ rank c < rank a) then 1 else 0

def inversions (n : ℕ) (rank : ℕ → ℕ) : ℕ :=
  ∑ a ∈ range n, ∑ b ∈ range n, if a < b ∧ rank b < rank a then 1 else 0

variable {n : ℕ} {U : Clade n} {a : Fin n}

def key (r : ℕ → ℕ) (i : Fin n) : ℕ := r i * n + i

def tailClade (r : ℕ → ℕ) (i : Fin n) : Clade n := univ.filter fun j => key r i ≤ key r j

def combNodes (n : ℕ) (r : ℕ → ℕ) : Finset (Clade n) :=
  insert univ ((univ.image fun i : Fin n => ({i} : Clade n)) ∪ univ.image (tailClade r))

def intervals (T : Tree n) : Prop :=
  ∀ U ∈ T.nodes, ∀ x y z, x ∈ U → z ∈ U → x ≤ y → y ≤ z → y ∈ U

def linked (T : Tree n) (fine : Bool) (x y z : Fin n) : Prop :=
  if fine then shows T x y z else ¬shows T y z x

def spanFree (cuts : Clade n) (x y : Fin n) : Prop :=
  ∀ j ∈ cuts, x < j → j ≤ y → False

def represents (T : Tree n) (fine : Bool) (z : Fin n) (cuts : Clade n) :=
  ∀ x y, x < y → y < z → (spanFree cuts x y ↔ linked T fine x y z)

def advance (cuts : Clade n) (z l : Fin n) := (insert z cuts).filter fun j => j ≤ l

def leftEnd (T : Tree n) (fine : Bool) (c d : Fin n) : Clade n :=
  let P := cover T {c,d}
  if fine then (children T P).filter (fun H => c ∈ H) |>.biUnion id else P

def pairSum (w : Fin n → ℚ) (C : Clade n) (z : Fin n) : ℚ :=
  ∑ x, ∑ y, if x < y ∧ y < z ∧ spanFree C x y then w x * w y else 0

def blockL (C : Clade n) (j : Fin n) := univ.filter fun x => x < j ∧ spanFree (C.erase j) x j

def blockR (C : Clade n) (j z : Fin n) :=
  univ.filter fun y => j ≤ y ∧ y < z ∧ spanFree (C.erase j) j y

def scan (T : Tree n) (f : Bool) (C : Fin n → Clade n) : Prop :=
  (∀ z, z.val = 0 → C z = ∅) ∧
  ∀ c d : Fin n, d.val = c.val + 1 → ∃ l : Fin n,
    IsLeast (↑(leftEnd T f c d) : Set (Fin n)) l ∧ C d = advance (C c) c l

def readout (w : Fin n → ℚ) (C D : Fin n → Clade n) : ℚ :=
  ∑ z, pairSum w (C z ∪ D z) z * w z

def accepts (f : Bool) (i : ℕ) : Prop := if f then i = 1 else i ≠ 3

def mirror (U : Clade n) := U.image Fin.rev

def removals (C : Fin n → Clade n) (j : ℕ) : ℕ :=
  if h : j + 1 < n then
    ((insert (⟨j,Nat.lt_of_succ_lt h⟩ : Fin n) (C ⟨j,Nat.lt_of_succ_lt h⟩)) \ C ⟨j+1,h⟩).card
  else 0

def reverseScan (T : Tree n) (C : Fin n → Clade n) : Prop :=
  ∃ S : Tree n, S.nodes = T.nodes.image mirror ∧ scan S true C

end
end CladeTriplets
-- END SHARED DEFINITIONS
