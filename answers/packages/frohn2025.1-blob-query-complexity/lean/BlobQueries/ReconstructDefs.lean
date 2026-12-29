module

public import BlobQueries.HierarchyDefs
public import BlobQueries.ProbeDefs

@[expose] public section

noncomputable section

namespace BlobQueries.Consensus

open Finset

variable {α H : Type} [DecidableEq α]

variable [Policy α]

/-- Report a directed branch exactly when adding x to that branch preserves the split. -/
def scan (x r : α) (Y : Finset α) (D : Finset (Finset α)) :
    List (Finset α) → OracleProgram (QuartetRequest α) (Finset (Finset α))
  | [] => .done ∅
  | A :: rest =>
    (winner x r (branches Y D A)).bind fun here =>
      (scan x r Y D rest).bind fun there => .done (here ∪ there)

def symmetrize (X : Finset α) (D : Finset (Finset α)) :=
  D ∪ D.image (fun i => X \ i)

def leaves (X : Finset α) := X.image (fun z => ({z} : Finset α))

def assemble (x : α) (Y : Finset α) (G : Finset (Finset α)) :=
  symmetrize (insert x Y) (leaves (insert x Y) ∪ G.image (insert x))

def addLeaf (x r : α) (Y : Finset α) (D : Finset (Finset α)) :=
  (scan x r Y D (Policy.order (pivots r D))).bind (fun G => .done (assemble x Y G))

def grow (r : α) : List α → Finset α → Finset (Finset α) →
    OracleProgram (QuartetRequest α) (Finset (Finset α))
  | [], _, D => .done D
  | x :: xs, Y, D =>
    (addLeaf x r Y D).bind (fun G => grow r xs (insert x Y) G)

/-- Start at the edge between r and s. The program receives only taxon labels. -/
def reconstruct (r s : α) (xs : List α) :=
  grow r xs {r,s} (leaves {r,s})

def budget (n : ℕ) := (n - 3) * (3 * n - 7) / 4

end BlobQueries.Consensus
