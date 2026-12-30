module

public import PairedMarkers.TreeDefs

@[expose] public section
noncomputable section
namespace PairedMarkers
open Finset

variable {m n d : ℕ}

/-- Rates for a red to green change u and a green to red change v.
The indicators false and true denote red and green. -/
def snappRates (c : ℝ) (r u v : Fin d → ℝ) : BlockRates d where
  c := c
  cut := r
  speed i := u i + v i
  weight i x := (if x then u i else v i) / min (u i) (v i)

def greenCounts (x : Fin m → Fin d → Bool) (i : Fin d) : ℕ :=
  (univ.filter (fun j => x j i)).card

abbrev Fibre (m : ℕ) (r : Fin d → ℕ) :=
  {x : Fin m → Fin d → Bool // greenCounts x = r}

def full (hd : 0 < d) (f : Fin d → Bool) : Segment d :=
  ⟨fun i => some (f i),fun h => by simpa using congrFun h ⟨0,hd⟩⟩

def rowsOf (hd : 0 < d) (x : Fin m → Fin d → Bool) : List (Segment d) :=
  List.ofFn fun j => full hd (x j)

def rowsState (hd : 0 < d) (hm : m ≤ n) (x : Fin m → Fin d → Bool) : State n d :=
  fun a => ⟨hist (rowsOf hd x) a, Nat.lt_succ_of_le (le_trans
    (List.length_filter_le _ _) (by simpa [rowsOf] using hm))⟩

def countTip (hd : 0 < d) (hm : m ≤ n) (r : Fin d → ℕ) : Tip n d where
  size := Fintype.card (Fibre m r)
  assignment i := rowsOf hd ((Fintype.equivFin (Fibre m r)).symm i).val
  state i := rowsState hd hm ((Fintype.equivFin (Fibre m r)).symm i).val
  represents _ := rfl

def Admissible (B : BlockRates d) : Population n d → Prop
  | .sample _ => True
  | .join L l R r => Admissible B L ∧ l.Valid B ∧ Admissible B R ∧ r.Valid B

end PairedMarkers
