module
public import Mathlib
public noncomputable section
namespace RankedBalance
abbrev Parents := List ℕ
abbrev State := List ℕ × Parents
def states (d : ℕ) : List State :=
  Nat.rec [([1, 1], [])] (fun _ previous =>
    previous.flatMap fun st =>
      let a := st.1
      (List.range a.length).map fun i =>
        (a.eraseIdx i ++ [a.length, a.length], st.2 ++ [a[i]?.getD 0])) d
def paths (n : ℕ) := (states (n-2)).map Prod.snd
def valid (ps : Parents) := ps ∈ paths (ps.length + 2)
def pool (ps : Parents) := ps.foldl
  (fun (a : List ℕ) r => a.erase r ++ [a.length, a.length]) [1, 1]
def entry (ps : Parents) (i j : ℕ) :=
  if j ≤ i then ((pool (ps.take (i - 1))).filter (fun v => decide (v ≤ j))).length else 0
def rankAt (ps : Parents) (t : ℕ) := ps[t - 2]?.getD 0

def diff (ps qs : Parents) (i j : ℕ) : ℤ :=
  (entry ps i j : ℤ) - (entry qs i j : ℤ)

def increment (a b j : ℕ) : ℤ :=
  (if b ≤ j then 1 else 0) - (if a ≤ j then 1 else 0 : ℤ)

end RankedBalance
