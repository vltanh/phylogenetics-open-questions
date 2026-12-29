import Mathlib

open scoped BigOperators

namespace CircularReversalMean

/-- Fix one positive anchor gene and index all other genes by Fin m. -/
abbrev Word (m : ℕ) := Fin m → Fin m × Bool

abbrev Cut (m : ℕ) := {p : Fin (m + 1) × Fin (m + 1) // p.1 < p.2}

abbrev History (m k : ℕ) := Fin k → Cut m

def identity (m : ℕ) : Word m := fun i => (i, false)

def reverse {m : ℕ} (cut : Cut m) (w : Word m) : Word m := fun i =>
  let left := cut.val.1.val
  let right := cut.val.2.val
  if hcut : left ≤ i.val ∧ i.val < right then
    let j : Fin m := ⟨left + right - 1 - i.val, by
      have hleft : left ≤ i.val := hcut.1
      have hright : right < m + 1 := cut.val.2.isLt
      omega⟩
    ((w j).1, !(w j).2)
  else w i

def endpoint {m : ℕ} (cuts : List (Cut m)) : Word m :=
  cuts.foldl (fun w cut => reverse cut w) (identity m)

noncomputable def distance {m : ℕ} (w : Word m) : ℕ :=
  sInf {k : ℕ | ∃ cuts : List (Cut m), cuts.length = k ∧ endpoint cuts = w}

def initialGenomeGene {m : ℕ} (w : Word m) (pos : Fin (m + 1)) : Fin (m + 1) × Bool :=
  if h : pos.val = 0 then (0, false)
  else
    let i : Fin m := ⟨pos.val - 1, by have hb := pos.isLt; omega⟩
    ((w i).1.succ, (w i).2)

abbrev Extremity (m : ℕ) := Fin (m + 1) × Bool

abbrev Gap (m : ℕ) := Finset (Extremity m)

def gap {m : ℕ} (w : Word m) (pos : Fin (m + 1)) : Gap m :=
  let next : Fin (m + 1) := ⟨(pos.val + 1) % (m + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩
  let current := initialGenomeGene w pos
  let following := initialGenomeGene w next
  {(current.1, !current.2), (following.1, following.2)}

def prefixGenome {m k : ℕ} (hist : History m k) (t : Fin k) : Word m :=
  endpoint ((List.ofFn hist).take t.val)

noncomputable def hitSet {m k : ℕ} (hist : History m k) : Finset (Gap m) := by
  classical
  exact (Finset.univ.image (gap (identity m))) ∩
    (Finset.univ.biUnion fun t : Fin k =>
      {gap (prefixGenome hist t) (hist t).val.1, gap (prefixGenome hist t) (hist t).val.2})

noncomputable def deficit {m k : ℕ} (hist : History m k) : ℕ :=
  k - distance (endpoint (List.ofFn hist))

noncomputable def totalDeficit (n k : ℕ) : ℕ :=
  ∑ hist : History (n - 1) k, deficit hist

noncomputable def coefficient (s k : ℕ) : ℕ := by
  classical
  exact if s < 2 then 0 else
    ∑ hist : History (s - 1) k, if (hitSet hist).card = s then deficit hist else 0

noncomputable def lawCoefficient (s k j : ℕ) : ℕ := by
  classical
  exact if s < 2 then 0 else
    (Finset.univ.filter fun hist : History (s - 1) k =>
      (hitSet hist).card = s ∧ deficit hist = j).card

noncomputable def meanDeficit (n k : ℕ) : ℝ :=
  (totalDeficit n k : ℝ) / ((n.choose 2 : ℝ) ^ k)

noncomputable def deficitProbability (n k j : ℕ) : ℝ := by
  classical
  exact ((Finset.univ.filter fun hist : History (n - 1) k => deficit hist = j).card : ℝ) /
      ((n.choose 2 : ℝ) ^ k)

noncomputable def connectionSum (n k : ℕ) : ℝ :=
  ∑ t ∈ Finset.range k, (t : ℝ) / ((n.choose 2 : ℝ) * (1 - 2 * (t : ℝ) / ((n : ℝ) - 1)))

end CircularReversalMean
