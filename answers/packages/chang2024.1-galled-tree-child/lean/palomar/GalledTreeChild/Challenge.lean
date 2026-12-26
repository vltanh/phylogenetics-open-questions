module
public import Mathlib
public noncomputable section

namespace GalledTreeChild
open Filter

abbrev V (n k : ℕ) := Fin (n+1+(n+2*k-1))
abbrev Graph (n k : ℕ) := Finset (V n k × V n k)

def indeg {n k : ℕ} (G : Graph n k) (v : V n k) := (G.filter fun e => e.2 = v).card
def outdeg {n k : ℕ} (G : Graph n k) (v : V n k) := (G.filter fun e => e.1 = v).card

def binaryTC {n k : ℕ} (G : Graph n k) : Prop :=
  0 < n ∧ (∃ h : V n k → ℕ, ∀ e ∈ G, h e.1 < h e.2) ∧
  (∀ v : V n k, if v.val < n then indeg G v = 1 ∧ outdeg G v = 0
    else if v.val = n then indeg G v = 0 ∧ outdeg G v = 1
    else (indeg G v = 1 ∧ outdeg G v = 2) ∨ (indeg G v = 2 ∧ outdeg G v = 1)) ∧
  (∀ v : V n k, n ≤ v.val → ∃ w, (v,w) ∈ G ∧ indeg G w = 1) ∧
  (Finset.univ.filter (fun v : V n k => indeg G v = 2)).card = k

def treeReach {n k : ℕ} (G : Graph n k) (a b : V n k) : Prop :=
  indeg G a = 1 ∧
    Relation.ReflTransGen (fun x y => (x,y) ∈ G ∧ indeg G y = 1) a b

-- The tree-only paths from the last common ancestor of the two parents
-- diverge; one path may end at that ancestor.
def galled {n k : ℕ} (G : Graph n k) : Prop :=
  ∀ v : V n k, indeg G v = 2 → ∃ a b s : V n k,
    a ≠ b ∧ (a,v) ∈ G ∧ (b,v) ∈ G ∧ treeReach G s a ∧ treeReach G s b

def graphCode {n k : ℕ} (G : Graph n k) : ℕ :=
  ∑ e ∈ G, 2^(e.1.val*(n+1+(n+2*k-1))+e.2.val)

def canonical {n k : ℕ} (G : Graph n k) : Prop :=
  ∀ π : Equiv.Perm (V n k), (∀ v, v.val ≤ n → π v = v) →
    graphCode G ≤ graphCode (G.image fun e => (π e.1, π e.2))

def cell (n k : ℕ) : ℕ := by
  classical
  exact ((Finset.univ : Finset (Graph n k)).filter (fun G =>
    binaryTC G ∧ galled G ∧ canonical G)).card

def total (n : ℕ) : ℕ := ∑ k ∈ Finset.range n, cell n k

def localWeight (a b : ℕ) : ℚ :=
  if a = 0 then 0 else ((2*(a+b)-2).factorial : ℚ) /
    (2^(a+b-1) * ((a-1).factorial : ℚ) * (a.factorial : ℚ) * (b.factorial : ℚ))

def powerCoeff : ℕ → ℕ → ℕ → ℚ
  | 0, n, k => if n=0 ∧ k=0 then 1 else 0
  | h+1, n, k =>
    ∑ a ∈ Finset.Icc 1 n, ∑ b ∈ Finset.range (k+1),
      localWeight a b * powerCoeff h (n-a) (k-b)

def formula (n k : ℕ) : ℚ := (n.factorial : ℚ) / (k+1) * powerCoeff (k+1) n k

def fixedMain (n k : ℕ) : ℝ :=
  2^k / (Real.sqrt 2 * (k.factorial : ℝ)) *
    (2 / Real.exp 1)^n * (n : ℝ)^(n+2*k-1)

def allMain (n : ℕ) : ℝ :=
  Real.exp (2 * Real.sqrt n) / (2 * Real.exp (1/4) * (n : ℝ)^(5/4 : ℝ)) *
    (2 / Real.exp 2)^n * (n : ℝ)^(2*n)

end GalledTreeChild

namespace GalledTreeChildChallenge
open GalledTreeChild Filter

theorem coefficient_count (n k : ℕ) (hn : 0 < n) :
    (cell n k : ℚ) = formula n k := by
  sorry

theorem sharp_bound (n : ℕ) (hn : 0 < n) :
    0 < cell n (n-1) ∧ ∀ k, n ≤ k → cell n k = 0 := by
  sorry

theorem fixed_equivalent (k : ℕ) :
    Tendsto (fun n => (cell n k : ℝ) / fixedMain n k) atTop (nhds 1) := by
  sorry

theorem total_equivalent :
    Tendsto (fun n => (total n : ℝ) / allMain n) atTop (nhds 1) := by
  sorry

end GalledTreeChildChallenge
