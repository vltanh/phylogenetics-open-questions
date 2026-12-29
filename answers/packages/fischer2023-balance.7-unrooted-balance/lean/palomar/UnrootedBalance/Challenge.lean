module
public import Mathlib
public noncomputable section

namespace UnrootedBalance

structure Tree (N n : ℕ) where
  G : SimpleGraph (Fin N)
  leaf : Fin n → Fin N

variable {n N : ℕ}

def degree (t : Tree N n) (v : Fin N) : ℕ := by
  classical
  exact (Finset.univ.filter (t.G.Adj v)).card

def Valid (t : Tree N n) : Prop :=
  t.G.IsTree ∧ Function.Injective t.leaf ∧
  (∀ v, degree t v = 1 ↔ v ∈ Set.range t.leaf) ∧
  ∀ v, degree t v = 1 ∨ 3 ≤ degree t v

def Binary (t : Tree N n) : Prop := ∀ v, degree t v = 1 ∨ degree t v = 3

def edges (t : Tree N n) : Finset (Fin N × Fin N) := by
  classical
  exact Finset.univ.filter fun e => e.1 < e.2 ∧ t.G.Adj e.1 e.2 ∧ 3 ≤ degree t e.1 ∧ 3 ≤ degree t e.2

def side (t : Tree N n) (e : Fin N × Fin N) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun i => t.G.dist (t.leaf i) e.1 < t.G.dist (t.leaf i) e.2

abbrev Split (n : ℕ) := Finset (Finset (Fin n))
def splitOf (s : Finset (Fin n)) : Split n := {s, Finset.univ \ s}
def splits (t : Tree N n) : Finset (Split n) := (edges t).image fun e => splitOf (side t e)
def splitSize (s : Split n) : ℕ := ((s.toList.map Finset.card).min?).getD 0

def cat (p : Equiv.Perm (Fin n)) : Finset (Split n) :=
  (Finset.Icc 2 (n-2)).image fun j => splitOf (Finset.univ.filter fun i => (p i).val < j)

def total (w : ℕ → ℝ) (s : Finset (Split n)) : ℝ := ∑ e ∈ s, w (splitSize e)
def distCost (w : ℕ → ℝ) (s r : Finset (Split n)) : ℝ := total w ((s \ r) ∪ (r \ s))
def B (t : Tree N n) (w : ℕ → ℝ) : ℝ := sInf (Set.range fun p => distCost w (splits t) (cat p))

def pathWeight (t : Tree N n) (w : ℕ → ℝ) (a b : Fin n) : ℝ := by
  classical
  exact ∑ e ∈ edges t, if (a ∈ side t e) ↔ (b ∈ side t e) then 0 else w (splitSize (splitOf (side t e)))

def longest (t : Tree N n) (w : ℕ → ℝ) : ℝ :=
  sSup (Set.range fun ab : Fin n × Fin n => pathWeight t w ab.1 ab.2)

def diameter (t : Tree N n) : ℕ :=
  Finset.univ.sup fun ab : Fin n × Fin n => t.G.dist (t.leaf ab.1) (t.leaf ab.2)

def internal (t : Tree N n) : ℕ := (Finset.univ.filter fun v => 3 ≤ degree t v).card
def excess (t : Tree N n) : ℕ := ∑ v : Fin N, degree t v - 3
def c (d : ℕ) : ℕ := 2^(d/2-1)
def q (d : ℕ) : ℕ := 3 + d%2
def dZero (n : ℕ) : ℕ := ((((Finset.Icc 2 n).filter fun d => n ≤ q d * c d).toList).min?).getD 0
-- min? on the finite list gives a total value also for n < 3.
def pMin (n d : ℕ) : ℕ := (n+c d-1)/c d-q d
def cost (n d : ℕ) : ℕ := 2*d+pMin n d
def minCost (n : ℕ) : ℕ :=
  (((Finset.Icc 2 (dZero n)).toList.map (cost n)).min?).getD 0
def spectrum (t : Tree N n) (j : ℕ) : ℕ := ((splits t).filter fun e => splitSize e = j).card

def raw (t : Tree N n) (labeled : Bool) (p : Equiv.Perm (Fin N)) : List ℕ := by
  classical
  exact (List.ofFn fun a : Fin N => List.ofFn fun b : Fin N =>
    if t.G.Adj (p.symm a) (p.symm b) then 1 else 0).flatten ++
    if labeled then List.ofFn fun a => (p (t.leaf a)).val else []

def code (t : Tree N n) (labeled : Bool) : List ℕ :=
  ((Finset.univ.toList.map (raw t labeled)).min?).getD []
def count (n d : ℕ) (labeled : Bool) : ℕ :=
  Set.ncard {s : List ℕ | ∃ t : Tree (2*n-2) n, Valid t ∧ Binary t ∧ diameter t = d ∧ code t labeled = s}

abbrev Poly := Polynomial ℚ
def pair (l : Bool) (f : Poly) : Poly :=
  Polynomial.C (1/2 : ℚ) * (f^2 + if l then 0 else f.comp (Polynomial.X^2))
def triple (l : Bool) (f : Poly) : Poly :=
  Polynomial.C (1/6 : ℚ) * (f^3 + if l then 0 else 3*f*f.comp (Polynomial.X^2)+2*f.comp (Polynomial.X^3))
-- Aplus (h+1) represents height at most h, and Aplus 0 represents the empty class.
def Aplus (l : Bool) : ℕ → Poly
  | 0 => 0
  | k+1 => Polynomial.X + pair l (Aplus l k)
def U (l : Bool) (d : ℕ) : Poly :=
  let h := d/2
  let e := Aplus l h - Aplus l (h-1)
  if d%2=0 then triple l e + pair l e * Aplus l (h-1)
  else pair l (Aplus l (h+1)-Aplus l h)

end UnrootedBalance

namespace UnrootedBalanceChallenge
open UnrootedBalance Filter Topology
open scoped BigOperators

theorem weightedPath {N n : ℕ} (t : Tree N n) (hn : 3 ≤ n) (ht : Valid t)
    (w : ℕ → ℝ) (hw : ∀ j, 2 ≤ j → j ≤ n/2 → 0 ≤ w j) :
    B t w = total w (splits t) + total w (cat (Equiv.refl (Fin n))) - 2*longest t w := by
  sorry

theorem unitScore {N n : ℕ} (t : Tree N n) (hn : 3 ≤ n) (ht : Valid t) :
    B t (fun _ => 1) = (n : ℝ) + internal t - 2*diameter t := by
  sorry

theorem binaryScore {N n : ℕ} (t : Tree N n) (hn : 3 ≤ n) (ht : Valid t) (hb : Binary t) :
    B t (fun _ => 1) = 2*((n : ℝ)-1-diameter t) := by
  sorry

theorem zeroCaterpillar {N n : ℕ} (t : Tree N n) (hn : 3 ≤ n) (ht : Valid t)
    (w : ℕ → ℝ) (hw : ∀ j, 2 ≤ j → j ≤ n/2 → 0 < w j) :
    B t w = 0 ↔ ∃ p, splits t = cat p := by
  sorry

theorem separatesEleven :
    ∃ t u : Tree 20 11, Valid t ∧ Valid u ∧ Binary t ∧ Binary u ∧
    spectrum t = spectrum u ∧ diameter t = 8 ∧ diameter u = 7 ∧
    B t (fun _ => 1) = 4 ∧ B u (fun _ => 1) = 6 := by
  sorry

theorem capacity {N n : ℕ} (t : Tree N n) (hn : 3 ≤ n) (ht : Valid t) :
    n ≤ (q (diameter t) + excess t)*c (diameter t) := by
  sorry

theorem sharpBinary {n : ℕ} (hn : 3 ≤ n) :
    (∀ N (t : Tree N n), Valid t → Binary t → dZero n ≤ diameter t) ∧
    ∃ N (t : Tree N n), Valid t ∧ Binary t ∧ diameter t = dZero n := by
  sorry

theorem sharpArbitrary {n : ℕ} (hn : 3 ≤ n) :
    (∀ N (t : Tree N n), Valid t → B t (fun _ => 1) ≤ 2*(n : ℝ)-2-minCost n) ∧
    ∃ N (t : Tree N n), Valid t ∧ B t (fun _ => 1) = 2*(n : ℝ)-2-minCost n := by
  sorry

theorem equalityArbitrary {N n : ℕ} (t : Tree N n) (hn : 3 ≤ n) (ht : Valid t) :
    B t (fun _ => 1) = 2*(n : ℝ)-2-minCost n ↔
    diameter t ≤ dZero n ∧ cost n (diameter t) = minCost n ∧ excess t = pMin n (diameter t) := by
  sorry

theorem countDiameter (n d : ℕ) (hn : 3 ≤ n) (hd : 2 ≤ d) (labeled : Bool) :
    (count n d labeled : ℚ) = (if labeled then (n.factorial : ℚ) else 1) * (U labeled d).coeff n := by
  sorry
end UnrootedBalanceChallenge
