import Mathlib

noncomputable section

/-! Exact finite canonical histories of the equal-edge four-leaf complete tree.
The vertex order is root 0, internal vertices 1,2, leaves 3,4,5,6.
No limiting stochastic model or assumed accuracy recurrence is used. -/
set_option autoImplicit false
set_option maxRecDepth 3200
set_option maxHeartbeats 1800000
set_option Elab.async false

namespace EqualEdgeFitch

abbrev Key := Fin 7 × Fin 7

def maxLabel (w : List ℕ) : ℕ := w.foldl max 0

def patterns : ℕ → List (List ℕ)
  | 0 => [[0]]
  | n + 1 => (patterns n).flatMap fun w =>
      (List.range (maxLabel w + 2)).map fun a => w ++ [a]

@[irreducible] def histories : Finset (List ℕ) := (patterns 6).toFinset

def edges : List (ℕ × ℕ) := [(0,1), (0,2), (1,3), (1,4), (2,5), (2,6)]

def changes (w : List ℕ) : ℕ :=
  (edges.filter fun e => decide (w.getD e.1 0 ≠ w.getD e.2 0)).length

def fitch (a b : Finset ℕ) : Finset ℕ :=
  if (a ∩ b).Nonempty then a ∩ b else a ∪ b

def rootSet (w : List ℕ) : Finset ℕ :=
  fitch (fitch {w.getD 3 0} {w.getD 4 0})
        (fitch {w.getD 5 0} {w.getD 6 0})

/-- Twelve times the success probability under uniform root tie breaking. -/
def score (w : List ℕ) : ℕ :=
  if 0 ∈ rootSet w then 12 / (rootSet w).card else 0

def key (w : List ℕ) : Key :=
  (⟨maxLabel w % 7, Nat.mod_lt _ (by decide)⟩,
   ⟨changes w % 7, Nat.mod_lt _ (by decide)⟩)

/-- Ordered choices of distinct nonroot colours. It vanishes if too many are used. -/
def multiplicity (r k : ℕ) : ℕ := ∏ j ∈ Finset.range k, (r - (j + 1))

def weight (r : ℕ) (q p : ℝ) (w : List ℕ) : ℝ :=
  (multiplicity r (maxLabel w) : ℝ) * q ^ (6 - changes w) * p ^ changes w

def mass (r : ℕ) (q p : ℝ) : ℝ := ∑ w ∈ histories, weight r q p w

def accuracyRaw (r : ℕ) (q p : ℝ) : ℝ :=
  ∑ w ∈ histories, (score w : ℝ) / 12 * weight r q p w

def conservation (r : ℝ) (x : ℝ) : ℝ := (1 + (r - 1) * x) / r

def substitution (r : ℝ) (x : ℝ) : ℝ := (1 - x) / r

def accuracy (r : ℕ) (x : ℝ) : ℝ :=
  accuracyRaw r (conservation r x) (substitution r x)

/-- Retain one of the four leaves, two equal edges from the root. -/
def singleLeaf (r : ℝ) (x : ℝ) : ℝ :=
  conservation r x ^ 2 + (r - 1) * substitution r x ^ 2

def histogram (a : Key) : ℕ :=
  ∑ w ∈ histories, if key w = a then score w else 0

def massHistogram (a : Key) : ℕ :=
  ∑ w ∈ histories, if key w = a then 1 else 0

def scoreRows : List (List ℕ) :=
  [[12,0,0,0,0,0,0],
   [0,60,84,72,84,60,12],
   [0,0,88,188,300,284,220],
   [0,0,0,44,176,236,324],
   [0,0,0,0,12,48,120],
   [0,0,0,0,0,0,12],
   [0,0,0,0,0,0,0]]

def massRows : List (List ℕ) :=
  [[1,0,0,0,0,0,0],
   [0,6,15,20,15,6,1],
   [0,0,15,60,105,90,31],
   [0,0,0,20,90,150,90],
   [0,0,0,0,15,60,65],
   [0,0,0,0,0,6,15],
   [0,0,0,0,0,0,1]]

def scoreTable (a : Key) : ℕ := (scoreRows.getD a.1.val []).getD a.2.val 0

def massTable (a : Key) : ℕ := (massRows.getD a.1.val []).getD a.2.val 0

def falling (r : ℝ) (k : Fin 7) : ℝ :=
  match k.val with
  | 0 => 1
  | 1 => r - 1
  | 2 => (r - 1) * (r - 2)
  | 3 => (r - 1) * (r - 2) * (r - 3)
  | 4 => (r - 1) * (r - 2) * (r - 3) * (r - 4)
  | 5 => (r - 1) * (r - 2) * (r - 3) * (r - 4) * (r - 5)
  | _ => (r - 1) * (r - 2) * (r - 3) * (r - 4) * (r - 5) * (r - 6)

def cubic (r x : ℝ) : ℝ :=
  -2 * (r - 2)^2 * x^3 + 6 * (r - 1) * (r - 2) * x^2
  - r * (r - 5) * x + 5 * r - 4

def deficit (r : ℝ) : ℝ :=
  11 * (r - 1) * (37*r^2 - 4576*r + 3388) / (4478976*r^3)

def alphabetLimit : ℝ := 407 / 4478976

end EqualEdgeFitch
