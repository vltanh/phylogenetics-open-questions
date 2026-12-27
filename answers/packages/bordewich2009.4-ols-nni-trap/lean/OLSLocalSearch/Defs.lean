import Mathlib

-- BEGIN SHARED DEFINITIONS
namespace OLSLocalSearch

open scoped BigOperators

abbrev Leaf (n : ℕ) := Fin n
abbrev Vertex (n : ℕ) := Leaf n ⊕ Fin (n - 2)
abbrev Edge (n : ℕ) := Vertex n × Vertex n
abbrev Distance (n : ℕ) := Leaf n → Leaf n → ℝ

variable {n : ℕ}

def Adjacent (E : Finset (Edge n)) (u v : Vertex n) : Prop :=
  (u, v) ∈ E ∨ (v, u) ∈ E

def Walk (E : Finset (Edge n)) : List (Vertex n) → Prop
  | [] => True
  | [_] => True
  | u :: v :: rest => Adjacent E u v ∧ Walk E (v :: rest)

def Path (E : Finset (Edge n)) (u v : Vertex n) (p : List (Vertex n)) : Prop :=
  p.head? = some u ∧ p.getLast? = some v ∧ p.Nodup ∧ Walk E p

noncomputable def degree (E : Finset (Edge n)) (u : Vertex n) : ℕ := by
  classical
  exact (Finset.univ.filter fun v => Adjacent E u v).card

structure TopologyTree (n : ℕ) where
  edges : Finset (Edge n)
  oriented : ∀ e ∈ edges, e.1 ≠ e.2 ∧ (e.2, e.1) ∉ edges
  uniquePath : ∀ u v, ∃! p, Path edges u v p
  leafDegree : ∀ i : Leaf n, degree edges (.inl i) = 1
  internalDegree : ∀ i : Fin (n - 2), degree edges (.inr i) = 3

def eraseEdge (E : Finset (Edge n)) (x y : Vertex n) : Finset (Edge n) :=
  (E.erase (x, y)).erase (y, x)

noncomputable def side (T : TopologyTree n) (x y : Vertex n) : Finset (Leaf n) := by
  classical
  exact Finset.univ.filter fun i => ∃ p, Path (eraseEdge T.edges x y) x (.inl i) p

def displays (T : TopologyTree n) (A : Finset (Leaf n)) : Prop :=
  ∃ e ∈ T.edges, A = side T e.1 e.2 ∨ A = side T e.2 e.1

def sameTopology (T W : TopologyTree n) : Prop :=
  ∀ A, displays T A ↔ displays W A

noncomputable def splitMetric (A : Finset (Leaf n)) : Distance n :=
  fun i j => if (i ∈ A ↔ j ∈ A) then 0 else 1

abbrev Lengths (T : TopologyTree n) := ↥T.edges → ℝ

noncomputable def induce (T : TopologyTree n) (l : Lengths T) : Distance n :=
  fun i j => ∑ e : ↥T.edges, l e * splitMetric (side T e.val.1 e.val.2) i j

noncomputable def residual (T : TopologyTree n) (d : Distance n) (l : Lengths T) : ℝ :=
  ∑ i : Leaf n, ∑ j : Leaf n, if i < j then (induce T l i j - d i j)^2 else 0

def OLSFit (T : TopologyTree n) (d : Distance n) (l : Lengths T) : Prop :=
  ∀ q : Lengths T, residual T d l ≤ residual T d q

noncomputable def score (T : TopologyTree n) (d : Distance n) : ℝ := by
  classical
  exact if h : ∃ l : Lengths T, OLSFit T d l then
    ∑ e : ↥T.edges, (Classical.choose h) e else 0

def sameEdges (E F : Finset (Edge n)) : Prop :=
  ∀ u v, Adjacent E u v ↔ Adjacent F u v

def NNIAt (W U : TopologyTree n) (x y a b : Vertex n) : Prop :=
  Adjacent W.edges x y ∧ Adjacent W.edges x a ∧ Adjacent W.edges y b ∧
  x ≠ b ∧ y ≠ a ∧
  sameEdges U.edges (insert (y, a) (insert (x, b) (eraseEdge (eraseEdge W.edges x a) y b)))

def NNI (W U : TopologyTree n) : Prop :=
  ∃ x y a b, NNIAt W U x y a b

def SPR (W U : TopologyTree n) : Prop :=
  ∃ x y a b c d : Vertex n,
    Adjacent W.edges x y ∧ Adjacent W.edges y a ∧ Adjacent W.edges y b ∧
      a ≠ b ∧ a ≠ x ∧ b ≠ x ∧
      (let F := insert (a, b) (eraseEdge (eraseEdge (eraseEdge W.edges x y) y a) y b)
       Adjacent F c d ∧
       (∃ p, Path F a c p) ∧
       sameEdges U.edges (insert (x, y) (insert (d, y) (insert (c, y) (eraseEdge F c d)))))

noncomputable def mean (d : Distance n) (A B : Finset (Leaf n)) : ℝ :=
  (∑ i ∈ A, ∑ j ∈ B, d i j) / ((A.card : ℝ) * B.card)

noncomputable def center (d : Distance n) (A B C D : Finset (Leaf n)) : ℝ :=
  let a : ℝ := A.card
  let b : ℝ := B.card
  let c : ℝ := C.card
  let t : ℝ := D.card
  let w := (a * t + b * c) / ((a + b) * (c + t))
  (mean d A B + mean d C D +
    w * (mean d A C + mean d B D) + (1 - w) * (mean d A D + mean d B C)) / 2

def internalEdge (e : Edge n) : Prop :=
  match e.1, e.2 with
  | .inr _, .inr _ => True
  | _, _ => False

def unshared (T W : TopologyTree n) (e : Edge n) : Prop :=
  e ∈ W.edges ∧ ¬ displays T (side W e.1 e.2)

def separateDisagreements (T W : TopologyTree n) : Prop :=
  ∀ e f : Edge n, unshared T W e → unshared T W f → e ≠ f →
    e.1 ≠ f.1 ∧ e.1 ≠ f.2 ∧ e.2 ≠ f.1 ∧ e.2 ≠ f.2

def quartet (T : TopologyTree n) (a b c d : Leaf n) : Prop :=
  ∃ A, displays T A ∧ a ∈ A ∧ b ∈ A ∧ c ∉ A ∧ d ∉ A

def fixesOutside (T W : TopologyTree n) (R : Finset (Leaf n)) : Prop :=
  ∀ a b c d : Leaf n, [a, b, c, d].Nodup →
    a ∉ R → b ∉ R → c ∉ R → d ∉ R → (quartet T a b c d ↔ quartet W a b c d)

def portIndex (i : Leaf 454) : Fin 6 :=
  if i.val < 400 then 0 else if i.val < 430 then 1 else if i.val < 432 then 2
  else if i.val < 433 then 3 else if i.val < 434 then 4 else 5

def portUnion (J : Finset (Fin 6)) : Finset (Leaf 454) :=
  Finset.univ.filter fun i => portIndex i ∈ J

def fixturePartitions (T W : TopologyTree 454) : Prop :=
  (∀ i : Fin 6, displays T (portUnion {i}) ∧ displays W (portUnion {i})) ∧
  displays W (portUnion {0, 1}) ∧ displays W (portUnion {0, 1, 2}) ∧
  displays W (portUnion {4, 5}) ∧
  displays T (portUnion {1, 3}) ∧ displays T (portUnion {2, 4}) ∧
  displays T (portUnion {1, 3, 5}) ∧
  (∀ A, displays T A → ¬ displays W A →
    ∃ J ∈ ({{1, 3}, {2, 4}, {1, 3, 5}} : Finset (Finset (Fin 6))),
      A = portUnion J ∨ A = (portUnion J)ᶜ)

noncomputable def fixtureLengths (T : TopologyTree 454) : Lengths T := by
  classical
  exact fun e =>
    let A := side T e.val.1 e.val.2
    if A = portUnion {1, 3} ∨ A = (portUnion {1, 3})ᶜ then 15
    else if A = portUnion {2, 4} ∨ A = (portUnion {2, 4})ᶜ then 9 else 1

end OLSLocalSearch
-- END SHARED DEFINITIONS
