import Mathlib

/-! Independent Palomar challenge: only Mathlib is imported.
Each `sorry` below is a deliberate challenge placeholder. -/

-- BEGIN SHARED DEFINITIONS

/-!
A finite probability law built from deterministic values and uniform finite choices.
No measure-theoretic, independence, or averaging assumption is supplied by callers:
`bind` and `pi` construct the complete finite experiment.
-/

namespace SteinerTopology

universe u v

inductive Law (α : Type u) where
  | pure (value : α)
  | split (n : ℕ) (branches : Fin (n + 1) → Law α)

namespace Law

variable {α : Type u} {β : Type v}

noncomputable def expect : Law α → (α → ℝ) → ℝ
  | .pure x, f => f x
  | .split n P, f => (∑ i, expect (P i) f) / (n + 1)

def Mem (x : α) : Law α → Prop
  | .pure y => x = y
  | .split _ P => ∃ i, Mem x (P i)

def bind : Law α → (α → Law β) → Law β
  | .pure x, f => f x
  | .split n P, f => .split n (fun i => bind (P i) f)

def map (P : Law α) (f : α → β) : Law β := P.bind (fun x => .pure (f x))

def uniform {n : ℕ} (f : Fin (n + 1) → α) : Law α :=
  .split n (fun i => .pure (f i))

/-- Independent product, constructed through repeated binding. -/
def pi : {n : ℕ} → {A : Fin n → Type u} → ((i : Fin n) → Law (A i)) →
    Law ((i : Fin n) → A i)
  | 0, _, _ => .pure (fun i => Fin.elim0 i)
  | n + 1, A, P => (P 0).bind (fun x =>
      (pi (fun i : Fin n => P i.succ)).map (fun xs => Fin.cons x xs))

end Law
end SteinerTopology

/-! Literal finite trees, their labelings, and the source algorithm's leaf-subset candidates. -/

namespace SteinerTopology

universe u v

/-- Leaves carry distinct occurrence identifiers; an internal node also carries its
reference label. The reference labeling is arbitrary, not assumed optimal. -/
inductive Tree (L : Type u) (X : Type v) where
  | leaf (id : L)
  | node (reference : X) (n : ℕ) (children : Fin (n + 2) → Tree L X)

namespace Tree

variable {L : Type u} {X : Type v}

def Labeling : Tree L X → Type (max u v)
  | .leaf _ => PUnit
  | .node _ _ kids => X × ((i : _) → Labeling (kids i))

def Sample (t : Tree L X) := L × Labeling t

def rootReference (ℓ : L → X) : Tree L X → X
  | .leaf i => ℓ i
  | .node x _ _ => x

def rootLabel (ℓ : L → X) : (t : Tree L X) → Labeling t → X
  | .leaf i, _ => ℓ i
  | .node _ _ _, A => A.1

noncomputable def cost [PseudoMetricSpace X] (ℓ : L → X) :
    (t : Tree L X) → Labeling t → ℝ
  | .leaf _, _ => 0
  | .node _ _ kids, A => ∑ i, (cost ℓ (kids i) (A.2 i) +
      dist A.1 (rootLabel ℓ (kids i) (A.2 i)))

def referenceLabeling : (t : Tree L X) → Labeling t
  | .leaf _ => PUnit.unit
  | .node x _ kids => (x, fun i => referenceLabeling (kids i))

noncomputable def referenceCost [PseudoMetricSpace X] (ℓ : L → X) (t : Tree L X) : ℝ :=
  cost ℓ t (referenceLabeling t)

variable [DecidableEq L]

def leaves : Tree L X → Finset L
  | .leaf i => {i}
  | .node _ _ kids => Finset.univ.biUnion (fun i => leaves (kids i))

/-- Distinct leaf occurrences, including repeated sequences, have distinct identifiers. -/
def Unique : Tree L X → Prop
  | .leaf _ => True
  | .node _ _ kids => (∀ i, Unique (kids i)) ∧
      ∀ i j, i ≠ j → Disjoint (leaves (kids i)) (leaves (kids j))

def DegreeBound (p : ℕ) : Tree L X → Prop
  | .leaf _ => True
  | .node _ n kids => n + 2 ≤ p ∧ ∀ i, DegreeBound p (kids i)

def MinimumDegree (d : ℕ) : Tree L X → Prop
  | .leaf _ => True
  | .node _ n kids => d ≤ n + 2 ∧ ∀ i, MinimumDegree d (kids i)

/-- Only nonroot internal vertices need meet the lower degree bound. -/
def RootMinimumDegree (d : ℕ) : Tree L X → Prop
  | .leaf _ => True
  | .node _ _ kids => ∀ i, MinimumDegree d (kids i)

/-- A source candidate is a leaf label or the selected median of a nonempty
subset of at most `p` leaf occurrences. It is not a multiset with reused occurrences. -/
def Candidate (U : Finset L) (p : ℕ) (ℓ : L → X) (M : Finset L → X) (x : X) : Prop :=
  (∃ i ∈ U, ℓ i = x) ∨
  ∃ S : Finset L, S ⊆ U ∧ S.Nonempty ∧ S.card ≤ p ∧ M S = x

def Admissible (C : X → Prop) (ℓ : L → X) : (t : Tree L X) → Labeling t → Prop
  | .leaf i, _ => C (ℓ i)
  | .node _ _ kids, A => C A.1 ∧ ∀ i, Admissible C ℓ (kids i) (A.2 i)

/-- The supplied oracle solves the fixed-size Steiner/median subproblem exactly. -/
def MedianSpec [PseudoMetricSpace X] (p : ℕ) (ℓ : L → X) (M : Finset L → X) : Prop :=
  ∀ S : Finset L, S.Nonempty → S.card ≤ p → ∀ x : X,
    (∑ i ∈ S, dist (M S) (ℓ i)) ≤ ∑ i ∈ S, dist x (ℓ i)

/-- The original algorithm takes a leaf as its chosen median when the subset has
one or two occurrences. This does not restrict choices on larger subsets. -/
def SmallMedianLeaf (ℓ : L → X) (M : Finset L → X) : Prop :=
  ∀ S : Finset L, S.Nonempty → S.card ≤ 2 → ∃ i ∈ S, M S = ℓ i

def representativeSet {n : ℕ} {kids : Fin (n + 2) → Tree L X}
    (z : (i : Fin (n + 2)) → Sample (kids i)) : Finset L :=
  Finset.univ.image (fun i => (z i).1)

/-- The entire finite random construction. Children are sampled independently;
after fixing all child outcomes the next representative is chosen uniformly.
The node median is computed before that last choice. -/
noncomputable def sample (ℓ : L → X) (M : Finset L → X) :
    (t : Tree L X) → Law (Sample t)
  | .leaf i => .pure (i, PUnit.unit)
  | .node _ _ kids =>
    (Law.pi (fun i => sample ℓ M (kids i))).bind (fun z =>
      Law.uniform (fun i => ((z i).1,
        (M (representativeSet z), fun j => (z j).2))))

/-- The stronger induction potential: actual cost plus two boundary distances. -/
noncomputable def objective [PseudoMetricSpace X] (ℓ : L → X)
    (t : Tree L X) (a b : ℝ) (z : Sample t) : ℝ :=
  cost ℓ t z.2 + a * dist (rootLabel ℓ t z.2) (ℓ z.1) +
    b * dist (rootReference ℓ t) (ℓ z.1)

/-- Each nonroot node receives `a=1` and the parent's coefficient as `b`.
At the top call `a=b=0`, so outgoing root edges have coefficient one. -/
noncomputable def bound [PseudoMetricSpace X] (ℓ : L → X) :
    Tree L X → ℝ → ℝ → ℝ
  | .leaf _, _, _ => 0
  | .node x n kids, a, b =>
    let q : ℝ := 1 + (a + b) / (n + 2)
    ∑ i, (q * dist x (rootReference ℓ (kids i)) + bound ℓ (kids i) 1 q)

/-- A mechanically computable certificate that every edge coefficient is at most R. -/
noncomputable def CoefficientCap : Tree L X → ℝ → ℝ → ℝ → Prop
  | .leaf _, _, _, _ => True
  | .node _ n kids, a, b, R =>
    let q : ℝ := 1 + (a + b) / (n + 2)
    q ≤ R ∧ ∀ i, CoefficientCap (kids i) 1 q R

/-- The source algorithm's minimum objective, without presuming it can be found cheaply. -/
noncomputable def algorithmCost [PseudoMetricSpace X] (p : ℕ) (ℓ : L → X)
    (M : Finset L → X) (t : Tree L X) : ℝ :=
  sInf {r : ℝ | ∃ A : Labeling t,
    Admissible (Candidate (leaves t) p ℓ M) ℓ t A ∧ cost ℓ t A = r}

/-- Two rooted components joined by the selected edge of the original tree. -/
def twoChildren (left right : Tree L X) (i : Fin 2) : Tree L X :=
  if i = 0 then left else right

def edgeJoin (ℓ : L → X) (left right : Tree L X) : Tree L X :=
  .node (rootReference ℓ left) 0 (twoChildren left right)

noncomputable def edgeCost [PseudoMetricSpace X] (ℓ : L → X)
    (left right : Tree L X) (A : Labeling left) (B : Labeling right) : ℝ :=
  cost ℓ left A + cost ℓ right B + dist (rootLabel ℓ left A) (rootLabel ℓ right B)

noncomputable def edgeAlgorithmCost [PseudoMetricSpace X] (p : ℕ) (ℓ : L → X)
    (M : Finset L → X) (left right : Tree L X) : ℝ :=
  sInf {r : ℝ | ∃ A : Labeling left, ∃ B : Labeling right,
    Admissible (Candidate (leaves left ∪ leaves right) p ℓ M) ℓ left A ∧
    Admissible (Candidate (leaves left ∪ leaves right) p ℓ M) ℓ right B ∧
    edgeCost ℓ left right A B = r}

/-- Local edge weight for arity n + 2. The leaf choice works at every arity. -/
noncomputable def adaptiveStep (p n : ℕ) (a b : ℝ) : ℝ :=
  if n + 2 ≤ p ∧ a ≤ (n : ℝ) then 1 + (a + b) / (n + 2)
  else 1 + ((n : ℝ) + b) / (n + 2)

noncomputable def adaptiveBound [PseudoMetricSpace X] (p : ℕ) (ℓ : L → X) : Tree L X → ℝ → ℝ → ℝ
  | .leaf _, _, _ => 0
  | .node x n kids, a, b =>
    let q := adaptiveStep p n a b
    ∑ i, (q * dist x (rootReference ℓ (kids i)) + adaptiveBound p ℓ (kids i) 1 q)

noncomputable def adaptiveFactor (p : ℕ) : Tree L X → ℝ → ℝ → ℝ
  | .leaf _, _, _ => 1
  | .node _ n kids, a, b =>
    let q := adaptiveStep p n a b
    max q (Finset.univ.sup' Finset.univ_nonempty fun i => adaptiveFactor p (kids i) 1 q)

end Tree

/-- One step in the explicit coefficient recursion. -/
noncomputable def coefficientStep (d : ℕ) (B : ℝ) : ℝ := 1 + (1 + B) / d

/-- Degrees listed from the edge's tail back towards the root. -/
noncomputable def pathCoefficient : List ℕ → ℝ
  | [] => 1
  | d :: ds => coefficientStep d (pathCoefficient ds)

end SteinerTopology
-- END SHARED DEFINITIONS

namespace SteinerTopologyChallenge

open SteinerTopology SteinerTopology.Tree

universe u v
variable {L : Type u} {X : Type v} [DecidableEq L] [PseudoMetricSpace X]
variable (ℓ : L → X) (M : Finset L → X)

/-- Lemma 2.1: representative support. -/
theorem sample_rep_mem (t : Tree L X) (z : Sample t)
    (hz : Law.Mem z (sample ℓ M t)) : z.1 ∈ leaves t := by
  sorry

/-- Lemma 2.1: distinct leaf occurrences. -/
theorem representative_injective {n : ℕ} {kids : Fin (n + 2) → Tree L X}
    (hdis : ∀ i j, i ≠ j → Disjoint (leaves (kids i)) (leaves (kids j)))
    (z : (i : Fin (n + 2)) → Sample (kids i))
    (hz : ∀ i, (z i).1 ∈ leaves (kids i)) : Function.Injective (fun i => (z i).1) := by
  sorry

/-- Lemma 2.1: literal candidate labels. -/
theorem sample_admissible (p : ℕ) (t : Tree L X) (hu : Unique t)
    (hp : DegreeBound p t) (z : Sample t) (hz : Law.Mem z (sample ℓ M t)) :
    Admissible (Candidate (leaves t) p ℓ M) ℓ t z.2 := by
  sorry

/-- Lemma 2.2: boundary-potential induction. -/
theorem sample_bound (p : ℕ) (hM : MedianSpec p ℓ M) (t : Tree L X)
    (hu : Unique t) (hp : DegreeBound p t) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (sample ℓ M t).expect (objective ℓ t a b) ≤ bound ℓ t a b := by
  sorry

/-- Theorem 1.1: actual candidate witness. -/
theorem exists_candidate_bound (p : ℕ) (hM : MedianSpec p ℓ M) (t : Tree L X)
    (hu : Unique t) (hp : DegreeBound p t) :
    ∃ A : Labeling t, Admissible (Candidate (leaves t) p ℓ M) ℓ t A ∧
      cost ℓ t A ≤ bound ℓ t 0 0 := by
  sorry

/-- Theorem 1.1: weighted candidate optimum. -/
theorem algorithm_bound (p : ℕ) (hM : MedianSpec p ℓ M) (t : Tree L X)
    (hu : Unique t) (hp : DegreeBound p t) :
    algorithmCost p ℓ M t ≤ bound ℓ t 0 0 := by
  sorry

/-- Theorem 1.1: coefficient certificate. -/
theorem algorithm_ratio (p : ℕ) (hM : MedianSpec p ℓ M) (t : Tree L X)
    (hu : Unique t) (hp : DegreeBound p t) (R : ℝ)
    (hcap : CoefficientCap t 0 0 R) :
    algorithmCost p ℓ M t ≤ R * referenceCost ℓ t := by
  sorry

/-- Corollary 3.1: nonregular degree range, root exempt. -/
theorem root_degree_range_ratio (p d : ℕ) (hd : 2 ≤ d) (hM : MedianSpec p ℓ M)
    (t : Tree L X) (hu : Unique t) (hp : DegreeBound p t)
    (hmin : RootMinimumDegree d t) :
    algorithmCost p ℓ M t ≤ ((d + 1 : ℝ) / (d - 1)) * referenceCost ℓ t := by
  sorry

/-- Corollary 3.2: finite-depth envelope. -/
theorem path_coefficient_envelope (d : ℕ) (hd : 2 ≤ d) (ds : List ℕ)
    (hds : ∀ k ∈ ds, d ≤ k) :
    pathCoefficient ds ≤
      ((d + 1 : ℝ) - 2 / (d : ℝ) ^ ds.length) / (d - 1) := by
  sorry

/-- Corollary 3.2: equality for a constant degree path. -/
theorem pathCoefficient_replicate (d h : ℕ) (hd : 2 ≤ d) :
    pathCoefficient (List.replicate h d) =
      ((d + 1 : ℝ) - 2 / (d : ℝ) ^ h) / (d - 1) := by
  sorry

/-- Theorem 3.3: original-edge witness. -/
theorem edge_candidate_bound (p : ℕ) (hp : 2 ≤ p) (hM : MedianSpec p ℓ M)
    (left right : Tree L X) (hl : Unique left) (hr : Unique right)
    (hdis : Disjoint (leaves left) (leaves right))
    (hpl : DegreeBound p left) (hpr : DegreeBound p right) :
    ∃ A : Labeling left, ∃ B : Labeling right,
      Admissible (Candidate (leaves left ∪ leaves right) p ℓ M) ℓ left A ∧
      Admissible (Candidate (leaves left ∪ leaves right) p ℓ M) ℓ right B ∧
      edgeCost ℓ left right A B ≤
        dist (rootReference ℓ left) (rootReference ℓ right) +
          bound ℓ left 1 1 + bound ℓ right 1 1 := by
  sorry

/-- Theorem 3.3: original-edge ratio. -/
theorem edge_algorithm_ratio (p : ℕ) (hp : 2 ≤ p) (hM : MedianSpec p ℓ M)
    (left right : Tree L X) (hl : Unique left) (hr : Unique right)
    (hdis : Disjoint (leaves left) (leaves right))
    (hpl : DegreeBound p left) (hpr : DegreeBound p right)
    (R : ℝ) (hR : 1 ≤ R)
    (hcl : CoefficientCap left 1 1 R) (hcr : CoefficientCap right 1 1 R) :
    edgeAlgorithmCost p ℓ M left right ≤
      R * (referenceCost ℓ left + referenceCost ℓ right +
        dist (rootReference ℓ left) (rootReference ℓ right)) := by
  sorry

/-- Theorem 4.2, strict factor bound. -/
theorem adaptiveFactor_lt_two (p : ℕ) (t : Tree L X) (a b : ℝ) (hb : b < 2) :
    adaptiveFactor p t a b < 2 := by
  sorry

/-- Lemma 4.1, nearest representative. -/
theorem leaf_estimate (n : ℕ) (O : X) (o y r : Fin (n + 2) → X)
    (c : Fin (n + 2) → ℝ) (b : ℝ) (hb : 0 ≤ b) :
    ∃ j, (∑ i, (c i + dist (r j) (y i))) + b * dist O (r j) ≤
      ∑ i, ((1 + ((n : ℝ) + b) / (n + 2)) * dist O (o i) +
        (c i + dist (y i) (r i) +
          (1 + ((n : ℝ) + b) / (n + 2)) * dist (o i) (r i))) := by
  sorry

/-- Theorem 4.2, boundary potential. -/
theorem adaptive_witness (p : ℕ) (hM : MedianSpec p ℓ M) (t : Tree L X)
    (hu : Unique t) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∃ z : Sample t, z.1 ∈ leaves t ∧
      Admissible (Candidate (leaves t) p ℓ M) ℓ t z.2 ∧
      objective ℓ t a b z ≤ adaptiveBound p ℓ t a b := by
  sorry

/-- Theorem 4.2, admissible labeling. -/
theorem adaptive_candidate_bound (p : ℕ) (hM : MedianSpec p ℓ M) (t : Tree L X)
    (hu : Unique t) :
    ∃ A : Labeling t, Admissible (Candidate (leaves t) p ℓ M) ℓ t A ∧
      cost ℓ t A ≤ adaptiveBound p ℓ t 0 0 := by
  sorry

/-- Theorem 4.2, weighted cost. -/
theorem adaptive_algorithm_bound (p : ℕ) (hM : MedianSpec p ℓ M) (t : Tree L X)
    (hu : Unique t) :
    algorithmCost p ℓ M t ≤ adaptiveBound p ℓ t 0 0 := by
  sorry

/-- Theorem 4.2, rooted ratio. -/
theorem adaptive_algorithm_ratio (p : ℕ) (hM : MedianSpec p ℓ M) (t : Tree L X)
    (hu : Unique t) :
    algorithmCost p ℓ M t ≤ adaptiveFactor p t 0 0 * referenceCost ℓ t := by
  sorry

/-- Corollary 4.3, edge witness. -/
theorem adaptive_edge_candidate (p : ℕ) (hM : MedianSpec p ℓ M)
    (left right : Tree L X) (hl : Unique left) (hr : Unique right)
    (hdis : Disjoint (leaves left) (leaves right)) :
    ∃ A : Labeling left, ∃ B : Labeling right,
      Admissible (Candidate (leaves left ∪ leaves right) p ℓ M) ℓ left A ∧
      Admissible (Candidate (leaves left ∪ leaves right) p ℓ M) ℓ right B ∧
      edgeCost ℓ left right A B ≤
        dist (rootReference ℓ left) (rootReference ℓ right) +
          adaptiveBound p ℓ left 1 1 + adaptiveBound p ℓ right 1 1 := by
  sorry

/-- Corollary 4.3, weighted cost. -/
theorem adaptive_edge_bound (p : ℕ) (hM : MedianSpec p ℓ M)
    (left right : Tree L X) (hl : Unique left) (hr : Unique right)
    (hdis : Disjoint (leaves left) (leaves right)) :
    edgeAlgorithmCost p ℓ M left right ≤
      dist (rootReference ℓ left) (rootReference ℓ right) +
        adaptiveBound p ℓ left 1 1 + adaptiveBound p ℓ right 1 1 := by
  sorry

/-- Corollary 4.3, original edge ratio. -/
theorem adaptive_edge_guarantee (p : ℕ) (hM : MedianSpec p ℓ M)
    (left right : Tree L X) (hl : Unique left) (hr : Unique right)
    (hdis : Disjoint (leaves left) (leaves right)) :
    max 1 (max (adaptiveFactor p left 1 1) (adaptiveFactor p right 1 1)) < 2 ∧
    edgeAlgorithmCost p ℓ M left right ≤
      max 1 (max (adaptiveFactor p left 1 1) (adaptiveFactor p right 1 1)) *
      (referenceCost ℓ left + referenceCost ℓ right +
        dist (rootReference ℓ left) (rootReference ℓ right)) := by
  sorry

/-- Example in Section 5, comparison with leaf factor. -/
theorem fan_gap (n : ℕ) (hn : 3 < n + 2) :
    adaptiveStep 3 1 0 0 = 1 ∧
    adaptiveStep 3 n 1 1 = 2 - 1 / ((n : ℝ) + 2) ∧
    adaptiveStep 3 n 1 1 < 2 - 2 / (3 * ((n : ℝ) + 2)) := by
  sorry

end SteinerTopologyChallenge
