import Mathlib

open scoped BigOperators

namespace FragmentRepairChallenge

/-- The immutable thread arcs and symbols, and a finite library of supported match pairs.
The results hold for lists of pairs, including ungapped fragments. -/
structure Model (V F S : Type*) where
  thread : Finset (V × V)
  symbol : V → S
  «matches» : F → Finset (V × V)
  weight : F → ℝ
  nonnegative : ∀ f, 0 ≤ weight f

variable {V F S : Type*}

def Arc (M : Model V F S) (A : Finset F) : Option F → V → V → Prop
  | none => fun u v => (u, v) ∈ M.thread
  | some f => fun u v => f ∈ A ∧ ((u, v) ∈ M.«matches» f ∨ (v, u) ∈ M.«matches» f)

/-- Each step records the provenance of the particular directed arc used. -/
inductive Walk (M : Model V F S) (A : Finset F) : V → V → List (Option F) → Prop
  | refl (u) : Walk M A u u []
  | step {u v w l rest} :
      Arc M A l u v → Walk M A v w rest → Walk M A u w (l :: rest)

def Consistent (M : Model V F S) (A : Finset F) : Prop :=
  ∃ rank : V → ℕ,
    (∀ e ∈ M.thread, rank e.1 < rank e.2) ∧
    ∀ f ∈ A, ∀ e ∈ M.«matches» f, rank e.1 = rank e.2

def EqualColumn (M : Model V F S) (A : Finset F) (u v : V) : Prop :=
  ∃ labels, Walk M A u v labels ∧ none ∉ labels

def StrictReach (M : Model V F S) (A : Finset F) (u v : V) : Prop :=
  ∃ labels, Walk M A u v labels ∧ none ∈ labels

def letterNode (M : Model V F S) (rank : V → ℕ) (v : V) : ℕ × S :=
  (rank v, M.symbol v)

variable [DecidableEq F]

def ValidRelease
    (M : Model V F S) (A H P D : Finset F) (k : ℕ) : Prop :=
  D ⊆ A \ H ∧ D.card ≤ k ∧ Consistent M ((A \ D) ∪ P)

noncomputable def weight (M : Model V F S) (A : Finset F) : ℝ :=
  ∑ f ∈ A, M.weight f

def ProposedImprovement
    (M : Model V F S) (A H P D : Finset F) (packetCap releaseCap : ℕ) : Prop :=
  Disjoint A P ∧ 1 ≤ P.card ∧ P.card ≤ packetCap ∧
  ValidRelease M A H P D releaseCap ∧ weight M D < weight M P

def crosses (X : Finset V) (e : V × V) : Prop :=
  (e.1 ∈ X ∧ e.2 ∉ X) ∨ (e.2 ∈ X ∧ e.1 ∉ X)

noncomputable def cutReleases (M : Model V F S) (A H : Finset F) (X : Finset V) :
    Finset F := by
  classical
  exact (A \ H).filter (fun f => ∃ e ∈ M.«matches» f, crosses X e)

def safeSide (M : Model V F S) (H : Finset F) (s t : V) (X : Finset V) : Prop :=
  s ∈ X ∧ t ∉ X ∧ (∀ e ∈ M.thread, e.1 ∈ X → e.2 ∈ X) ∧
    ∀ f ∈ H, ∀ e ∈ M.«matches» f, ¬ crosses X e

end FragmentRepairChallenge

open scoped BigOperators

namespace FragmentRepairChallenge

variable {V F S : Type*} [Fintype V] [DecidableEq V] [DecidableEq F]

/-- Theorem 1: a closed walk is an order conflict precisely when it uses a thread arc. -/
theorem order_conflict (M : Model V F S) (A : Finset F) :
    Consistent M A ↔ ∀ x, ¬ StrictReach M A x x := by
  sorry

/-- Theorem 1: storing the rank as the column mark preserves exactly the equalities,
and refining the node by its letter preserves substitutions and occurrence symbols. -/
theorem literal_marked_columns (M : Model V F S) (A : Finset F) (h : Consistent M A) :
    ∃ rank : V → ℕ,
      (∀ e ∈ M.thread, (letterNode M rank e.1).1 < (letterNode M rank e.2).1) ∧
      (∀ x y, (letterNode M rank x).1 = (letterNode M rank y).1 ↔
        EqualColumn M A x y) ∧
      ∀ x y, letterNode M rank x = letterNode M rank y ↔
        EqualColumn M A x y ∧ M.symbol x = M.symbol y := by
  sorry

/-- Theorem 2: some removable token on a fixed labeled witness must be withdrawn. -/
theorem witness_hits_release
    (M : Model V F S) (A H P D : Finset F) (k : ℕ) (x : V) (labels : List (Option F))
    (hw : Walk M (A ∪ P) x x labels) (hs : none ∈ labels)
    (hdisjoint : Disjoint A P) (hd : ValidRelease M A H P D k) :
    ∃ f ∈ D, some f ∈ labels := by
  sorry

/-- Theorem 2: the branches cover every repair with the given weight budget. -/
theorem bounded_branch_cover
    (M : Model V F S) (A H P : Finset F) (k : ℕ) (budget : ℝ)
    (x : V) (labels : List (Option F))
    (hw : Walk M (A ∪ P) x x labels) (hs : none ∈ labels) (hd : Disjoint A P) :
    (∃ D, ValidRelease M A H P D k ∧ weight M D ≤ budget) ↔
      ∃ f ∈ A \ H, some f ∈ labels ∧
        ∃ D, f ∈ D ∧ ValidRelease M A H P D k ∧ weight M D ≤ budget := by
  sorry

/-- Theorem 3: one new equality can only break consistency along a prior strict path. -/
theorem unit_order_obstruction
    (M : Model V F S) (A : Finset F) (f : F) (s t : V)
    (hA : Consistent M A) (hf : M.«matches» f = {(s, t)}) :
    (¬ Consistent M (insert f A) ↔ StrictReach M A s t ∨ StrictReach M A t s) ∧
      ¬ (StrictReach M A s t ∧ StrictReach M A t s) := by
  sorry

/-- Theorem 3: a cut crossing no protected arc has the same best cost as releasing
whole unit fragments. Protected fragments can impose any number of «matches». -/
theorem unit_cut_equivalence
    (M : Model V F S) (A H : Finset F) (f : F) (s t : V) (budget : ℝ)
    (hA : Consistent M A) (hH : H ⊆ A) (hfresh : f ∉ A)
    (hf : M.«matches» f = {(s, t)}) (hst : StrictReach M A s t)
    (hunit : ∀ g ∈ A \ H, ∃ x y, M.«matches» g = {(x, y)}) :
    (∃ D, D ⊆ A \ H ∧ Consistent M (insert f (A \ D)) ∧ weight M D ≤ budget) ↔
      ∃ X, safeSide M H s t X ∧ weight M (cutReleases M A H X) ≤ budget := by
  sorry

/-- Theorem 4: accepting a positive-gain repair increases the exact fragment weight. -/
theorem gain_formula
    (M : Model V F S) (A H P D : Finset F) (packetCap releaseCap : ℕ)
    (h : ProposedImprovement M A H P D packetCap releaseCap) :
    Consistent M ((A \ D) ∪ P) ∧
      weight M ((A \ D) ∪ P) - weight M A = weight M P - weight M D ∧
      weight M A < weight M ((A \ D) ∪ P) := by
  sorry

/-- Theorem 4: after checking every packet, the best feasible loss for each certifies
the bounded local optimum. -/
theorem local_optimum
    (M : Model V F S) (A H : Finset F) (packetCap releaseCap : ℕ)
    (hchecked : ∀ P : Finset F, Disjoint A P → 1 ≤ P.card → P.card ≤ packetCap →
      (∃ D, ValidRelease M A H P D releaseCap) →
      ∃ D, ValidRelease M A H P D releaseCap ∧ weight M P ≤ weight M D ∧
        ∀ D', ValidRelease M A H P D' releaseCap → weight M D ≤ weight M D') :
    ∀ P D, ¬ ProposedImprovement M A H P D packetCap releaseCap := by
  sorry

/-- Theorem 4: strict gain prevents repeated states in a fixed finite library. -/
theorem finite_improvements [Fintype F]
    (M : Model V F S) (states : List (Finset F))
    (h : states.Pairwise (fun a b => weight M a < weight M b)) :
    states.length ≤ 2 ^ Fintype.card F := by
  sorry

end FragmentRepairChallenge
