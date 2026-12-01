module
public import Mathlib
public section
namespace OrderBudget

/-- Any finite matrix of reals is represented by its within-row weak ranks. -/
abbrev Table := ℕ → ℕ → ℕ
def StrictOn (M : Table) (rows : Finset ℕ) (order : List ℕ) : Prop :=
  ∀ r ∈ rows, order.Pairwise (fun i j => M r i < M r j)

def Ordered (M : Table) (rows cols : Finset ℕ) : Prop :=
  ∃ order : List ℕ, order.Nodup ∧ order.toFinset = cols ∧ StrictOn M rows order

def Quota (M : Table) (rows cols : Finset ℕ) (minR minC : ℕ) : Prop :=
  ∃ R ⊆ rows, ∃ C ⊆ cols, minR ≤ R.card ∧ minC ≤ C.card ∧ Ordered M R C

def conflict (M : Table) (R C : Finset ℕ) (e : Finset (ℕ ⊕ ℕ)) : Prop :=
  (∃ r ∈ R, ∃ u ∈ C, ∃ v ∈ C, u ≠ v ∧ M r u = M r v ∧
    e = {Sum.inl r, Sum.inr u, Sum.inr v}) ∨
  (∃ r ∈ R, ∃ s ∈ R, ∃ u ∈ C, ∃ v ∈ C, M r u < M r v ∧ M s v < M s u ∧
    e = {Sum.inl r, Sum.inl s, Sum.inr u, Sum.inr v})

def bad (M : Table) (rows : Finset ℕ) (cs : List ℕ) (t : ℕ × ℕ × ℕ) : Prop :=
  let (r,u,v) := t
  r ∈ rows ∧ (u,v) ∈ cs.zip cs.tail ∧ M r v ≤ M r u

noncomputable def witness? (M : Table) (rows : Finset ℕ) (cs : List ℕ) :
    Option (ℕ × ℕ × ℕ) := by
  classical
  exact if h : ∃ t, bad M rows cs t then some h.choose else none

noncomputable def search (M : Table) (anchor : ℕ) :
    ℕ → Finset ℕ → List ℕ → ℕ → ℕ → Prop
  | 0, rows, cs, _, _ => (witness? M rows cs).isNone = true
  | f+1, rows, cs, a, b => match witness? M rows cs with
    | none => True
    | some (r,u,v) =>
      (0 < a ∧ r ≠ anchor ∧ search M anchor f (rows.erase r) cs (a-1) b) ∨
      (0 < b ∧ (search M anchor f rows (cs.erase u) a (b-1) ∨
                search M anchor f rows (cs.erase v) a (b-1)))

def anchorOrder (M : Table) (r m : ℕ) : List ℕ :=
  (List.range m).mergeSort (fun i j => decide (M r i < M r j ∨ (M r i = M r j ∧ i ≤ j)))

/-- A simple graph with an explicit ordering of its edges for indexing the blocks. -/
structure Graph where
  n : ℕ
  edges : List (ℕ × ℕ)
  simple : edges.Nodup
  ends : ∀ e ∈ edges, e.1 < e.2 ∧ e.2 < n

def inducedCount (G : Graph) (S : Finset ℕ) : ℕ :=
  (G.edges.filter fun e => decide (e.1 ∈ S ∧ e.2 ∈ S)).length

def densest (G : Graph) (k : ℕ) : ℕ :=
  ((Finset.range G.n).powerset.filter fun S => S.card ≤ k).sup (inducedCount G)

def incident (G : Graph) (edge vertex : ℕ) : Bool :=
  match G.edges[edge]? with
  | none => false
  | some (u,v) => u == vertex || v == vertex

def blockEntry (c : ℕ) (flip : Bool) : ℕ :=
  2*(c/2) + (if flip then 1-(c%2) else c%2)

def rowMatrix (G : Graph) (k : ℕ) : Table := fun r c =>
  blockEntry c (decide (k+1 ≤ r) && incident G (c/2) (r-(k+1)))

def colMatrix (G : Graph) : Table := fun r c =>
  let baseline := G.edges.length + 1
  blockEntry c (decide (baseline ≤ r) && incident G (r-baseline) (c/2))

end OrderBudget

namespace OrderBudgetChallenge
open OrderBudget

theorem obstruction (M : Table) (R C : Finset ℕ) :
    Ordered M R C ↔ ¬ ∃ e, conflict M R C e := by
  sorry

theorem anchor_search (M : Table) (n m a b : ℕ) (ha : a < n) (hb : b < m) :
    Quota M (Finset.range n) (Finset.range m) (n-a) (m-b) ↔
    ∃ r < a+1, search M r (a+b) (Finset.range n) (anchorOrder M r m) a b := by
  sorry

theorem matrix_kernel (M : Table) (R C : Finset ℕ) (a b : ℕ)
    (ha : a < R.card) (hb : b < C.card) :
    ∃ R' ⊆ R, ∃ C' ⊆ C,
      a < R'.card ∧ b < C'.card ∧ R'.card+C'.card ≤ 4*(a+b+1)^4+a+b+2 ∧
      (∀ A ⊆ R', ∀ B ⊆ C', A.card ≤ a → B.card ≤ b →
        (Ordered M (R' \ A) (C' \ B) ↔ Ordered M (R \ A) (C \ B))) ∧
      (Quota M R' C' (R'.card-a) (C'.card-b) ↔ Quota M R C (R.card-a) (C.card-b)) := by
  sorry

theorem row_optimum (G : Graph) (k c : ℕ) (hk : 2 ≤ k) (hv : k ≤ G.n)
    (he : k.choose 2 ≤ G.edges.length) :
    Quota (rowMatrix G k) (Finset.range (G.n+k+1)) (Finset.range (2*G.edges.length))
      (G.n+1) c ↔ c ≤ G.edges.length + densest G k := by
  sorry

theorem column_optimum (G : Graph) (k r : ℕ) (hk : 2 ≤ k) (hv : k ≤ G.n)
    (he : k.choose 2 ≤ G.edges.length) :
    Quota (colMatrix G) (Finset.range (2*G.edges.length+1)) (Finset.range (2*G.n))
      r (2*G.n-k) ↔ r ≤ G.edges.length + 1 + densest G k := by
  sorry

end OrderBudgetChallenge
