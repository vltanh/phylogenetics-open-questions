import TwoSiteVertices.Defs

namespace TwoSiteVertices

/-- Unordered taxon pairs, stored in increasing order. -/
abbrev Edge (n : ℕ) := {q : Fin n × Fin n // q.1 < q.2}

def firstEdge (n : ℕ) (hn : 3 ≤ n) : Edge n :=
  ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by change (0 : ℕ) < 1; decide⟩

def lastEdge (n : ℕ) (hn : 3 ≤ n) : Edge n :=
  ⟨(⟨n - 2, by omega⟩, ⟨n - 1, by omega⟩), by change n - 2 < n - 1; omega⟩

def heightScale (n : ℕ) : ℕ := 4 * 5 ^ n

def forwardTree (n : ℕ) (e : Edge n) : ℝ := (5 ^ e.1.2.val : ℕ)

def reverseTree (n : ℕ) (e : Edge n) : ℝ :=
  (heightScale n * 5 ^ (n - 1 - e.1.1.val) : ℕ)

def treeDifference (n : ℕ) (e : Edge n) : ℝ := reverseTree n e - forwardTree n e

def treeWidth (n : ℕ) (hn : 3 ≤ n) : ℝ :=
  treeDifference n (firstEdge n hn) - treeDifference n (lastEdge n hn)

abbrev MiddleEdge (n : ℕ) (hn : 3 ≤ n) :=
  {e : Edge n // e ≠ lastEdge n hn ∧ e ≠ firstEdge n hn}

def treeLevels (n : ℕ) (hn : 3 ≤ n) (e : MiddleEdge n hn) : ℝ :=
  treeDifference n e.1 - treeDifference n (lastEdge n hn)

/-- Every ordered taxon triple satisfies the usual ultrametric inequalities. -/
def IsUltrametric (n : ℕ) (u : Edge n → ℝ) : Prop :=
  ∀ (i j k : Fin n) (hij : i < j) (hjk : j < k),
    let a := u ⟨(i,j), hij⟩
    let b := u ⟨(i,k), lt_trans hij hjk⟩
    let c := u ⟨(j,k), hjk⟩
    a ≤ max b c ∧ b ≤ max a c ∧ c ≤ max a b

/-- Strict positive heights on all nested clusters give a fully resolved
forward caterpillar, with no zero internal lengths. -/
def IsForwardCaterpillar (n : ℕ) (u : Edge n → ℝ) : Prop :=
  (∀ e, 0 < u e) ∧
  ∀ (i j k : Fin n) (hij : i < j) (hjk : j < k),
    u ⟨(i,j), hij⟩ < u ⟨(i,k), lt_trans hij hjk⟩ ∧
    u ⟨(i,k), lt_trans hij hjk⟩ = u ⟨(j,k), hjk⟩

def IsReverseCaterpillar (n : ℕ) (u : Edge n → ℝ) : Prop :=
  (∀ e, 0 < u e) ∧
  ∀ (i j k : Fin n) (hij : i < j) (hjk : j < k),
    u ⟨(j,k), hjk⟩ < u ⟨(i,j), hij⟩ ∧
    u ⟨(i,j), hij⟩ = u ⟨(i,k), lt_trans hij hjk⟩

end TwoSiteVertices
