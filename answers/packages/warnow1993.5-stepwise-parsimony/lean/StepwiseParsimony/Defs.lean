import Mathlib

open scoped BigOperators

namespace StepwiseParsimony

abbrev Vertex := Sum ℕ ℕ

structure Tree where
  vertices : Finset Vertex
  edges : Finset (Vertex × Vertex)

def Tree.adj (t : Tree) (u v : Vertex) : Prop :=
  (u, v) ∈ t.edges ∨ (v, u) ∈ t.edges

def Tree.degree (t : Tree) (u : Vertex) : ℕ :=
  (t.edges.filter (fun e => e.1 = u ∨ e.2 = u)).card

def Tree.Valid (t : Tree) (n : ℕ) : Prop :=
  2 ≤ n ∧
  (∀ j : ℕ, Sum.inl j ∈ t.vertices ↔ j < n) ∧
  (∀ e ∈ t.edges, e.1 ∈ t.vertices ∧ e.2 ∈ t.vertices ∧
    e.1 ≠ e.2 ∧ (e.2, e.1) ∉ t.edges) ∧
  (∀ u ∈ t.vertices, ∀ v ∈ t.vertices,
    ∃ p : List Vertex, p.head? = some u ∧ p.getLast? = some v ∧
      p.IsChain t.adj) ∧
  t.edges.card + 1 = t.vertices.card ∧
  (∀ j < n, t.degree (Sum.inl j) = 1) ∧
  (∀ j : ℕ, Sum.inr j ∈ t.vertices → t.degree (Sum.inr j) = 3)

def Tree.Graft (t u : Tree) (i : ℕ) : Prop :=
  ∃ (a b : Vertex) (j : ℕ),
    let p : Vertex := Sum.inr j
    let x : Vertex := Sum.inl i
    (a, b) ∈ t.edges ∧ p ∉ t.vertices ∧ x ∉ t.vertices ∧
    u.vertices = insert x (insert p t.vertices) ∧
    u.edges = insert (a, p) (insert (p, b) (insert (p, x) (t.edges.erase (a, b))))

structure LabelCost (A : Type*) where
  value : A → A → ℝ
  nonneg : ∀ a b, 0 ≤ value a b
  diagonal : ∀ a, value a a = 0
  symmetric : ∀ a b, value a b = value b a
  triangle : ∀ a b c, value a c ≤ value a b + value b c

noncomputable def score {A : Type*}
    (d : LabelCost A) (data : ℕ → A) (t : Tree) (n : ℕ) : ℝ :=
  sInf {s | ∃ labels : Vertex → A,
    (∀ i < n, labels (Sum.inl i) = data i) ∧
    s = ∑ e ∈ t.edges, d.value (labels e.1) (labels e.2)}

noncomputable def optimal {A : Type*}
    (d : LabelCost A) (data : ℕ → A) (n : ℕ) : ℝ :=
  sInf {s | ∃ t : Tree, t.Valid n ∧ s = score d data t n}

def Greedy {A : Type*} (d : LabelCost A) (data : ℕ → A)
    (t : ℕ → Tree) (n : ℕ) : Prop :=
  2 ≤ n ∧
  (∀ i, 2 ≤ i → i ≤ n → (t i).Valid i) ∧
  (∀ i, 2 ≤ i → i < n →
    (t i).Graft (t (i + 1)) i ∧
    ∀ u : Tree, u.Valid (i + 1) → (t i).Graft u i →
      score d data (t (i + 1)) (i + 1) ≤ score d data u (i + 1))

noncomputable def insertionDistance {A : Type*}
    (d : LabelCost A) (data : ℕ → A) (i : ℕ) : ℝ :=
  sInf {r | ∃ j < i, r = d.value (data i) (data j)}

def PrimOrder {A : Type*} (d : LabelCost A) (data : ℕ → A) (n : ℕ) : Prop :=
  ∀ i, 1 ≤ i → i < n →
    ∀ j, i ≤ j → j < n → ∀ k < i,
      insertionDistance d data i ≤ d.value (data j) (data k)

noncomputable def harmonicFactor (n : ℕ) : ℝ :=
  2 * ∑ i ∈ Finset.Ico 2 (n + 1), (1 : ℝ) / (i : ℝ)

noncomputable def weightedHamming {S : Type*} [DecidableEq S] {m : ℕ}
    (w : Fin m → ℝ) (hw : ∀ j, 0 ≤ w j) : LabelCost (Fin m → S) where
  value x y := ∑ j, if x j = y j then 0 else w j
  nonneg x y := Finset.sum_nonneg (fun j _ => by
    split
    · exact le_rfl
    · exact hw j)
  diagonal x := by simp
  symmetric x y := by
    apply Finset.sum_congr rfl
    intro j hj
    by_cases h : x j = y j
    · simp [h]
    · simp [h, Ne.symm h]
  triangle x y z := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro j hj
    by_cases hxy : x j = y j <;> by_cases hyz : y j = z j
    · simp [hxy, hyz]
    · simp [hxy, hyz]
    · simp [hxy, hyz]
    · by_cases hxz : x j = z j
      · simp only [if_neg hxy, if_neg hyz, if_pos hxz]
        exact add_nonneg (hw j) (hw j)
      · simp only [if_neg hxy, if_neg hyz, if_neg hxz]
        exact le_add_of_nonneg_right (hw j)

noncomputable def binaryCost {m : ℕ} (w : Fin m → ℝ)
    (hw : ∀ j, 0 < w j) : LabelCost (Fin m → Bool) :=
  weightedHamming w (fun j => le_of_lt (hw j))

noncomputable def binaryLower {m : ℕ} (w : Fin m → ℝ)
    (data : ℕ → Fin m → Bool) (n : ℕ) : ℝ := by
  classical
  exact ∑ j, if ∃ i < n, ∃ k < n, data i j ≠ data k j then w j else 0

def witnessData (i : ℕ) (j : Fin 2) : Fin 3 :=
  if j.val = 0 then
    if i = 1 ∨ i = 4 then 1 else 0
  else
    if i = 1 then 1 else if i = 2 ∨ i = 4 then 2 else 0

noncomputable def witnessCost : LabelCost (Fin 2 → Fin 3) :=
  weightedHamming (fun _ => 1) (fun _ => by norm_num)

end StepwiseParsimony
