import Mathlib

namespace OneSidedChallenge

structure TreeDistance (A : Type*) where
  d : A → A → ℝ
  nonneg : ∀ a b, 0 ≤ d a b
  symm : ∀ a b, d a b = d b a
  diag : ∀ a, d a a = 0
  triangle : ∀ a b c, d a c ≤ d a b + d b c
  four : ∀ a b c e, d a b + d c e ≤ max (d a c + d b e) (d a e + d b c)

structure Bounds {A V C : Type*} (D : TreeDistance A) (v : A)
    (h : V → A) (x : V → Bool → A) (c : C → Fin 3 → A)
    (L : C → Fin 3 → V × Bool) (δ : ℝ) : Prop where
  opposite : ∀ i, 20 ≤ D.d (x i false) (x i true)
  own : ∀ i b, D.d (h i) (x i b) ≤ 10 + δ
  rootLit : ∀ i b, D.d v (x i b) ≤ 11 + δ
  hubs : ∀ i j, i ≠ j → 2 ≤ D.d (h i) (h j)
  clauseUpper : ∀ j k l, k ≠ l →
    D.d (c j k) (x (L j l).1 (L j l).2) ≤ 11 + δ
  clauseLower : ∀ j k l, k ≠ l → 2 ≤ D.d (c j k) (c j l)

def Satisfies {V C : Type*} (L : C → Fin 3 → V × Bool) (f : V → Bool) : Prop :=
  ∀ j, ∃ k, (L j k).2 ≠ f (L j k).1


theorem gap_soundness {A V C : Type*} (D : TreeDistance A) (v : A)
    (h : V → A) (x : V → Bool → A) (c : C → Fin 3 → A)
    (L : C → Fin 3 → V × Bool) (δ : ℝ)
    (δ0 : 0 ≤ δ) (δsmall : δ < 1/12)
    (other : ∀ i : V, ∃ j, i ≠ j)
    (distinct : ∀ j k l, k ≠ l → (L j k).1 ≠ (L j l).1)
    (B : Bounds D v h x c L δ) : ∃ f : V → Bool, Satisfies L f := by sorry

theorem interval_shift (m t e : ℝ) (he : 0 ≤ e)
    (hl : m - e ≤ t) (hu : t ≤ m + e) :
    m ≤ t + e ∧ t + e ≤ m + 2*e := by sorry


abbrev Point (V : Type*) := Option (V × Bool) × ℝ

def center {V : Type*} : Point V := (none, 0)
def ray {V : Type*} (r : V × Bool) (a : ℝ) : Point V := (some r, a)

noncomputable def starDist {V : Type*} (p q : Point V) : ℝ := by
  classical
  exact if p.1 = q.1 then |p.2 - q.2| else p.2 + q.2

def Ivl (m d : ℝ) : Prop := m ≤ d ∧ d ≤ m + 4

def depth {V : Type*} (f : V → Bool) (i : V) (b : Bool) : ℝ :=
  if b = f i then 11 else 9

def hubP {V : Type*} (f : V → Bool) (i : V) : Point V :=
  ray (i, f i) 1

def litP {V : Type*} (f : V → Bool) (i : V) (b : Bool) : Point V :=
  ray (i,b) (depth f i b)

def third (k s : Fin 3) : Fin 3 :=
  if k ≠ 0 ∧ s ≠ 0 then 0 else if k ≠ 1 ∧ s ≠ 1 then 1 else 2

def clauseP {V C : Type*} (L : C → Fin 3 → V × Bool)
    (s : C → Fin 3) (j : C) (k : Fin 3) : Point V :=
  if k = s j then center else ray (L j (third k (s j))) 2

def Included {V C : Type*} (L : C → Fin 3 → V × Bool)
    (j : C) (k : Fin 3) (i : V) (b : Bool) : Prop :=
  ∃ l : Fin 3, l ≠ k ∧ L j l = (i,b)

/-- All distinct-pair categories of the complete matrix, Section 2.
    Diagonal entries are zero by starDist p p = 0. -/
structure WitnessTable {V C : Type*} (L : C → Fin 3 → V × Bool)
    (v : Point V) (h : V → Point V) (x : V → Bool → Point V)
    (c : C → Fin 3 → Point V) : Prop where
  rootDepth : 0 ≤ v.2
  hubDepth : ∀ i, 0 ≤ (h i).2
  literalDepth : ∀ i b, 0 ≤ (x i b).2
  clauseDepth : ∀ j k, 0 ≤ (c j k).2
  root_hub : ∀ i, Ivl 0 (starDist v (h i))
  root_clause : ∀ j k, Ivl 0 (starDist v (c j k))
  root_literal : ∀ i b, Ivl 7 (starDist v (x i b))
  hub_hub : ∀ i j, i ≠ j → Ivl 2 (starDist (h i) (h j))
  hub_own : ∀ i b, Ivl 6 (starDist (h i) (x i b))
  hub_other : ∀ i j b, i ≠ j → Ivl 10 (starDist (h i) (x j b))
  hub_clause : ∀ i j k, Ivl 0 (starDist (h i) (c j k))
  literal_opposite : ∀ i, Ivl 20 (starDist (x i false) (x i true))
  literal_other : ∀ i j b e, i ≠ j → Ivl 18 (starDist (x i b) (x j e))
  clause_included : ∀ j k i b, Included L j k i b →
    Ivl 7 (starDist (c j k) (x i b))
  clause_excluded : ∀ j k i b, ¬ Included L j k i b →
    Ivl 9 (starDist (c j k) (x i b))
  clause_same : ∀ j k l, k ≠ l → Ivl 2 (starDist (c j k) (c j l))
  clause_other : ∀ j j' k l, j ≠ j' → Ivl 0 (starDist (c j k) (c j' l))

theorem starDist_self {V : Type*} (p : Point V) : starDist p p = 0 := by sorry

theorem starDist_comm {V : Type*} (p q : Point V) : starDist p q = starDist q p := by sorry

theorem completeness_table {V C : Type*} (L : C → Fin 3 → V × Bool)
    (distinct : ∀ j k l, k ≠ l → (L j k).1 ≠ (L j l).1)
    (f : V → Bool) (sat : Satisfies L f) :
    ∃ (v : Point V) (h : V → Point V) (x : V → Bool → Point V)
      (c : C → Fin 3 → Point V), WitnessTable L v h x c := by sorry


theorem centered_interval_shift (m t K e : ℝ)
    (hK : 0 ≤ K) (he : 0 ≤ e)
    (hl : m + K/2 - e ≤ t) (hu : t ≤ m + K/2 + e)
    (h3 : e ≤ 3*K/2) :
    m ≤ t + max 0 (e-K/2) ∧ t + max 0 (e-K/2) ≤ m+3*K := by sorry

theorem triangle_violation_lower (a b c x y z K : ℝ)
    (ha : a ≤ x) (hb : y ≤ b+K) (hc : z ≤ c+K)
    (ht : x ≤ y+z) : (a-b-c)/2 ≤ K := by sorry

theorem fourpoint_violation_lower (a b c d e f p q r s t u K : ℝ)
    (ha : a ≤ p) (hb : b ≤ q)
    (hc : r ≤ c+K) (hd : s ≤ d+K)
    (he : t ≤ e+K) (hf : u ≤ f+K)
    (hfour : p+q ≤ max (r+s) (t+u)) :
    (a+b-max (c+d) (e+f))/2 ≤ K := by sorry

end OneSidedChallenge
