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
    (B : Bounds D v h x c L δ) : ∃ f : V → Bool, Satisfies L f := by
  classical
  -- Lemma 2: bounds on all hub depths.
  have hubUpper (i : V) : D.d v (h i) ≤ 1 + 2*δ := by
    have H := D.four v (h i) (x i false) (x i true)
    have H1 : D.d v (x i false) + D.d (h i) (x i true) ≤ 21+2*δ := by
      linarith [B.rootLit i false, B.own i true]
    have H2 : D.d v (x i true) + D.d (h i) (x i false) ≤ 21+2*δ := by
      linarith [B.rootLit i true, B.own i false]
    have H3 := max_le H1 H2
    linarith [B.opposite i]
  have hubLower (i : V) : 1 - 2*δ ≤ D.d v (h i) := by
    obtain ⟨j,hij⟩ := other i
    linarith [D.triangle (h i) v (h j), D.symm (h i) v, B.hubs i j hij, hubUpper j]
  -- Lemma 3: choose the farther literal to be false.
  let f : V → Bool := fun i => if D.d v (x i false) ≤ D.d v (x i true) then true else false
  have fmax (i : V) (b : Bool) : D.d v (x i b) ≤ D.d v (x i (f i)) := by
    cases b <;> dsimp [f] <;> split_ifs <;> linarith
  have falseLower (i : V) : 11 - 3*δ ≤ D.d v (x i (f i)) := by
    have H := D.four v (h i) (x i false) (x i true)
    have H1 : D.d v (x i false) + D.d (h i) (x i true) ≤
        D.d v (x i (f i)) + 10 + δ := by
      linarith [fmax i false, B.own i true]
    have H2 : D.d v (x i true) + D.d (h i) (x i false) ≤
        D.d v (x i (f i)) + 10 + δ := by
      linarith [fmax i true, B.own i false]
    have H3 := max_le H1 H2
    linarith [B.opposite i, hubLower i]
  -- Lemma 4: two false literals of distinct variables must separate.
  have cross (i j : V) (hij : i ≠ j) :
      12-5*δ ≤ D.d (h j) (x i (f i)) := by
    have H := D.four (h i) (h j) v (x i (f i))
    rcases le_max_iff.mp H with H1 | H2
    · linarith [B.hubs i j hij, falseLower i, hubUpper i, D.symm (h i) v]
    · exfalso
      linarith [B.hubs i j hij, falseLower i, B.own i (f i), hubUpper j, D.symm (h j) v]
  have separated (i j : V) (hij : i ≠ j) :
      22-10*δ ≤ D.d (x i (f i)) (x j (f j)) := by
    have H := D.four v (x j (f j)) (h j) (x i (f i))
    rcases le_max_iff.mp H with H1 | H2
    · linarith [falseLower j, cross i j hij, hubUpper j,
        D.symm (x j (f j)) (x i (f i))]
    · exfalso
      linarith [falseLower j, cross i j hij, B.rootLit i (f i),
        B.own j (f j), D.symm (x j (f j)) (h j)]
  refine ⟨f, ?_⟩
  intro j
  by_contra hn
  have hfalse (k : Fin 3) : (L j k).2 = f (L j k).1 := by
    by_contra hk
    exact hn ⟨k,hk⟩
  -- Lemma 5: each clause point is close to v if all literals are false.
  have close (k l u : Fin 3) (hkl : k ≠ l) (hku : k ≠ u) (hlu : l ≠ u) :
      D.d v (c j k) ≤ 12*δ := by
    have sep : 22-10*δ ≤ D.d (x (L j l).1 (L j l).2) (x (L j u).1 (L j u).2) := by
      rw [hfalse l, hfalse u]
      exact separated (L j l).1 (L j u).1 (distinct j l u hlu)
    have H := D.four v (c j k) (x (L j l).1 (L j l).2) (x (L j u).1 (L j u).2)
    have H1 : D.d v (x (L j l).1 (L j l).2) +
        D.d (c j k) (x (L j u).1 (L j u).2) ≤ 22+2*δ := by
      linarith [B.rootLit (L j l).1 (L j l).2, B.clauseUpper j k u hku]
    have H2 : D.d v (x (L j u).1 (L j u).2) +
        D.d (c j k) (x (L j l).1 (L j l).2) ≤ 22+2*δ := by
      linarith [B.rootLit (L j u).1 (L j u).2, B.clauseUpper j k l hkl]
    have H3 := max_le H1 H2
    linarith
  have C0 := close 0 1 2 (by decide) (by decide) (by decide)
  have C1 := close 1 0 2 (by decide) (by decide) (by decide)
  have C2 := B.clauseLower j 0 1 (by decide)
  linarith [D.triangle (c j 0) v (c j 1), D.symm (c j 0) v]


theorem interval_shift (m t e : ℝ) (he : 0 ≤ e)
    (hl : m - e ≤ t) (hu : t ≤ m + e) :
    m ≤ t + e ∧ t + e ≤ m + 2*e := by constructor <;> linarith

end OneSidedChallenge
