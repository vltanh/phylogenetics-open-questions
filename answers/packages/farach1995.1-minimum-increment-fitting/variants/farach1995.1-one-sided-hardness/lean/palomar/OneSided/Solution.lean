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

theorem starDist_self {V : Type*} (p : Point V) : starDist p p = 0 := by
  classical
  simp [starDist]

theorem starDist_comm {V : Type*} (p q : Point V) : starDist p q = starDist q p := by
  classical
  by_cases hp : p.1 = q.1
  · simp only [starDist, if_pos hp, if_pos hp.symm]
    exact abs_sub_comm _ _
  · have hq : q.1 ≠ p.1 := Ne.symm hp
    simp [starDist, hp, hq, add_comm]

private theorem center_ray {V : Type*} (r : V × Bool) (a : ℝ) :
    starDist center (ray r a) = a := by
  classical
  simp [starDist, center, ray]

private theorem ray_center {V : Type*} (r : V × Bool) (a : ℝ) :
    starDist (ray r a) center = a := by
  rw [starDist_comm, center_ray]

private theorem ray_same {V : Type*} (r : V × Bool) (a b : ℝ) :
    starDist (ray r a) (ray r b) = |a-b| := by
  classical
  simp [starDist, ray]

private theorem ray_ne {V : Type*} {r s : V × Bool} (a b : ℝ) (hr : r ≠ s) :
    starDist (ray r a) (ray s b) = a+b := by
  classical
  simp [starDist, ray, hr]

private theorem star_bounds {V : Type*} (p q : Point V)
    (hp : 0 ≤ p.2) (hq : 0 ≤ q.2) :
    0 ≤ starDist p q ∧ starDist p q ≤ p.2+q.2 := by
  classical
  unfold starDist
  split_ifs
  · exact ⟨abs_nonneg _, abs_le.mpr ⟨by linarith, by linarith⟩⟩
  · constructor <;> linarith

private theorem depth_cases {V : Type*} (f : V → Bool) (i : V) (b : Bool) :
    depth f i b = 9 ∨ depth f i b = 11 := by
  unfold depth
  split_ifs <;> norm_num

private theorem third_facts : ∀ k s : Fin 3, k ≠ s →
    third k s ≠ k ∧ third k s ≠ s := by decide

private theorem third_other : ∀ k s l : Fin 3, k ≠ s → l ≠ k →
    l = s ∨ l = third k s := by decide

private theorem third_inj : ∀ k l s : Fin 3, k ≠ l → k ≠ s → l ≠ s →
    third k s ≠ third l s := by decide


theorem completeness_table {V C : Type*} (L : C → Fin 3 → V × Bool)
    (distinct : ∀ j k l, k ≠ l → (L j k).1 ≠ (L j l).1)
    (f : V → Bool) (sat : Satisfies L f) :
    ∃ (v : Point V) (h : V → Point V) (x : V → Bool → Point V)
      (c : C → Fin 3 → Point V), WitnessTable L v h x c := by
  classical
  unfold Satisfies at sat
  choose s hs using sat
  have cHeight (j : C) (k : Fin 3) :
      0 ≤ (clauseP L s j k).2 ∧ (clauseP L s j k).2 ≤ 2 := by
    by_cases hk : k = s j <;> norm_num [clauseP, hk, center, ray]
  refine ⟨center, hubP f, litP f, clauseP L s, ?_⟩
  constructor
  · norm_num [center]
  · intro i
    norm_num [hubP, ray]
  · intro i b
    rcases depth_cases f i b with H | H <;> norm_num [litP, ray, H]
  · intro j k
    exact (cHeight j k).1
  -- Root rows of the table.
  · intro i
    norm_num [hubP, center_ray, Ivl]
  · intro j k
    by_cases hk : k = s j <;>
      norm_num [clauseP, hk, starDist_self, center_ray, Ivl]
  · intro i b
    rcases depth_cases f i b with H | H <;>
      norm_num [litP, center_ray, H, Ivl]
  -- Hub rows.
  · intro i j hij
    have hn : (i, f i) ≠ (j, f j) :=
      fun e => hij (congrArg Prod.fst e)
    norm_num [hubP, ray_ne, hn, Ivl]
  · intro i b
    by_cases hb : b = f i
    · subst b
      norm_num [hubP, litP, depth, ray_same, Ivl]
    · have hn : (i, f i) ≠ (i,b) :=
        fun e => hb (congrArg Prod.snd e).symm
      norm_num [hubP, litP, depth, hb, ray_ne, hn, Ivl]
  · intro i j b hij
    have hn : (i, f i) ≠ (j,b) :=
      fun e => hij (congrArg Prod.fst e)
    rcases depth_cases f j b with H | H <;>
      norm_num [hubP, litP, H, ray_ne, hn, Ivl]
  · intro i j k
    have H := star_bounds (hubP f i) (clauseP L s j k)
      (by norm_num [hubP, ray]) (cHeight j k).1
    have H1 : (hubP f i).2 = 1 := rfl
    unfold Ivl
    exact ⟨H.1, by linarith [H.2, H1, (cHeight j k).2]⟩
  -- Literal rows.
  · intro i
    have hn : (i,false) ≠ (i,true) := by simp
    cases hfi : f i <;> norm_num [litP, depth, hfi, ray_ne, hn, Ivl]
  · intro i j b e hij
    have hn : (i,b) ≠ (j,e) := fun H => hij (congrArg Prod.fst H)
    rcases depth_cases f i b with H | H <;>
      rcases depth_cases f j e with H' | H' <;>
      norm_num [litP, H, H', ray_ne, hn, Ivl]
  -- Included literal: either same ray, or selected true literal on a different ray.
  · intro j k i b inc
    obtain ⟨l,hl,hL⟩ := inc
    by_cases hk : k = s j
    · rcases depth_cases f i b with H | H <;>
        norm_num [clauseP, hk, litP, center_ray, H, Ivl]
    · by_cases hr : L j (third k (s j)) = (i,b)
      · rcases depth_cases f i b with H | H <;>
          norm_num [clauseP, hk, litP, hr, ray_same, H, Ivl]
      · have hl' : l = s j := by
          rcases third_other k (s j) l hk hl with H | H
          · exact H
          · exfalso
            apply hr
            simpa [H] using hL
        have he : L j (s j) = (i,b) := by simpa [hl'] using hL
        have hb : b ≠ f i := by simpa [he] using hs j
        norm_num [clauseP, hk, litP, ray_ne, hr, depth, hb, Ivl]
  -- Excluded literal cannot be on the ray of a noncentral clause point.
  · intro j k i b hnot
    by_cases hk : k = s j
    · rcases depth_cases f i b with H | H <;>
        norm_num [clauseP, hk, litP, center_ray, H, Ivl]
    · have hr : L j (third k (s j)) ≠ (i,b) := by
        intro he
        exact hnot ⟨third k (s j), (third_facts k (s j) hk).1, he⟩
      rcases depth_cases f i b with H | H <;>
        norm_num [clauseP, hk, litP, ray_ne, hr, H, Ivl]
  -- The two noncentral positions of a clause occupy distinct literal rays.
  · intro j k l hkl
    by_cases hk : k = s j
    · have hl : l ≠ s j := fun H => hkl (hk.trans H.symm)
      norm_num [clauseP, hk, hl, center_ray, Ivl]
    · by_cases hl : l = s j
      · norm_num [clauseP, hk, hl, ray_center, Ivl]
      · have ht := third_inj k l (s j) hkl hk hl
        have hr : L j (third k (s j)) ≠ L j (third l (s j)) :=
          fun H => distinct j _ _ ht (congrArg Prod.fst H)
        norm_num [clauseP, hk, hl, ray_ne, hr, Ivl]
  · intro j j' k l _
    have H := star_bounds (clauseP L s j k) (clauseP L s j' l)
      (cHeight j k).1 (cHeight j' l).1
    unfold Ivl
    exact ⟨H.1, by linarith [H.2, (cHeight j k).2, (cHeight j' l).2]⟩



theorem centered_interval_shift (m t K e : ℝ)
    (hK : 0 ≤ K) (he : 0 ≤ e)
    (hl : m + K/2 - e ≤ t) (hu : t ≤ m + K/2 + e)
    (h3 : e ≤ 3*K/2) :
    m ≤ t + max 0 (e-K/2) ∧ t + max 0 (e-K/2) ≤ m+3*K := by
  by_cases h : e-K/2 ≤ 0
  · rw [max_eq_left h]
    constructor <;> linarith
  · have h' : 0 ≤ e-K/2 := le_of_lt (lt_of_not_ge h)
    rw [max_eq_right h']
    constructor <;> linarith

theorem triangle_violation_lower (a b c x y z K : ℝ)
    (ha : a ≤ x) (hb : y ≤ b+K) (hc : z ≤ c+K)
    (ht : x ≤ y+z) : (a-b-c)/2 ≤ K := by linarith

theorem fourpoint_violation_lower (a b c d e f p q r s t u K : ℝ)
    (ha : a ≤ p) (hb : b ≤ q)
    (hc : r ≤ c+K) (hd : s ≤ d+K)
    (he : t ≤ e+K) (hf : u ≤ f+K)
    (hfour : p+q ≤ max (r+s) (t+u)) :
    (a+b-max (c+d) (e+f))/2 ≤ K := by
  rcases le_max_iff.mp hfour with h | h
  · have hmax := le_max_left (c+d) (e+f)
    linarith
  · have hmax := le_max_right (c+d) (e+f)
    linarith

end OneSidedChallenge
