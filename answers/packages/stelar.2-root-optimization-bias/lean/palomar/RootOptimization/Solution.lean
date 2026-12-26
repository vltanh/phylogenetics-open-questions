import Mathlib

-- BEGIN SHARED DEFINITIONS
set_option autoImplicit false

noncomputable section

namespace RootOptimization

/-- A literal rooted, ordered binary tree; score is insensitive to child order. -/
inductive Tree (α : Type*) where
  | leaf : α → Tree α
  | fork : Tree α → Tree α → Tree α
  deriving DecidableEq, Repr

namespace Tree

def map {α β : Type*} (f : α → β) : Tree α → Tree β
  | .leaf x => .leaf (f x)
  | .fork l r => .fork (map f l) (map f r)

def leaves {α : Type*} : Tree α → List α
  | .leaf x => [x]
  | .fork l r => leaves l ++ leaves r

def contains {α : Type*} [DecidableEq α] : Tree α → α → Bool
  | .leaf a, x => decide (a = x)
  | .fork l r, x => contains l x || contains r x

/-- The pair x,y has a more recent ancestor than either has with z. -/
def displays {α : Type*} [DecidableEq α] : Tree α → α → α → α → Bool
  | .leaf _, _, _, _ => false
  | .fork l r, x, y, z =>
      (contains l x && contains l y && contains r z) ||
      (contains r x && contains r y && contains l z) ||
      displays l x y z || displays r x y z

/-- Root on each edge reached by walking into `inside`, with `outside` attached. -/
def edgeRoots {α : Type*} : Tree α → Tree α → List (Tree α)
  | .leaf a, outside => [.fork (.leaf a) outside]
  | .fork l r, outside =>
      .fork (.fork l r) outside ::
        (edgeRoots l (.fork r outside) ++ edgeRoots r (.fork l outside))

/-- Both walks cover every edge of the underlying unrooted binary tree.
The original root edge occurs twice, harmlessly. -/
def allRoots {α : Type*} : Tree α → List (Tree α)
  | .leaf a => [.leaf a]
  | .fork l r => edgeRoots l r ++ edgeRoots r l

end Tree

/-- Twice the ordinary number of agreeing resolved triplets. -/
def score2 {α : Type*} [Fintype α] [DecidableEq α] (S G : Tree α) : ℕ :=
  ∑ x : α, ∑ y : α, ∑ z : α,
    if x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
        S.displays x y z = true ∧ G.displays x y z = true then 1 else 0

def listMax : List ℕ → ℕ
  | [] => 0
  | x :: xs => max x (listMax xs)

def optimizedScore2 {α : Type*} [Fintype α] [DecidableEq α]
    (S G : Tree α) : ℕ :=
  listMax (G.allRoots.map (score2 S))

def quartetOrder (q : Fin 3) : Fin 4 × Fin 4 × Fin 4 × Fin 4 :=
  if q = 0 then (0, 1, 2, 3)
  else if q = 1 then (0, 2, 1, 3)
  else (0, 3, 1, 2)

/-- r=0 is the central root, r=1,...,4 the four pendant roots. -/
def quartet (q : Fin 3) (r : Fin 5) : Tree (Fin 4) :=
  let (a,b,c,d) := quartetOrder q
  if r = 0 then .fork (.fork (.leaf a) (.leaf b)) (.fork (.leaf c) (.leaf d))
  else if r = 1 then .fork (.leaf a) (.fork (.leaf b) (.fork (.leaf c) (.leaf d)))
  else if r = 2 then .fork (.leaf b) (.fork (.leaf a) (.fork (.leaf c) (.leaf d)))
  else if r = 3 then .fork (.leaf c) (.fork (.leaf d) (.fork (.leaf a) (.leaf b)))
  else .fork (.leaf d) (.fork (.leaf c) (.fork (.leaf a) (.leaf b)))

def triple (i : Fin 4) : Fin 4 × Fin 4 × Fin 4 :=
  if i = 0 then (0, 1, 2)
  else if i = 1 then (0, 1, 3)
  else if i = 2 then (0, 2, 3)
  else (1, 2, 3)

def agreement (S G : Tree (Fin 4)) (i : Fin 4) : ℕ :=
  let (x,y,z) := triple i
  (if S.displays x y z && G.displays x y z then 1 else 0) +
  (if S.displays x z y && G.displays x z y then 1 else 0) +
  (if S.displays y z x && G.displays y z x then 1 else 0)

def quartetScore (S G : Tree (Fin 4)) : ℕ := ∑ i : Fin 4, agreement S G i

def best (q : Fin 3) (r : Fin 5) (g : Fin 3) : ℕ :=
  listMax (List.ofFn fun j : Fin 5 => quartetScore (quartet q r) (quartet g j))

/-- Macrotriples containing taxon 0 have a copies; the other triple has one. -/
def weightedScore (a : ℕ) (S G : Tree (Fin 4)) : ℕ :=
  ∑ i : Fin 4, (if i = 3 then 1 else a) * agreement S G i

def weightedBest (a : ℕ) (r : Fin 5) (g : Fin 3) : ℕ :=
  listMax (List.ofFn fun j : Fin 5 => weightedScore a (quartet 0 r) (quartet g j))

def expected (p : Fin 3 → ℝ) (q : Fin 3) (r : Fin 5) : ℝ :=
  ∑ g : Fin 3, p g * best q r g

def IsProbability (p : Fin 3 → ℝ) : Prop :=
  (∀ g, 0 ≤ p g) ∧ ∑ g : Fin 3, p g = 1

def IsModal (p : Fin 3 → ℝ) (q : Fin 3) : Prop := ∀ g, p g ≤ p q

def IsMaximizer (p : Fin 3 → ℝ) (q : Fin 3) (r : Fin 5) : Prop :=
  ∀ g s, expected p g s ≤ expected p q r

def sampleScore (xs : List (Fin 3)) (q : Fin 3) (r : Fin 5) : ℕ :=
  (xs.map (best q r)).sum

def SampleMaximizer (xs : List (Fin 3)) (q : Fin 3) (r : Fin 5) : Prop :=
  ∀ g s, sampleScore xs g s ≤ sampleScore xs q r
instance (xs : List (Fin 3)) (q : Fin 3) (r : Fin 5) :
    Decidable (SampleMaximizer xs q r) :=
  inferInstanceAs (Decidable (∀ (g : Fin 3) (s : Fin 5),
    sampleScore xs g s ≤ sampleScore xs q r))


def count (xs : List (Fin 3)) (q : Fin 3) : ℕ :=
  (xs.filter (fun x => decide (x = q))).length

/-- Finite independent categorical law, with exactly m loci. -/
def law {m : ℕ} (p : Fin 3 → ℝ) (xs : Fin m → Fin 3) : ℝ :=
  ∏ i : Fin m, p (xs i)

def eventMass {m : ℕ} (p : Fin 3 → ℝ) (E : (Fin m → Fin 3) → Prop)
    [DecidablePred E] : ℝ := ∑ xs : Fin m → Fin 3, if E xs then law p xs else 0

/-- Survival probability z of both internal populations in the balanced quartet. -/
def mscLaw (z : ℝ) (g : Fin 3) : ℝ :=
  if g = 0 then 1 - 2 * z / 3 else z / 3

/-- The six equally likely first pairs give each of the three splits twice. -/
def ancestralSplit (j : Fin 6) : Fin 3 :=
  if j = 0 ∨ j = 1 then 0 else if j = 2 ∨ j = 3 then 1 else 2

/-- Explicit finite reduction of the balanced quartet MSC: two branch survivals,
followed, only if both survive, by the first root-population pair. -/
def fromEpochs (u v : ℝ) (g : Fin 3) : ℝ :=
  ∑ b : Bool, ∑ c : Bool, ∑ j : Fin 6,
    (if b then u else 1 - u) * (if c then v else 1 - v) / 6 *
      (if (if b && c then ancestralSplit j else 0) = g then 1 else 0)

end RootOptimization

set_option autoImplicit false

noncomputable section

namespace RootOptimization

abbrev Forest := List (Tree (Fin 5))
abbrev RootLaw := List (Tree (Fin 5) × ℚ)

/-- Every merger involving the first lineage, with every other lineage retained. -/
def pairWith (a : Tree (Fin 5)) : Forest → List Forest
  | [] => []
  | b :: bs => (Tree.fork a b :: bs) :: (pairWith a bs).map (fun fs => b :: fs)

/-- All unordered lineage pairs, each exactly once. -/
def pairMerges : Forest → List Forest
  | [] => []
  | a :: fs => pairWith a fs ++ (pairMerges fs).map (fun gs => a :: gs)

/-- Root-population Kingman genealogy: choose an unordered pair uniformly,
merge it, and repeat. Five steps suffice for the five initial lineages. -/
def rootLaw : ℕ → Forest → RootLaw
  | _, [] => []
  | _, [t] => [(t, 1)]
  | 0, _ => []
  | k + 1, a :: b :: fs =>
      let next := pairMerges (a :: b :: fs)
      next.flatMap fun gs =>
        (rootLaw k gs).map fun z => (z.1, z.2 / (next.length : ℚ))

def fiveTruth : Tree (Fin 5) :=
  .fork (.fork (.fork (.leaf 0) (.leaf 1)) (.leaf 2))
    (.fork (.leaf 3) (.leaf 4))

def fiveCompetitor : Tree (Fin 5) :=
  .fork (.leaf 0) (.fork (.leaf 1) (.fork (.leaf 2) (.fork (.leaf 3) (.leaf 4))))

/-- The two possible ABC states after ab has already coalesced, followed by
the seven states after it has not: 0,1,2 mergers on the ABC branch. -/
def leftForest (i : Fin 9) : Forest :=
  if i = 0 then [.fork (.leaf 0) (.leaf 1), .leaf 2]
  else if i = 1 then [.fork (.fork (.leaf 0) (.leaf 1)) (.leaf 2)]
  else if i = 2 then [.leaf 0, .leaf 1, .leaf 2]
  else if i = 3 then [.fork (.leaf 0) (.leaf 1), .leaf 2]
  else if i = 4 then [.fork (.fork (.leaf 0) (.leaf 1)) (.leaf 2)]
  else if i = 5 then [.fork (.leaf 0) (.leaf 2), .leaf 1]
  else if i = 6 then [.fork (.fork (.leaf 0) (.leaf 2)) (.leaf 1)]
  else if i = 7 then [.fork (.leaf 1) (.leaf 2), .leaf 0]
  else [.fork (.fork (.leaf 1) (.leaf 2)) (.leaf 0)]

def rightForest (j : Fin 2) : Forest :=
  if j = 0 then [.leaf 3, .leaf 4] else [.fork (.leaf 3) (.leaf 4)]

/-- u is ab-stem survival, x is ABC-branch survival. -/
def leftWeight (u x : ℝ) (i : Fin 9) : ℝ :=
  if i = 0 then (1 - u) * x
  else if i = 1 then (1 - u) * (1 - x)
  else if i = 2 then u * x ^ 3
  else if i = 3 ∨ i = 5 ∨ i = 7 then u * (x - x ^ 3) / 2
  else u * (2 - 3 * x + x ^ 3) / 6

def rightWeight (y : ℝ) (j : Fin 2) : ℝ := if j = 0 then y else 1 - y

def rootMass (i : Fin 9) (j : Fin 2) : ℚ :=
  ((rootLaw 5 (leftForest i ++ rightForest j)).map Prod.snd).sum

def rootExpectation (S : Tree (Fin 5)) (i : Fin 9) (j : Fin 2) : ℚ :=
  ((rootLaw 5 (leftForest i ++ rightForest j)).map
    (fun z => z.2 * (optimizedScore2 S z.1 : ℚ) / 2)).sum

def rootGap (i : Fin 9) (j : Fin 2) : ℚ :=
  rootExpectation fiveCompetitor i j - rootExpectation fiveTruth i j

def rootGapTable (i : Fin 9) (j : Fin 2) : ℚ :=
  if i = 0 ∨ i = 3 then (if j = 0 then 8 / 3 else 0)
  else if i = 1 ∨ i = 4 then 0
  else if i = 2 then (if j = 0 then 34 / 15 else -(2 / 3))
  else if i = 5 then (if j = 0 then 5 / 3 else -1)
  else if i = 7 then (if j = 0 then 1 else -1)
  else -1

def fiveExpected (u x y : ℝ) (S : Tree (Fin 5)) : ℝ :=
  ∑ i : Fin 9, ∑ j : Fin 2,
    leftWeight u x i * rightWeight y j * (rootExpectation S i j : ℝ)

end RootOptimization
-- END SHARED DEFINITIONS

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RootOptimization

/-- Direct evaluation on literal trees; no score table is an input assumption. -/
theorem best_table (q : Fin 3) (r : Fin 5) (g : Fin 3) :
    best q r g = if q = g then 4 else if r = 0 then 1 else 3 := by
  revert q r g
  decide

/-- Recursive edge-root enumeration gives exactly the same optimum. -/
theorem raw_best_table (q : Fin 3) (r : Fin 5) (g : Fin 3) :
    optimizedScore2 (quartet q r) (quartet g 0) = 2 * best q r g := by
  revert q r g
  decide

theorem quartet_leaves (q : Fin 3) (r : Fin 5) :
    (quartet q r).leaves.toFinset = Finset.univ ∧
      (quartet q r).leaves.Nodup := by
  revert q r
  decide

theorem quartet_score2 (q g : Fin 3) (r s : Fin 5) :
    score2 (quartet q r) (quartet g s) =
      2 * quartetScore (quartet q r) (quartet g s) := by
  revert q g r s
  decide

theorem best_le_four (q g : Fin 3) (r : Fin 5) : best q r g ≤ 4 := by
  rw [best_table]
  split_ifs <;> omega

theorem best_balanced (q g : Fin 3) : best q 0 g = 1 + 3 * if g = q then 1 else 0 := by
  rw [best_table]
  by_cases h : q = g
  · subst g; simp
  · simp [h, Ne.symm h]

theorem best_pendant (q g : Fin 3) (r : Fin 5) (hr : r ≠ 0) :
    best q r g = 3 + if g = q then 1 else 0 := by
  rw [best_table]
  by_cases h : q = g
  · subst g; simp
  · simp [h, Ne.symm h, hr]

/-- The expanded-block quartet formulas are derived from the same literal trees. -/
theorem weighted_balanced (a : ℕ) (ha : 1 ≤ a) (g : Fin 3) :
    weightedBest a 0 g = if g = 0 then 3 * a + 1 else a := by
  fin_cases g <;>
    simp [weightedBest, weightedScore, agreement, quartet, quartetOrder, triple,
      Tree.displays, Tree.contains, listMax, Fin.sum_univ_succ, List.ofFn_succ] <;> omega

theorem weighted_pendant (a : ℕ) (ha : 1 ≤ a) (g : Fin 3) :
    weightedBest a 1 g = if g = 0 then 3 * a + 1 else 3 * a := by
  fin_cases g <;>
    simp [weightedBest, weightedScore, agreement, quartet, quartetOrder, triple,
      Tree.displays, Tree.contains, listMax, Fin.sum_univ_succ, List.ofFn_succ] <;> omega

theorem weighted_gap (a : ℕ) (ha : 1 ≤ a) (g : Fin 3) :
    weightedBest a 1 g = weightedBest a 0 g + (if g = 0 then 0 else 2 * a) := by
  rw [weighted_balanced a ha, weighted_pendant a ha]
  split_ifs <;> omega

end RootOptimization

set_option autoImplicit false

namespace RootOptimization

theorem probability_le_one (p : Fin 3 → ℝ) (hp : IsProbability p) (q : Fin 3) :
    p q ≤ 1 := by
  calc
    p q ≤ ∑ g : Fin 3, p g :=
      Finset.single_le_sum (fun g _ => hp.1 g) (Finset.mem_univ q)
    _ = 1 := hp.2

theorem expected_balanced (p : Fin 3 → ℝ) (hp : ∑ g : Fin 3, p g = 1)
    (q : Fin 3) : expected p q 0 = 1 + 3 * p q := by
  have h : p 0 + p 1 + p 2 = 1 := by
    simpa [Fin.sum_univ_succ, add_assoc] using hp
  fin_cases q <;>
    simp [expected, best_table, Fin.sum_univ_succ] <;> linarith

theorem expected_pendant (p : Fin 3 → ℝ) (hp : ∑ g : Fin 3, p g = 1)
    (q : Fin 3) (r : Fin 5) (hr : r ≠ 0) : expected p q r = 3 + p q := by
  have h : p 0 + p 1 + p 2 = 1 := by
    simpa [Fin.sum_univ_succ, add_assoc] using hp
  fin_cases q <;>
    simp [expected, best_table, hr, Fin.sum_univ_succ] <;> linarith

theorem expected_bound (p : Fin 3 → ℝ) (hp : IsProbability p)
    (q : Fin 3) (r : Fin 5) : expected p q r ≤ 3 + p q := by
  by_cases hr : r = 0
  · subst r
    rw [expected_balanced p hp.2 q]
    have h := probability_le_one p hp q
    linarith
  · rw [expected_pendant p hp.2 q r hr]

theorem expected_root_gap (p : Fin 3 → ℝ) (hp : ∑ g : Fin 3, p g = 1)
    (q : Fin 3) : expected p q 1 - expected p q 0 = 2 * (1 - p q) := by
  rw [expected_balanced p hp q, expected_pendant p hp q 1 (by decide)]
  ring

theorem maximizer_iff (p : Fin 3 → ℝ) (hp : IsProbability p)
    (q : Fin 3) (r : Fin 5) :
    IsMaximizer p q r ↔ IsModal p q ∧ (r ≠ 0 ∨ p q = 1) := by
  constructor
  · intro hm
    have hb := expected_bound p hp q r
    have hmodal : IsModal p q := by
      intro g
      have h := hm g 1
      rw [expected_pendant p hp.2 g 1 (by decide)] at h
      linarith
    refine ⟨hmodal, ?_⟩
    by_cases hr : r = 0
    · subst r
      right
      have h := hm q 1
      rw [expected_balanced p hp.2 q,
        expected_pendant p hp.2 q 1 (by decide)] at h
      have hle := probability_le_one p hp q
      linarith
    · exact Or.inl hr
  · rintro ⟨hmodal, hr | hq⟩
    · intro g s
      rw [expected_pendant p hp.2 q r hr]
      have h := expected_bound p hp g s
      have hm := hmodal g
      linarith
    · intro g s
      have h := expected_bound p hp g s
      have hm := hmodal g
      by_cases hr : r = 0
      · subst r
        rw [expected_balanced p hp.2 q]
        linarith
      · rw [expected_pendant p hp.2 q r hr]
        linarith

theorem nondegenerate_maximizer_iff (p : Fin 3 → ℝ) (hp : IsProbability p)
    (hnd : ∀ g, p g < 1) (q : Fin 3) (r : Fin 5) :
    IsMaximizer p q r ↔ IsModal p q ∧ r ≠ 0 := by
  rw [maximizer_iff p hp q r]
  have hne : p q ≠ 1 := ne_of_lt (hnd q)
  simp [hne]

end RootOptimization

set_option autoImplicit false

namespace RootOptimization

theorem count_cons (x : Fin 3) (xs : List (Fin 3)) (q : Fin 3) :
    count (x :: xs) q = count xs q + if x = q then 1 else 0 := by
  by_cases h : x = q <;> simp [count, h, Nat.add_comm]

theorem count_le_length (xs : List (Fin 3)) (q : Fin 3) :
    count xs q ≤ xs.length := by
  induction xs with
  | nil => simp [count]
  | cons x xs ih =>
      rw [count_cons]
      simp only [List.length_cons]
      split_ifs <;> omega

theorem count_eq_length_iff (xs : List (Fin 3)) (q : Fin 3) :
    count xs q = xs.length ↔ ∀ x ∈ xs, x = q := by
  induction xs with
  | nil => simp [count]
  | cons x xs ih =>
      rw [count_cons]
      by_cases h : x = q
      · simp [h, ih]
      · have hle := count_le_length xs q
        simp only [h, if_false, Nat.add_zero, List.length_cons]
        constructor
        · intro he
          omega
        · intro hall
          exact (h (hall x (by simp))).elim

theorem sample_balanced (xs : List (Fin 3)) (q : Fin 3) :
    sampleScore xs q 0 = xs.length + 3 * count xs q := by
  induction xs with
  | nil => simp [sampleScore, count]
  | cons x xs ih =>
      change best q 0 x + sampleScore xs q 0 = _
      rw [ih, count_cons, best_balanced]
      simp only [List.length_cons]
      split_ifs <;> omega

theorem sample_pendant (xs : List (Fin 3)) (q : Fin 3) (r : Fin 5)
    (hr : r ≠ 0) : sampleScore xs q r = 3 * xs.length + count xs q := by
  induction xs with
  | nil => simp [sampleScore, count]
  | cons x xs ih =>
      change best q r x + sampleScore xs q r = _
      rw [ih, count_cons, best_pendant q x r hr]
      simp only [List.length_cons]
      split_ifs <;> omega

theorem sample_root_gap (xs : List (Fin 3)) (q : Fin 3) :
    sampleScore xs q 1 = sampleScore xs q 0 + 2 * (xs.length - count xs q) := by
  rw [sample_balanced, sample_pendant xs q 1 (by decide)]
  have h := count_le_length xs q
  omega

theorem sample_score_bound (xs : List (Fin 3)) (q : Fin 3) (r : Fin 5) :
    sampleScore xs q r ≤ 4 * xs.length := by
  induction xs with
  | nil => simp [sampleScore]
  | cons x xs ih =>
      change best q r x + sampleScore xs q r ≤ _
      have h := best_le_four q x r
      simp only [List.length_cons]
      omega

theorem sample_balanced_max_iff (xs : List (Fin 3)) (q : Fin 3) :
    SampleMaximizer xs q 0 ↔ ∀ x ∈ xs, x = q := by
  constructor
  · intro hm
    apply (count_eq_length_iff xs q).mp
    have h := hm q 1
    rw [sample_balanced, sample_pendant xs q 1 (by decide)] at h
    have hle := count_le_length xs q
    omega
  · intro hall g s
    have hc := (count_eq_length_iff xs q).mpr hall
    rw [sample_balanced, hc]
    have h := sample_score_bound xs g s
    omega

theorem ofFn_balanced_max_iff {m : ℕ} (xs : Fin m → Fin 3) (q : Fin 3) :
    SampleMaximizer (List.ofFn xs) q 0 ↔ xs = (fun _ => q) := by
  rw [sample_balanced_max_iff]
  constructor
  · intro hall
    funext i
    exact hall (xs i) (List.mem_ofFn.mpr ⟨i, rfl⟩)
  · rintro rfl x hx
    obtain ⟨i, hi⟩ := List.mem_ofFn.mp hx
    exact hi.symm

theorem law_nonnegative {m : ℕ} (p : Fin 3 → ℝ) (hp : IsProbability p)
    (xs : Fin m → Fin 3) : 0 ≤ law p xs := by
  exact Finset.prod_nonneg (fun i _ => hp.1 (xs i))

theorem law_normalized (p : Fin 3 → ℝ) (hp : IsProbability p) (m : ℕ) :
    ∑ xs : Fin m → Fin 3, law p xs = 1 := by
  simpa [law, hp.2] using (Fintype.sum_pow p m).symm

theorem balanced_success_mass (p : Fin 3 → ℝ) (q : Fin 3) (m : ℕ) :
    eventMass p (fun xs : Fin m → Fin 3 =>
      SampleMaximizer (List.ofFn xs) q 0) = (p q) ^ m := by
  classical
  unfold eventMass
  simp_rw [ofFn_balanced_max_iff]
  rw [Finset.sum_eq_single (fun _ : Fin m => q)]
  · simp [law]
  · intro xs _ hne
    simp [hne]
  · simp

theorem balanced_success_tends_zero (p : Fin 3 → ℝ) (hp : IsProbability p)
    (q : Fin 3) (hq : p q < 1) :
    Filter.Tendsto (fun m : ℕ => eventMass p (fun xs : Fin m → Fin 3 =>
      SampleMaximizer (List.ofFn xs) q 0)) Filter.atTop (nhds 0) := by
  simp_rw [balanced_success_mass]
  exact tendsto_pow_atTop_nhds_zero_of_lt_one (hp.1 q) hq

end RootOptimization

set_option autoImplicit false

namespace RootOptimization

theorem epochs_give_msc (u v : ℝ) (g : Fin 3) : fromEpochs u v g = mscLaw (u * v) g := by
  fin_cases g <;>
    simp [fromEpochs, mscLaw, ancestralSplit, Fin.sum_univ_succ,
      Fintype.sum_bool] <;> ring

theorem msc_probability (z : ℝ) (hz : 0 ≤ z) (hz1 : z ≤ 1) :
    IsProbability (mscLaw z) := by
  constructor
  · intro g
    fin_cases g <;> simp [mscLaw] <;> linarith
  · simp [mscLaw, Fin.sum_univ_succ]
    ring

theorem msc_root_gap (z : ℝ) :
    expected (mscLaw z) 0 1 - expected (mscLaw z) 0 0 = 4 * z / 3 := by
  have hn : ∑ g : Fin 3, mscLaw z g = 1 := by
    simp [mscLaw, Fin.sum_univ_succ]
    ring
  rw [expected_root_gap _ hn]
  simp [mscLaw]
  ring

theorem msc_balanced_loses (z : ℝ) (hz : 0 < z) :
    expected (mscLaw z) 0 0 < expected (mscLaw z) 0 1 := by
  have h := msc_root_gap z
  linarith

theorem msc_success_mass (z : ℝ) (m : ℕ) :
    eventMass (mscLaw z) (fun xs : Fin m → Fin 3 =>
      SampleMaximizer (List.ofFn xs) 0 0) = (1 - 2 * z / 3) ^ m := by
  simpa [mscLaw] using balanced_success_mass (mscLaw z) 0 m

theorem msc_success_tends_zero (z : ℝ) (hz : 0 < z) (hz1 : z ≤ 1) :
    Filter.Tendsto (fun m : ℕ => eventMass (mscLaw z) (fun xs : Fin m → Fin 3 =>
      SampleMaximizer (List.ofFn xs) 0 0)) Filter.atTop (nhds 0) := by
  apply balanced_success_tends_zero (mscLaw z) (msc_probability z hz.le hz1) 0
  simp [mscLaw]
  linarith

theorem finite_lengths_give_positive_survival (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 < Real.exp (-(x + y)) ∧ Real.exp (-(x + y)) ≤ 1 := by
  constructor
  · exact Real.exp_pos _
  · apply Real.exp_le_one_iff.mpr
    linarith

end RootOptimization

set_option autoImplicit false

namespace RootOptimization

/-! Exact weighted-quartet and contamination algebra.  These statements do not
assert that an arbitrary larger gene tree has the weighted quartet score: that
tree-substitution bridge is a separate, explicitly recorded open proof task. -/

theorem expected_weighted_gap (p : Fin 3 → ℝ)
    (hsum : ∑ g : Fin 3, p g = 1) (a : ℕ) (ha : 1 ≤ a) :
    (∑ g : Fin 3, p g * (weightedBest a 1 g : ℝ)) -
      (∑ g : Fin 3, p g * (weightedBest a 0 g : ℝ)) =
        2 * (a : ℝ) * (1 - p 0) := by
  norm_num [Fin.sum_univ_succ, weighted_pendant a ha,
    weighted_balanced a ha] at hsum ⊢
  have hmul := congrArg (fun z : ℝ => 2 * (a : ℝ) * z) hsum
  nlinarith [hmul]

theorem weighted_msc_gap (p : Fin 3 → ℝ)
    (hsum : ∑ g : Fin 3, p g = 1) (a : ℕ) (ha : 1 ≤ a)
    (x y : ℝ) (hzero : p 0 = 1 - (2 / 3) * x * y) :
    (∑ g : Fin 3, p g * (weightedBest a 1 g : ℝ)) -
      (∑ g : Fin 3, p g * (weightedBest a 0 g : ℝ)) =
        (4 / 3) * (a : ℝ) * x * y := by
  rw [expected_weighted_gap p hsum a ha, hzero]
  ring

/-- A finite mixture estimate; `bad` is the mean score difference on the
exceptional part, not an assertion about a tree algorithm. -/
theorem mixture_advantage {a M eps bad : ℝ}
    (ha : 0 < a) (hM : 0 ≤ M) (heps : 0 ≤ eps)
    (hsmall : eps ≤ a / (2 * (3 * M + a))) (hbad : -M ≤ bad) :
    a / 6 ≤ (1 - eps) * (a / 3) + eps * bad := by
  have hden : 0 < 2 * (3 * M + a) := by positivity
  have hbudget : eps * (2 * (3 * M + a)) ≤ a :=
    (le_div_iff₀ hden).1 hsmall
  have herror : 0 ≤ eps * (bad + M) :=
    mul_nonneg heps (by linarith)
  nlinarith

/-- The explicit cubic capacity permits the convenient error budget
(a-1)/(6 M).  Its interpretation as a clonal-tree construction is not assumed. -/
theorem capacity_amplification {a M eps bad : ℝ}
    (ha : 1 ≤ a) (hcapacity : M = (a + 3) * (a + 2) * (a + 1) / 6)
    (heps : 0 ≤ eps) (hsmall : eps ≤ (a - 1) / (6 * M))
    (hbad : -M ≤ bad) :
    a / 6 ≤ (1 - eps) * (a / 3) + eps * bad := by
  have ha0 : 0 ≤ a := by linarith
  have hM : 0 < M := by rw [hcapacity]; positivity
  have hcap : a * (a - 1) ≤ 3 * M := by
    rw [hcapacity]
    nlinarith [sq_nonneg a, pow_nonneg ha0 3]
  have hcompare : (a - 1) / (6 * M) ≤ a / (2 * (3 * M + a)) := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    nlinarith
  exact mixture_advantage (by linarith) (le_of_lt hM) heps
    (hsmall.trans hcompare) hbad

end RootOptimization

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RootOptimization

theorem pairWith_length (a : Tree (Fin 5)) (fs : Forest) :
    (pairWith a fs).length = fs.length := by
  induction fs with
  | nil => rfl
  | cons b fs ih => simp [pairWith, ih]

theorem pairMerges_length (fs : Forest) : (pairMerges fs).length = fs.length.choose 2 := by
  induction fs with
  | nil => simp [pairMerges]
  | cons a fs ih =>
      simp only [pairMerges,List.length_append,List.length_map,pairWith_length,ih,List.length_cons]
      rw [Nat.choose_succ_succ, Nat.choose_one_right]

/-- Closed finite computation of every root-population law: masses are positive
or zero, all outputs use each of the five taxa once, and total mass is one. -/
theorem root_law_valid (i : Fin 9) (j : Fin 2) :
    (rootLaw 5 (leftForest i ++ rightForest j)).all (fun z => decide
      (0 ≤ z.2 ∧ z.1.leaves.Nodup ∧ z.1.leaves.toFinset = Finset.univ)) = true ∧
      rootMass i j = 1 := by
  revert i j
  decide +kernel

/-- Exact scores are evaluated on the literal genealogies and every edge root. -/
theorem root_gap_table (i : Fin 9) (j : Fin 2) : rootGap i j = rootGapTable i j := by
  revert i j
  decide +kernel

theorem left_mass (u x : ℝ) : ∑ i : Fin 9, leftWeight u x i = 1 := by
  simp [leftWeight, Fin.sum_univ_succ]
  ring

theorem right_mass (y : ℝ) : ∑ j : Fin 2, rightWeight y j = 1 := by
  simp [rightWeight, Fin.sum_univ_succ]

theorem left_nonnegative (u x : ℝ) (hu : 0 ≤ u) (hu1 : u ≤ 1)
    (hx : 0 ≤ x) (hx1 : x ≤ 1) (i : Fin 9) : 0 ≤ leftWeight u x i := by
  have hux : 0 ≤ 1 - u := by linarith
  have hxx : 0 ≤ 1 - x := by linarith
  have hx2 : 0 ≤ 1 - x ^ 2 := by
    nlinarith [mul_nonneg (show 0 ≤ 1 - x by linarith)
      (show 0 ≤ 1 + x by linarith)]
  have hone : 0 ≤ x - x ^ 3 := by
    nlinarith [mul_nonneg hx hx2]
  have htwo : 0 ≤ 2 - 3 * x + x ^ 3 := by
    nlinarith [mul_nonneg (sq_nonneg (1 - x)) (show 0 ≤ x + 2 by linarith)]
  fin_cases i <;> simp [leftWeight] <;> positivity

theorem right_nonnegative (y : ℝ) (hy : 0 ≤ y) (hy1 : y ≤ 1) (j : Fin 2) :
    0 ≤ rightWeight y j := by
  fin_cases j <;> simp [rightWeight] <;> linarith

theorem five_law_normalized (u x y : ℝ) :
    (∑ i : Fin 9, ∑ j : Fin 2,
      leftWeight u x i * rightWeight y j * (rootMass i j : ℝ)) = 1 := by
  have hm : ∀ i j, (rootMass i j : ℝ) = 1 := by
    intro i j
    rw [(root_law_valid i j).2]
    norm_num
  simp_rw [hm, mul_one]
  calc
    (∑ i : Fin 9, ∑ j : Fin 2, leftWeight u x i * rightWeight y j) =
        ∑ i : Fin 9, leftWeight u x i * (∑ j : Fin 2, rightWeight y j) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]
    _ = 1 := by
      simp only [right_mass,mul_one]
      exact left_mass u x

theorem five_advantage (u x y : ℝ) :
    fiveExpected u x y fiveCompetitor - fiveExpected u x y fiveTruth =
      (40 * x * y + u * (15 * x * y - 11 * x ^ 3 * y - 10)) / 15 := by
  have he : fiveExpected u x y fiveCompetitor - fiveExpected u x y fiveTruth =
      ∑ i : Fin 9, ∑ j : Fin 2,
        leftWeight u x i * rightWeight y j * (rootGap i j : ℝ) := by
    simp [fiveExpected, rootGap, Rat.cast_sub, mul_sub, Finset.sum_sub_distrib]
  rw [he]
  simp_rw [root_gap_table]
  norm_num [rootGapTable, leftWeight, rightWeight, Fin.sum_univ_succ]
  ring

theorem five_point_gap :
    fiveExpected (1 / 60) (1 / 2) (1 / 2) fiveCompetitor -
      fiveExpected (1 / 60) (1 / 2) (1 / 2) fiveTruth = 3163 / 4800 := by
  rw [five_advantage]
  norm_num

end RootOptimization

set_option autoImplicit false

namespace RootOptimization

/-- A uniform gap on a full three-parameter box, derived from the literal
five-taxon coalescent and rerooting computation in `five_advantage`. -/
theorem five_uniform_advantage (u x y : ℝ)
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (hx0 : 1 / 2 ≤ x) (hx1 : x ≤ 1)
    (hy0 : 1 / 2 ≤ y) (hy1 : y ≤ 1) :
    49 / 240 ≤ fiveExpected u x y fiveCompetitor -
      fiveExpected u x y fiveTruth := by
  rw [five_advantage]
  have hxpos : 0 ≤ x := by linarith
  have hxquad : x ^ 2 ≤ 1 := by
    nlinarith [mul_nonneg (show 0 ≤ 1 - x by linarith)
      (show 0 ≤ 1 + x by linarith)]
  have hinner : 0 ≤ 19 / 4 - x / 2 - x ^ 2 := by linarith
  have hfactor := mul_nonneg (show 0 ≤ x - 1 / 2 by linarith) hinner
  have hxpoly : 19 / 8 ≤ x * (5 - x ^ 2) := by nlinarith
  have hxpolynonneg : 0 ≤ x * (5 - x ^ 2) := by linarith
  have hscaled := mul_nonneg (show 0 ≤ y - 1 / 2 by linarith) hxpolynonneg
  have hxyshape : 19 / 16 ≤ y * (x * (5 - x ^ 2)) := by nlinarith
  have hxy : 1 / 4 ≤ x * y := by
    nlinarith [mul_nonneg (show 0 ≤ x - 1 / 2 by linarith)
      (show 0 ≤ y - 1 / 2 by linarith)]
  have hleft : 49 / 240 ≤ 8 * x * y / 3 := by nlinarith
  have hright : 49 / 240 ≤ (11 * x * y * (5 - x ^ 2) - 10) / 15 := by
    nlinarith
  have hmix := add_nonneg
    (mul_nonneg (show 0 ≤ 1 - u by linarith) (sub_nonneg.mpr hleft))
    (mul_nonneg hu0 (sub_nonneg.mpr hright))
  nlinarith

theorem five_gap_sharp_boundary :
    fiveExpected 1 (1 / 2) (1 / 2) fiveCompetitor -
      fiveExpected 1 (1 / 2) (1 / 2) fiveTruth = 49 / 240 := by
  rw [five_advantage]
  norm_num

/-- The statistical law-of-large-numbers application has this deterministic
core. Convergence is explicit, rather than asserted for an unspecified sampler. -/
theorem eventually_score_lt {a b : ℕ → ℝ} {A B : ℝ}
    (ha : Filter.Tendsto a Filter.atTop (nhds A))
    (hb : Filter.Tendsto b Filter.atTop (nhds B)) (hAB : A < B) :
    ∀ᶠ n in Filter.atTop, a n < b n := by
  have ha' : ∀ᶠ n in Filter.atTop, a n < (A + B) / 2 :=
    (tendsto_order.1 ha).2 _ (by linarith)
  have hb' : ∀ᶠ n in Filter.atTop, (A + B) / 2 < b n :=
    (tendsto_order.1 hb).1 _ (by linarith)
  filter_upwards [ha', hb'] with n hnA hnB
  exact hnA.trans hnB

theorem eventually_five_wrong_root (u x y : ℝ)
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (hx0 : 1 / 2 ≤ x) (hx1 : x ≤ 1)
    (hy0 : 1 / 2 ≤ y) (hy1 : y ≤ 1)
    {truthScores rivalScores : ℕ → ℝ}
    (htruth : Filter.Tendsto truthScores Filter.atTop
      (nhds (fiveExpected u x y fiveTruth)))
    (hrival : Filter.Tendsto rivalScores Filter.atTop
      (nhds (fiveExpected u x y fiveCompetitor))) :
    ∀ᶠ n in Filter.atTop, truthScores n < rivalScores n := by
  apply eventually_score_lt htruth hrival
  have hgap := five_uniform_advantage u x y hu0 hu1 hx0 hx1 hy0 hy1
  linarith

end RootOptimization

set_option autoImplicit false

namespace RootOptimization

/-- A median with nonempty incident leaf sets separates at least n minus two triplets. -/
theorem median_product_bound (a b c : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    a + b + c - 2 ≤ a * b * c := by
  have step (x y : ℕ) (hx : 0 < x) (hy : 0 < y) : x + y ≤ x * y + 1 := by
    obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (ne_of_gt hx)
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (ne_of_gt hy)
    nlinarith
  have := step a b ha hb
  have := step (a*b) c (Nat.mul_pos ha hb) hc
  omega

/-- One of the selected gene roots witnesses a small total distance to the profile. -/
theorem anchor_radius {ι : Type} (loci : Finset ι) (hne : loci.Nonempty)
    (cost : ι → ℕ) (dist : ι → ι → ℕ)
    (htri : ∀ i ∈ loci, ∀ j ∈ loci, dist i j ≤ cost i + cost j) :
    ∃ i ∈ loci, ∑ j ∈ loci, dist i j ≤ 2 * ∑ j ∈ loci, cost j := by
  obtain ⟨i, hi, hb⟩ := loci.exists_min_image cost hne
  refine ⟨i, hi, ?_⟩
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun j hj => by
    have := htri i hi j hj
    have := hb j hj
    omega

/-- Each deviation from a nearest edge costs at least half the separation. -/
theorem deviation_budget {ι : Type} (jobs : Finset ι) (K sep : ℕ)
    (near chosen : ι → ℕ)
    (hmin : ∀ i ∈ jobs, near i ≤ chosen i)
    (hsep : ∀ i ∈ jobs, sep ≤ near i + chosen i)
    (hcost : ∑ i ∈ jobs, chosen i ≤ 2*K) :
    jobs.card * sep ≤ 4*K := by
  calc
    _ = ∑ _i ∈ jobs, sep := by simp
    _ ≤ ∑ i ∈ jobs, 2 * chosen i := Finset.sum_le_sum fun i hi => by
      have := hmin i hi
      have := hsep i hi
      omega
    _ ≤ _ := by rw [← Finset.mul_sum]; omega

/-- Centered orthogonal samples contribute only their diagonal energies. -/
theorem sample_energy {ι Ω : Type} (draws : Finset ι) (seeds : Finset Ω)
    (x : ι → Ω → ℝ)
    (horth : ∀ i ∈ draws, ∀ j ∈ draws, i ≠ j → ∑ w ∈ seeds, x i w * x j w = 0) :
    ∑ w ∈ seeds, (∑ i ∈ draws, x i w)^2 =
      ∑ i ∈ draws, ∑ w ∈ seeds, (x i w)^2 := by
  classical
  simp only [pow_two, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.sum_comm, Finset.sum_eq_single_of_mem i hi]
  exact fun j hj hji => horth j hj i hi hji

/-- Compare the chosen root with a representative near an optimum. -/
theorem proxy_regret (δ opt proxy chosen estProxy estChosen : ℝ)
    (hd : 0 < δ) (hcover : opt ≤ proxy + δ) (hpick : estProxy ≤ estChosen) :
    2 * δ * (opt - chosen) ≤
      4 * δ^2 + (estProxy - proxy)^2 + (estChosen - chosen)^2 := by
  nlinarith [sq_nonneg (δ + (estProxy - proxy)), sq_nonneg (δ - (estChosen - chosen))]

/-- An error budget for the entire representative table gives a common seed. -/
theorem common_sample {Ω : Type} (seeds : Finset Ω) (hne : seeds.Nonempty)
    (loss energy : Ω → ℝ) (δ m : ℝ) (hd : 0 < δ)
    (hreg : ∀ w ∈ seeds, 2 * δ * loss w ≤ 4 * m * δ^2 + 2 * energy w)
    (hbudget : ∑ w ∈ seeds, energy w ≤ ∑ _w ∈ seeds, m * δ^2) :
    ∃ w ∈ seeds, loss w ≤ 3 * m * δ := by
  obtain ⟨w, hw, he⟩ := seeds.exists_min_image energy hne
  have hb : energy w ≤ m * δ^2 := by
    by_contra! h
    exact (not_lt.mpr hbudget) (Finset.sum_lt_sum_of_nonempty hne fun i hi => lt_of_lt_of_le h (he i hi))
  refine ⟨w, hw, ?_⟩
  apply le_of_mul_le_mul_left _ hd
  nlinarith [hreg w hw]

end RootOptimization

set_option autoImplicit false

namespace RootOptimizationChallenge

open RootOptimization

/-- Section 2: literal root genealogy laws are valid finite probability laws -/
theorem root_law_valid (i : Fin 9) (j : Fin 2) :
    (rootLaw 5 (leftForest i ++ rightForest j)).all (fun z => decide
      (0 ≤ z.2 ∧ z.1.leaves.Nodup ∧ z.1.leaves.toFinset = Finset.univ)) = true ∧
      rootMass i j = 1 := by
  exact RootOptimization.root_law_valid (i := i) (j := j)

/-- Theorem 1 proof: all eighteen conditional root-optimized score differences -/
theorem root_gap_table (i : Fin 9) (j : Fin 2) : rootGap i j = rootGapTable i j := by
  exact RootOptimization.root_gap_table (i := i) (j := j)

/-- Section 2: normalization of the left branch transition law -/
theorem left_mass (u x : ℝ) : ∑ i : Fin 9, leftWeight u x i = 1 := by
  exact RootOptimization.left_mass (u := u) (x := x)

/-- Section 2: normalization of the right branch transition law -/
theorem right_mass (y : ℝ) : ∑ j : Fin 2, rightWeight y j = 1 := by
  exact RootOptimization.right_mass (y := y)

/-- Section 2: nonnegative left branch transition probabilities -/
theorem left_nonnegative (u x : ℝ) (hu : 0 ≤ u) (hu1 : u ≤ 1)
    (hx : 0 ≤ x) (hx1 : x ≤ 1) (i : Fin 9) : 0 ≤ leftWeight u x i := by
  exact RootOptimization.left_nonnegative (u := u) (x := x) (hu := hu) (hu1 := hu1) (hx := hx) (hx1 := hx1) (i := i)

/-- Section 2: nonnegative right branch transition probabilities -/
theorem right_nonnegative (y : ℝ) (hy : 0 ≤ y) (hy1 : y ≤ 1) (j : Fin 2) :
    0 ≤ rightWeight y j := by
  exact RootOptimization.right_nonnegative (y := y) (hy := hy) (hy1 := hy1) (j := j)

/-- Section 2: normalization of the complete five-taxon finite process -/
theorem five_law_normalized (u x y : ℝ) :
    (∑ i : Fin 9, ∑ j : Fin 2,
      leftWeight u x i * rightWeight y j * (rootMass i j : ℝ)) = 1 := by
  exact RootOptimization.five_law_normalized (u := u) (x := x) (y := y)

/-- Theorem 1: exact three-parameter advantage polynomial -/
theorem five_advantage (u x y : ℝ) :
    fiveExpected u x y fiveCompetitor - fiveExpected u x y fiveTruth =
      (40 * x * y + u * (15 * x * y - 11 * x ^ 3 * y - 10)) / 15 := by
  exact RootOptimization.five_advantage (u := u) (x := x) (y := y)

/-- Theorem 1: uniform advantage at least 49/240 -/
theorem five_uniform_advantage (u x y : ℝ)
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (hx0 : 1 / 2 ≤ x) (hx1 : x ≤ 1)
    (hy0 : 1 / 2 ≤ y) (hy1 : y ≤ 1) :
    49 / 240 ≤ fiveExpected u x y fiveCompetitor -
      fiveExpected u x y fiveTruth := by
  exact RootOptimization.five_uniform_advantage (u := u) (x := x) (y := y) (hu0 := hu0) (hu1 := hu1) (hx0 := hx0) (hx1 := hx1) (hy0 := hy0) (hy1 := hy1)

/-- Theorem 1: equality on the closed-box boundary -/
theorem five_gap_sharp_boundary :
    fiveExpected 1 (1 / 2) (1 / 2) fiveCompetitor -
      fiveExpected 1 (1 / 2) (1 / 2) fiveTruth = 49 / 240 := by
  exact RootOptimization.five_gap_sharp_boundary

/-- Theorem 1: positive-length witness with advantage 3163/4800 -/
theorem five_point_gap :
    fiveExpected (1 / 60) (1 / 2) (1 / 2) fiveCompetitor -
      fiveExpected (1 / 60) (1 / 2) (1 / 2) fiveTruth = 3163 / 4800 := by
  exact RootOptimization.five_point_gap

/-- Corollary 2: deterministic comparison of two convergent score sequences -/
theorem eventually_score_lt {a b : ℕ → ℝ} {A B : ℝ}
    (ha : Filter.Tendsto a Filter.atTop (nhds A))
    (hb : Filter.Tendsto b Filter.atTop (nhds B)) (hAB : A < B) :
    ∀ᶠ n in Filter.atTop, a n < b n := by
  exact RootOptimization.eventually_score_lt (a := a) (b := b) (A := A) (B := B) (ha := ha) (hb := hb) (hAB := hAB)

/-- Corollary 2: eventual wrong-root preference under explicit score convergence -/
theorem eventually_five_wrong_root (u x y : ℝ)
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (hx0 : 1 / 2 ≤ x) (hx1 : x ≤ 1)
    (hy0 : 1 / 2 ≤ y) (hy1 : y ≤ 1)
    {truthScores rivalScores : ℕ → ℝ}
    (htruth : Filter.Tendsto truthScores Filter.atTop
      (nhds (fiveExpected u x y fiveTruth)))
    (hrival : Filter.Tendsto rivalScores Filter.atTop
      (nhds (fiveExpected u x y fiveCompetitor))) :
    ∀ᶠ n in Filter.atTop, truthScores n < rivalScores n := by
  exact RootOptimization.eventually_five_wrong_root (u := u) (x := x) (y := y) (hu0 := hu0) (hu1 := hu1) (hx0 := hx0) (hx1 := hx1) (hy0 := hy0) (hy1 := hy1) (truthScores := truthScores) (rivalScores := rivalScores) (htruth := htruth) (hrival := hrival)

/-- Theorem 3: all quartet root-optimization scores -/
theorem best_table (q : Fin 3) (r : Fin 5) (g : Fin 3) :
    best q r g = if q = g then 4 else if r = 0 then 1 else 3 := by
  exact RootOptimization.best_table (q := q) (r := r) (g := g)

/-- Theorem 3: literal edge-root enumeration and doubled score normalization -/
theorem raw_best_table (q : Fin 3) (r : Fin 5) (g : Fin 3) :
    optimizedScore2 (quartet q r) (quartet g 0) = 2 * best q r g := by
  exact RootOptimization.raw_best_table (q := q) (r := r) (g := g)

/-- Theorem 3: balanced-root expectation for an arbitrary quartet law -/
theorem expected_balanced (p : Fin 3 → ℝ) (hp : ∑ g : Fin 3, p g = 1)
    (q : Fin 3) : expected p q 0 = 1 + 3 * p q := by
  exact RootOptimization.expected_balanced (p := p) (hp := hp) (q := q)

/-- Theorem 3: pendant-root expectation for an arbitrary quartet law -/
theorem expected_pendant (p : Fin 3 → ℝ) (hp : ∑ g : Fin 3, p g = 1)
    (q : Fin 3) (r : Fin 5) (hr : r ≠ 0) : expected p q r = 3 + p q := by
  exact RootOptimization.expected_pendant (p := p) (hp := hp) (q := q) (r := r) (hr := hr)

/-- Theorem 3: complete maximizer characterization, including every tie -/
theorem maximizer_iff (p : Fin 3 → ℝ) (hp : IsProbability p)
    (q : Fin 3) (r : Fin 5) :
    IsMaximizer p q r ↔ IsModal p q ∧ (r ≠ 0 ∨ p q = 1) := by
  exact RootOptimization.maximizer_iff (p := p) (hp := hp) (q := q) (r := r)

/-- Theorem 4: balanced-root score for every finite profile -/
theorem sample_balanced (xs : List (Fin 3)) (q : Fin 3) :
    sampleScore xs q 0 = xs.length + 3 * count xs q := by
  exact RootOptimization.sample_balanced (xs := xs) (q := q)

/-- Theorem 4: pendant-root score for every finite profile -/
theorem sample_pendant (xs : List (Fin 3)) (q : Fin 3) (r : Fin 5)
    (hr : r ≠ 0) : sampleScore xs q r = 3 * xs.length + count xs q := by
  exact RootOptimization.sample_pendant (xs := xs) (q := q) (r := r) (hr := hr)

/-- Theorem 4: exact advantage from every discordant locus -/
theorem sample_root_gap (xs : List (Fin 3)) (q : Fin 3) :
    sampleScore xs q 1 = sampleScore xs q 0 + 2 * (xs.length - count xs q) := by
  exact RootOptimization.sample_root_gap (xs := xs) (q := q)

/-- Theorem 4: balanced-root maximizer iff every observed quartet agrees -/
theorem sample_balanced_max_iff (xs : List (Fin 3)) (q : Fin 3) :
    SampleMaximizer xs q 0 ↔ ∀ x ∈ xs, x = q := by
  exact RootOptimization.sample_balanced_max_iff (xs := xs) (q := q)

/-- Theorem 4 proof: nonnegative independent-locus product law -/
theorem law_nonnegative {m : ℕ} (p : Fin 3 → ℝ) (hp : IsProbability p)
    (xs : Fin m → Fin 3) : 0 ≤ law p xs := by
  exact RootOptimization.law_nonnegative (m := m) (p := p) (hp := hp) (xs := xs)

/-- Theorem 4 proof: normalized independent-locus product law -/
theorem law_normalized (p : Fin 3 → ℝ) (hp : IsProbability p) (m : ℕ) :
    ∑ xs : Fin m → Fin 3, law p xs = 1 := by
  exact RootOptimization.law_normalized (p := p) (hp := hp) (m := m)

/-- Theorem 4: exact probability that the balanced candidate is among maximizers -/
theorem balanced_success_mass (p : Fin 3 → ℝ) (q : Fin 3) (m : ℕ) :
    eventMass p (fun xs : Fin m → Fin 3 =>
      SampleMaximizer (List.ofFn xs) q 0) = (p q) ^ m := by
  exact RootOptimization.balanced_success_mass (p := p) (q := q) (m := m)

/-- Theorem 4: that probability tends to zero for every nondegenerate law -/
theorem balanced_success_tends_zero (p : Fin 3 → ℝ) (hp : IsProbability p)
    (q : Fin 3) (hq : p q < 1) :
    Filter.Tendsto (fun m : ℕ => eventMass p (fun xs : Fin m → Fin 3 =>
      SampleMaximizer (List.ofFn xs) q 0)) Filter.atTop (nhds 0) := by
  exact RootOptimization.balanced_success_tends_zero (p := p) (hp := hp) (q := q) (hq := hq)

/-- Corollary 5: explicit two-population/ancestral-pair finite MSC law -/
theorem epochs_give_msc (u v : ℝ) (g : Fin 3) : fromEpochs u v g = mscLaw (u * v) g := by
  exact RootOptimization.epochs_give_msc (u := u) (v := v) (g := g)

/-- Corollary 5: the MSC quartet probabilities form a probability law -/
theorem msc_probability (z : ℝ) (hz : 0 ≤ z) (hz1 : z ≤ 1) :
    IsProbability (mscLaw z) := by
  exact RootOptimization.msc_probability (z := z) (hz := hz) (hz1 := hz1)

/-- Corollary 5: expected root advantage 4z/3 -/
theorem msc_root_gap (z : ℝ) :
    expected (mscLaw z) 0 1 - expected (mscLaw z) 0 0 = 4 * z / 3 := by
  exact RootOptimization.msc_root_gap (z := z)

/-- Corollary 5: exact finite-sample MSC success-event probability -/
theorem msc_success_mass (z : ℝ) (m : ℕ) :
    eventMass (mscLaw z) (fun xs : Fin m → Fin 3 =>
      SampleMaximizer (List.ofFn xs) 0 0) = (1 - 2 * z / 3) ^ m := by
  exact RootOptimization.msc_success_mass (z := z) (m := m)

/-- Corollary 5: the true balanced root is excluded with probability tending to one -/
theorem msc_success_tends_zero (z : ℝ) (hz : 0 < z) (hz1 : z ≤ 1) :
    Filter.Tendsto (fun m : ℕ => eventMass (mscLaw z) (fun xs : Fin m → Fin 3 =>
      SampleMaximizer (List.ofFn xs) 0 0)) Filter.atTop (nhds 0) := by
  exact RootOptimization.msc_success_tends_zero (z := z) (hz := hz) (hz1 := hz1)

/-- Corollary 5: every finite nonnegative branch-length pair has positive survival -/
theorem finite_lengths_give_positive_survival (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 < Real.exp (-(x + y)) ∧ Real.exp (-(x + y)) ≤ 1 := by
  exact RootOptimization.finite_lengths_give_positive_survival (x := x) (y := y) (hx := hx) (hy := hy)

/-- Section 4. Triplet separation at a median with nonempty sides -/
theorem median_product_bound (a b c : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    a + b + c - 2 ≤ a * b * c := by
  exact RootOptimization.median_product_bound (a := a) (b := b) (c := c) (ha := ha) (hb := hb) (hc := hc)

/-- Section 4. Radius of an optimal rooting profile around a selected gene root -/
theorem anchor_radius {ι : Type} (loci : Finset ι) (hne : loci.Nonempty)
    (cost : ι → ℕ) (dist : ι → ι → ℕ)
    (htri : ∀ i ∈ loci, ∀ j ∈ loci, dist i j ≤ cost i + cost j) :
    ∃ i ∈ loci, ∑ j ∈ loci, dist i j ≤ 2 * ∑ j ∈ loci, cost j := by
  exact RootOptimization.anchor_radius (ι := ι) (loci := loci) (hne := hne) (cost := cost) (dist := dist) (htri := htri)

/-- Section 4. Limit on deviations from nearest roots -/
theorem deviation_budget {ι : Type} (jobs : Finset ι) (K sep : ℕ)
    (near chosen : ι → ℕ)
    (hmin : ∀ i ∈ jobs, near i ≤ chosen i)
    (hsep : ∀ i ∈ jobs, sep ≤ near i + chosen i)
    (hcost : ∑ i ∈ jobs, chosen i ≤ 2*K) :
    jobs.card * sep ≤ 4*K := by
  exact RootOptimization.deviation_budget (ι := ι) (jobs := jobs) (K := K) (sep := sep) (near := near) (chosen := chosen) (hmin := hmin) (hsep := hsep) (hcost := hcost)

/-- Section 4. Quadratic error from centered orthogonal draws -/
theorem sample_energy {ι Ω : Type} (draws : Finset ι) (seeds : Finset Ω)
    (x : ι → Ω → ℝ)
    (horth : ∀ i ∈ draws, ∀ j ∈ draws, i ≠ j → ∑ w ∈ seeds, x i w * x j w = 0) :
    ∑ w ∈ seeds, (∑ i ∈ draws, x i w)^2 =
      ∑ i ∈ draws, ∑ w ∈ seeds, (x i w)^2 := by
  exact RootOptimization.sample_energy (ι := ι) (Ω := Ω) (draws := draws) (seeds := seeds) (x := x) (horth := horth)

/-- Section 4. Regret of empirical optimization on a root cover -/
theorem proxy_regret (δ opt proxy chosen estProxy estChosen : ℝ)
    (hd : 0 < δ) (hcover : opt ≤ proxy + δ) (hpick : estProxy ≤ estChosen) :
    2 * δ * (opt - chosen) ≤
      4 * δ^2 + (estProxy - proxy)^2 + (estChosen - chosen)^2 := by
  exact RootOptimization.proxy_regret (δ := δ) (opt := opt) (proxy := proxy) (chosen := chosen) (estProxy := estProxy) (estChosen := estChosen) (hd := hd) (hcover := hcover) (hpick := hpick)

/-- Section 4. Simultaneous approximation from a mean energy bound -/
theorem common_sample {Ω : Type} (seeds : Finset Ω) (hne : seeds.Nonempty)
    (loss energy : Ω → ℝ) (δ m : ℝ) (hd : 0 < δ)
    (hreg : ∀ w ∈ seeds, 2 * δ * loss w ≤ 4 * m * δ^2 + 2 * energy w)
    (hbudget : ∑ w ∈ seeds, energy w ≤ ∑ _w ∈ seeds, m * δ^2) :
    ∃ w ∈ seeds, loss w ≤ 3 * m * δ := by
  exact RootOptimization.common_sample (Ω := Ω) (seeds := seeds) (hne := hne) (loss := loss) (energy := energy) (δ := δ) (m := m) (hd := hd) (hreg := hreg) (hbudget := hbudget)

end RootOptimizationChallenge
