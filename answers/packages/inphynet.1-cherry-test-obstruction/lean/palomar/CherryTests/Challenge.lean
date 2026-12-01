import Mathlib

-- BEGIN SHARED DEFINITIONS
namespace CherryTests

abbrev Split (α : Type*) := α → Bool

def Displays {α : Type*} (s : Split α) (a b c d : α) : Prop :=
  s a = s b ∧ s c = s d ∧ s a ≠ s c

def FourDistinct {α : Type*} (a b c d : α) : Prop :=
  a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d

def EquivalentSplit {α : Type*} (s t : Split α) : Prop :=
  ∀ a b, (s a = s b ↔ t a = t b)

def Compatible {α : Type*} (s t : Split α) : Prop :=
  ∀ a b c d, ¬ (Displays s a b c d ∧ Displays t a c b d)

def Nontrivial {α : Type*} (s : Split α) : Prop :=
  ∃ a b c d, FourDistinct a b c d ∧ Displays s a b c d

structure TreeCode (α ι : Type*) where
  side : ι → Split α
  proper : ∀ i, Nontrivial (side i)
  compatible : ∀ i j, Compatible (side i) (side j)
  maximal : ∀ s, Nontrivial s →
    (∀ i, Compatible s (side i)) → ∃ i, EquivalentSplit s (side i)

def Supported {α ι : Type*} (s : ι → Split α) (a b c d : α) : Prop :=
  ∃ i, Displays (s i) a b c d

def SameCode {α ι κ : Type*} (s : ι → Split α) (t : κ → Split α) : Prop :=
  (∀ i, ∃ j, EquivalentSplit (s i) (t j)) ∧
  (∀ j, ∃ i, EquivalentSplit (t j) (s i))

def sep {α : Type*} (s : Split α) (a b : α) : ℝ :=
  if s a = s b then 0 else 1

noncomputable def distance {α ι : Type*} [DecidableEq α] [Fintype ι]
    (s : ι → Split α) (w : ι → ℝ) (p : α → ℝ) (a b : α) : ℝ :=
  if a = b then 0 else p a + p b + ∑ i, w i * sep (s i) a b

noncomputable def quartetWeight {α ι : Type*} [Fintype ι]
    (s : ι → Split α) (w : ι → ℝ) (a b c d : α) : ℝ := by
  classical
  exact ∑ i, if Displays (s i) a b c d then w i else 0

def contrast {α : Type*} (D : α → α → ℝ) (a b c d : α) : ℝ :=
  D a b + D c d - D a c - D b d

def Tests {α : Type*} (D : α → α → ℝ) (a b c d : α) : Prop :=
  D a b + D c d < D a c + D b d ∧
  D a b + D c d < D a d + D b c

def OriginalTests {α : Type*} (D : α → α → ℝ) (a b : α) : Prop :=
  ∀ x y, FourDistinct a b x y → Tests D a b x y

def SymmetricD {α : Type*} (D : α → α → ℝ) : Prop := ∀ a b, D a b = D b a
def ZeroDiagonal {α : Type*} (D : α → α → ℝ) : Prop := ∀ a, D a a = 0

def MetricD {α : Type*} (D : α → α → ℝ) : Prop :=
  SymmetricD D ∧ ZeroDiagonal D ∧
  (∀ a b, a ≠ b → 0 < D a b) ∧ (∀ a b c, D a b ≤ D a c + D c b)

def cherrySplit {α : Type*} [DecidableEq α] (a b : α) : Split α :=
  fun x => if x = a ∨ x = b then true else false

def Cherry {α ι : Type*} [DecidableEq α] (s : ι → Split α) (a b : α) : Prop :=
  ∃ i, EquivalentSplit (cherrySplit a b) (s i)

def FullTests {α ι : Type*} (s : ι → Split α) (D : α → α → ℝ) : Prop :=
  ∀ a b c d, FourDistinct a b c d → Supported s a b c d → Tests D a b c d

noncomputable def score {α : Type*} [Fintype α]
    (D : α → α → ℝ) (a b : α) : ℝ :=
  ((Fintype.card α : ℝ) - 2) * D a b - (∑ x, D a x) - ∑ x, D b x

def IsMinimum {α : Type*} [Fintype α] (D : α → α → ℝ) (a b : α) : Prop :=
  a ≠ b ∧ ∀ x y, x ≠ y → score D a b ≤ score D x y

def SamePair {α : Type*} (a b x y : α) : Prop :=
  (a = x ∧ b = y) ∨ (a = y ∧ b = x)

abbrev Taxon := Fin 6

def group (x : Taxon) : Fin 3 :=
  if x.val < 2 then 0 else if x.val < 4 then 1 else 2

def balancedSide (i : Fin 3) (x : Taxon) : Bool := decide (group x = i)

def targetSide : Fin 3 → Split Taxon :=
  ![fun x => decide (x.val < 2), fun x => decide (x.val < 3),
    fun x => decide (4 ≤ x.val)]

def base : Taxon → Taxon → ℝ :=
  ![![0, 2, 5, 5, 4, 4], ![2, 0, 5, 5, 4, 4],
    ![5, 5, 0, 2, 5, 5], ![5, 5, 2, 0, 5, 5],
    ![4, 4, 5, 5, 0, 2], ![4, 4, 5, 5, 2, 0]]

def family (p : Taxon → ℝ) (α β γ : ℝ) (i j : Taxon) : ℝ :=
  if i = j then 0 else p i + p j +
    if group i = group j then 0 else ![α, β, γ] (group i) + ![α, β, γ] (group j)

def radiusClose (D : Taxon → Taxon → ℝ) (ε : ℝ) : Prop :=
  ∀ i j, i ≠ j → |D i j - base i j| ≤ ε

def boundaryDirection : Taxon → Taxon → ℝ :=
  ![![0, -1, 0, 0, 1, 1], ![-1, 0, 0, 0, 1, 1],
    ![0, 0, 0, 1, -1, -1], ![0, 0, 1, 0, -1, -1],
    ![1, 1, -1, -1, 0, 0], ![1, 1, -1, -1, 0, 0]]

noncomputable def boundary (i j : Taxon) : ℝ := base i j + boundaryDirection i j / 3

/- Exact all-ties NJ computation, with room for six leaves and three joins. -/
abbrev Node := Fin 9
abbrev LeafSet := Finset Taxon

structure NJState where
  active : Finset Node
  dist : Node → Node → ℚ
  cluster : Node → LeafSet
  formed : Finset LeafSet

def canonical (s : LeafSet) : LeafSet := if 0 ∈ s then Finset.univ \ s else s

def baseRat : Taxon → Taxon → ℚ :=
  ![![0, 2, 5, 5, 4, 4], ![2, 0, 5, 5, 4, 4],
    ![5, 5, 0, 2, 5, 5], ![5, 5, 2, 0, 5, 5],
    ![4, 4, 5, 5, 0, 2], ![4, 4, 5, 5, 2, 0]]

def initial : NJState where
  active := {0, 1, 2, 3, 4, 5}
  dist i j := if hi : i.val < 6 then
    if hj : j.val < 6 then baseRat ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0 else 0
  cluster i := if h : i.val < 6 then {⟨i.val, h⟩} else ∅
  formed := ∅

def pairs (s : NJState) : Finset (Node × Node) :=
  (s.active ×ˢ s.active).filter (fun p => p.1 < p.2)

def ratScore (s : NJState) (i j : Node) : ℚ :=
  ((s.active.card : ℚ) - 2) * s.dist i j -
    (∑ k ∈ s.active, s.dist i k) - ∑ k ∈ s.active, s.dist j k

def minima (s : NJState) : Finset (Node × Node) :=
  (pairs s).filter (fun p => ∀ q ∈ pairs s,
    ratScore s p.1 p.2 ≤ ratScore s q.1 q.2)

def join (s : NJState) (i j k : Node) : NJState where
  active := insert k ((s.active.erase i).erase j)
  dist a b := if a = b then 0 else
    if a = k then (s.dist i b + s.dist j b - s.dist i j) / 2 else
    if b = k then (s.dist i a + s.dist j a - s.dist i j) / 2 else s.dist a b
  cluster a := if a = k then s.cluster i ∪ s.cluster j else s.cluster a
  formed := let c := canonical (s.cluster i ∪ s.cluster j)
    if 2 ≤ c.card ∧ c.card ≤ 4 then insert c s.formed else s.formed

def outcomes : Nat → NJState → Finset (Finset LeafSet)
  | 0, s => {s.formed}
  | k + 1, s =>
    if hk : k < 3 then
      (minima s).biUnion (fun p => outcomes k (join s p.1 p.2 ⟨8 - k, by omega⟩))
    else ∅

def balancedSplits : Finset LeafSet := {{2, 3}, {4, 5}, {2, 3, 4, 5}}
def targetSplits : Finset LeafSet := {{4, 5}, {3, 4, 5}, {2, 3, 4, 5}}

def constraintBlock (i : Taxon) : Fin 2 := if i.val < 3 then 0 else 1

/- Canonical five-taxon contraction after joining 0 and 1.  The remaining
   true cherry 3,4 is relabelled 0,1; leaf 2 is 2 and the new vertex is 3. -/
noncomputable def reduceFive (D : Fin 5 → Fin 5 → ℝ) : Fin 4 → Fin 4 → ℝ :=
  ![![0, D 3 4, D 3 2, (D 0 3 + D 1 3 - D 0 1) / 2],
    ![D 4 3, 0, D 4 2, (D 0 4 + D 1 4 - D 0 1) / 2],
    ![D 2 3, D 2 4, 0, (D 0 2 + D 1 2 - D 0 1) / 2],
    ![(D 0 3 + D 1 3 - D 0 1) / 2,
      (D 0 4 + D 1 4 - D 0 1) / 2,
      (D 0 2 + D 1 2 - D 0 1) / 2, 0]]

end CherryTests
-- END SHARED DEFINITIONS

namespace CherryTestsChallenge
open CherryTests

theorem distance_contrast {α ι : Type*} [DecidableEq α] [Fintype ι]
    (s : ι → Split α) (w : ι → ℝ) (p : α → ℝ)
    (a b c d : α) (hd : FourDistinct a b c d) :
    contrast (distance s w p) a b c d =
      2 * (quartetWeight s w a c b d - quartetWeight s w a b c d) := by
  sorry

theorem tests_iff_supported {α ι : Type*} [DecidableEq α] [Fintype ι]
    (s : ι → Split α) (hc : ∀ i j, Compatible (s i) (s j))
    (w : ι → ℝ) (hw : ∀ i, 0 < w i) (p : α → ℝ)
    (a b c d : α) (hd : FourDistinct a b c d) :
    Tests (distance s w p) a b c d ↔ Supported s a b c d := by
  sorry

theorem original_tests_iff_cherry {α ι : Type*} [DecidableEq α] [Fintype ι]
    (U : TreeCode α ι) (w : ι → ℝ) (hw : ∀ i, 0 < w i) (p : α → ℝ)
    (a b x₀ y₀ : α) (hd₀ : FourDistinct a b x₀ y₀) :
    OriginalTests (distance U.side w p) a b ↔ Cherry U.side a b := by
  sorry

theorem full_tests_iff_same_code {α ι κ : Type*} [DecidableEq α] [Fintype κ]
    (T : TreeCode α ι) (U : TreeCode α κ)
    (w : κ → ℝ) (hw : ∀ i, 0 < w i) (p : α → ℝ) :
    FullTests T.side (distance U.side w p) ↔ SameCode T.side U.side := by
  sorry

theorem balanced_valid :
    (∀ i, Nontrivial (balancedSide i)) ∧
    (∀ i j, Compatible (balancedSide i) (balancedSide j)) ∧
    (∀ s : Split Taxon, Nontrivial s → (∀ i, Compatible s (balancedSide i)) →
      ∃ i, EquivalentSplit s (balancedSide i)) := by
  sorry

theorem target_valid :
    (∀ i, Nontrivial (targetSide i)) ∧
    (∀ i j, Compatible (targetSide i) (targetSide j)) ∧
    (∀ s : Split Taxon, Nontrivial s → (∀ i, Compatible s (targetSide i)) →
      ∃ i, EquivalentSplit s (targetSide i)) := by
  sorry

theorem target_cherries (a b : Taxon) (hab : a ≠ b) :
    Cherry targetSide a b ↔ SamePair a b 0 1 ∨ SamePair a b 4 5 := by
  sorry

theorem base_additive : distance balancedSide ![1, 2, 1] (fun _ => 1) = base := by
  sorry

theorem base_metric : MetricD base := by
  sorry

theorem base_original_tests : OriginalTests base 0 1 ∧ OriginalTests base 4 5 := by
  sorry

theorem base_wrong_join :
    IsMinimum base 2 3 ∧
    (∀ i j : Taxon, i ≠ j → ¬ SamePair i j 2 3 → score base 2 3 < score base i j) ∧
    ¬ Cherry targetSide 2 3 := by
  sorry

theorem all_nj_outcomes : outcomes 3 initial = {balancedSplits} := by
  sorry

theorem target_not_an_outcome : targetSplits ∉ outcomes 3 initial := by
  sorry

theorem wrong_pair_crosses_constraints : constraintBlock 2 ≠ constraintBlock 3 := by
  sorry

theorem family_additive (p : Taxon → ℝ) (α β γ : ℝ) :
    distance balancedSide ![α, β, γ] p = family p α β γ := by
  sorry

theorem family_original_tests (p : Taxon → ℝ) (α β γ : ℝ)
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) :
    OriginalTests (family p α β γ) 0 1 ∧ OriginalTests (family p α β γ) 4 5 := by
  sorry

theorem family_cherry_scores (p : Taxon → ℝ) (α β γ : ℝ) :
    score (family p α β γ) 0 1 = -2 * (∑ i, p i) - 4 * (α + β + γ) - 4 * α ∧
    score (family p α β γ) 2 3 = -2 * (∑ i, p i) - 4 * (α + β + γ) - 4 * β ∧
    score (family p α β γ) 4 5 = -2 * (∑ i, p i) - 4 * (α + β + γ) - 4 * γ := by
  sorry

theorem family_wrong_minimum_iff (p : Taxon → ℝ) (α β γ : ℝ)
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) :
    IsMinimum (family p α β γ) 2 3 ↔ α ≤ β ∧ γ ≤ β := by
  sorry

theorem family_unique_wrong_iff (p : Taxon → ℝ) (α β γ : ℝ)
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) :
    (∀ i j : Taxon, i ≠ j → ¬ SamePair i j 2 3 →
      score (family p α β γ) 2 3 < score (family p α β γ) i j) ↔
      α < β ∧ γ < β := by
  sorry

theorem score_difference_bound (D : Taxon → Taxon → ℝ) (ε : ℝ)
    (hs : SymmetricD D) (hz : ZeroDiagonal D) (hc : radiusClose D ε)
    (he : 0 ≤ ε) (i j : Taxon) (hij : i ≠ j) (hp : ¬ SamePair i j 2 3) :
    |(score D i j - score D 2 3) - (score base i j - score base 2 3)| ≤ 12 * ε := by
  sorry

theorem stable_obstruction (D : Taxon → Taxon → ℝ) (ε : ℝ)
    (hs : SymmetricD D) (hz : ZeroDiagonal D) (hc : radiusClose D ε)
    (he0 : 0 ≤ ε) (he : ε < 1 / 3) :
    MetricD D ∧ OriginalTests D 0 1 ∧ OriginalTests D 4 5 ∧
      (∀ i j : Taxon, i ≠ j → ¬ SamePair i j 2 3 → score D 2 3 < score D i j) := by
  sorry

theorem boundary_metric : MetricD boundary := by
  sorry

theorem boundary_tests : OriginalTests boundary 0 1 ∧ OriginalTests boundary 4 5 := by
  sorry

theorem boundary_sharp :
    radiusClose boundary (1 / 3) ∧ |boundary 0 1 - base 0 1| = 1 / 3 ∧
      score boundary 0 1 = score boundary 2 3 ∧
      IsMinimum boundary 0 1 ∧ IsMinimum boundary 2 3 := by
  sorry

theorem four_minimum_correct (D : Fin 4 → Fin 4 → ℝ)
    (hs : SymmetricD D) (hz : ZeroDiagonal D) (h01 : OriginalTests D 0 1)
    (i j : Fin 4) (hm : IsMinimum D i j) :
    SamePair i j 0 1 ∨ SamePair i j 2 3 := by
  sorry

theorem five_minimum_correct (D : Fin 5 → Fin 5 → ℝ)
    (hs : SymmetricD D) (hz : ZeroDiagonal D) (h01 : OriginalTests D 0 1)
    (h34 : OriginalTests D 3 4)
    (i j : Fin 5) (hm : IsMinimum D i j) :
    SamePair i j 0 1 ∨ SamePair i j 3 4 := by
  sorry

theorem five_reduction_preserves (D : Fin 5 → Fin 5 → ℝ)
    (hs : SymmetricD D) (h34 : OriginalTests D 3 4) :
    SymmetricD (reduceFive D) ∧ ZeroDiagonal (reduceFive D) ∧
      OriginalTests (reduceFive D) 0 1 := by
  sorry

end CherryTestsChallenge
