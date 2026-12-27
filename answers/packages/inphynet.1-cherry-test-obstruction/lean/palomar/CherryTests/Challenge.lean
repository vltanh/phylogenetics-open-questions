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

def call (r x y z : ℝ) : Prop :=
  |y-z| ≤ r ∨ (r < |x-y| ∧ r < |x-z| ∧ (r < x-y ∨ r < x-z))

def rowCall {κ : Type*} (r : ℝ) (F : κ → ℝ × ℝ × ℝ) (j : κ) : Prop :=
  call r (F j).1 (F j).2.1 (F j).2.2

def separated (r x y : ℝ) : Prop := x = y ∨ 2*r < |x-y|

def spansCycle {σ : Type*} (h : σ) (f : Fin 4 → σ) : Prop :=
  Function.Injective f ∧ h ∈ Set.range f

def fourSide (h : Fin 4) (side : Bool) (i : Fin 4) : Bool :=
  decide (i = h ∨ i = (if side then h+1 else h-1))

noncomputable def unitD {α ι : Type*} [DecidableEq α] [Fintype ι]
    (U : TreeCode α ι) := distance U.side (fun _ => 1) (fun _ => 1)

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

set_option synthInstance.maxSize 2048 in
theorem balanced_valid :
    (∀ i, Nontrivial (balancedSide i)) ∧
    (∀ i j, Compatible (balancedSide i) (balancedSide j)) ∧
    (∀ s : Split Taxon, Nontrivial s → (∀ i, Compatible s (balancedSide i)) →
      ∃ i, EquivalentSplit s (balancedSide i)) := by
  sorry

set_option synthInstance.maxSize 2048 in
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

theorem stable_difference (r a b x y : ℝ) (hr : 0 ≤ r) (h : separated r a b)
    (hx : |x-a| ≤ r/2) (hy : |y-b| ≤ r/2) :
    (|x-y| ≤ r ↔ a = b) ∧ (r < x-y ↔ b < a) := by
  sorry

theorem stable_call (r a b c x y z : ℝ) (hr : 0 ≤ r)
    (hab : separated r a b) (hac : separated r a c) (hbc : separated r b c)
    (hx : |x-a| ≤ r/2) (hy : |y-b| ≤ r/2) (hz : |z-c| ≤ r/2) :
    call r x y z ↔ call 0 a b c := by
  sorry

theorem singleton_call (a b : ℝ) (h : a ≠ b) :
    call 0 a b b ∧ ¬call 0 b a b ∧ ¬call 0 b b a := by
  sorry

theorem double_call (a b c : ℝ) (hab : a ≠ b) (ha : c < a) (hb : c < b) :
    call 0 a b c ∧ call 0 b a c ∧ ¬call 0 c a b := by
  sorry

theorem swap_rule {σ : Type*} (f : Fin 4 → σ) (hf : Function.Injective f)
    (h i : Fin 4) (y : σ) :
    spansCycle (f h) (Function.update f i y) ↔
      y = f i ∨ (y ∉ Set.range f ∧ i ≠ h) := by
  sorry

theorem four_resolutions (h : Fin 4) (side : Bool) :
    ∃ b : Bool, EquivalentSplit (fourSide 0 side) (fourSide h b) := by
  sorry

theorem unit_metric {α ι : Type*} [DecidableEq α] [Fintype ι] (U : TreeCode α ι) :
    MetricD (unitD U) := by
  sorry

theorem unit_margin {α ι : Type*} [DecidableEq α] [Fintype ι] (U : TreeCode α ι)
    (a b c d : α) (hd : FourDistinct a b c d) (hs : Supported U.side a b c d) :
    contrast (unitD U) a b c d ≤ -2 := by
  sorry

theorem double_swap {σ : Type*} (h a x y : σ) (ha : a ≠ h)
    (hx : x ≠ h ∧ x ≠ a) (hy : y ≠ h ∧ y ≠ a) :
    spansCycle h ![h,a,x,y] ↔ x ≠ y := by
  sorry

theorem unit_cherry {α ι : Type*} [DecidableEq α] [Fintype ι]
    (U : TreeCode α ι) (a b : α) (hc : Cherry U.side a b) :
    OriginalTests (unitD U) a b := by
  sorry

theorem uniform_decode {κ α ι : Type*} [DecidableEq α] [Fintype ι]
    (decode : (κ → Prop) → TreeCode α ι) (r : ℝ) (F G : κ → ℝ × ℝ × ℝ)
    (hr : 0 ≤ r)
    (hp : ∀ j, separated r (F j).1 (F j).2.1 ∧ separated r (F j).1 (F j).2.2 ∧
      separated r (F j).2.1 (F j).2.2)
    (he : ∀ j, |(G j).1-(F j).1| ≤ r/2 ∧ |(G j).2.1-(F j).2.1| ≤ r/2 ∧
      |(G j).2.2-(F j).2.2| ≤ r/2) :
    unitD (decode (rowCall r G)) = unitD (decode (rowCall 0 F)) := by
  sorry

theorem metric_consistency {κ α ι Ω : Type*} [DecidableEq α] [Fintype ι]
    [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    (decode : (κ → Prop) → TreeCode α ι) (r : ℕ → ℝ)
    (F : κ → ℝ × ℝ × ℝ) (G : ℕ → Ω → κ → ℝ × ℝ × ℝ)
    (hp : ∀ᶠ n in Filter.atTop, 0 ≤ r n ∧
      ∀ j, separated (r n) (F j).1 (F j).2.1 ∧ separated (r n) (F j).1 (F j).2.2 ∧
        separated (r n) (F j).2.1 (F j).2.2)
    (he : Filter.Tendsto (fun n => μ {ω | ¬ ∀ j, |(G n ω j).1-(F j).1| ≤ r n/2 ∧
        |(G n ω j).2.1-(F j).2.1| ≤ r n/2 ∧ |(G n ω j).2.2-(F j).2.2| ≤ r n/2})
      Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun n => μ {ω | unitD (decode (rowCall (r n) (G n ω))) ≠
      unitD (decode (rowCall 0 F))}) Filter.atTop (nhds 0) := by
  sorry

theorem endpoint_order (a x y : ℕ) (h : a < x ∨ x < a) :
    ((a < x ∧ x < y) ∨ (y < x ∧ x < a)) ↔
      (if a < x then x < y else y < x) := by
  sorry

theorem end_characterization {σ : Type*} (f : σ → ℕ) (i : σ) :
    (¬ ∃ j k, f j < f i ∧ f i < f k) ↔
    (∀ j, f i ≤ f j) ∨ (∀ k, f k ≤ f i) := by
  sorry

theorem cherry_margin {α ι : Type*} [DecidableEq α] [Fintype ι] (U : TreeCode α ι)
    (a b c d : α) (hd : FourDistinct a b c d) (hc : Cherry U.side a b) :
    contrast (unitD U) a b c d ≤ -2 ∧ contrast (unitD U) a b d c ≤ -2 := by
  sorry

theorem cluster_formula {α ι : Type*} (U : TreeCode α ι) (i : ι) (a b r : α)
    (ha : U.side i a ≠ U.side i r) (hb : U.side i b ≠ U.side i r)
    (hw : ∀ j, U.side j a ≠ U.side j r → U.side j b ≠ U.side j r →
      ∀ x, U.side i x ≠ U.side i r → U.side j x ≠ U.side j r) (k : α) :
    (¬Supported U.side a b k r) ↔ U.side i k ≠ U.side i r := by
  sorry

theorem flat_parameters : ∃ g x₁ x₂ x₃ x₄ : ℝ,
    g ∈ Set.Ioo (0 : ℝ) 1 ∧ g ≠ 1/2 ∧
    x₁ ∈ Set.Ioo (0 : ℝ) 1 ∧ x₂ ∈ Set.Ioo (0 : ℝ) 1 ∧
    x₃ ∈ Set.Ioo (0 : ℝ) 1 ∧ x₄ ∈ Set.Ioo (0 : ℝ) 1 ∧
    1 - x₁ * ((1-g)^2*x₂ + g*(1-g)*(3-x₃) + g^2*x₄) = 0 := by
  sorry

theorem conflicting_limits (p q : ℕ → ℝ) (h : ∀ i, p i + q i ≤ 1)
    (hp : Filter.Tendsto p Filter.atTop (nhds 1))
    (hq : Filter.Tendsto q Filter.atTop (nhds 1)) : False := by
  sorry

theorem direction_conflict {α : Type*} (D : α → α → ℝ) (a b c d : α)
    (h : Tests D a b c d) : ¬ Tests D a c b d := by
  sorry

end CherryTestsChallenge
