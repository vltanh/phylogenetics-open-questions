module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Max
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.GCongr

public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Push

@[expose] public section

namespace ConfidenceQDS

def Distinct4 {α : Type*} (x y u v : α) : Prop :=
  x ≠ y ∧ x ≠ u ∧ x ≠ v ∧ y ≠ u ∧ y ≠ v ∧ u ≠ v

structure Five (n : ℕ) where
  a : Fin n
  b : Fin n
  r : Fin n
  s : Fin n
  t : Fin n
  ab : a ≠ b
  ar : a ≠ r
  as_ : a ≠ s
  at_ : a ≠ t
  br : b ≠ r
  bs : b ≠ s
  bt : b ≠ t
  rs : r ≠ s
  rt : r ≠ t
  st : s ≠ t

/-- `xy|uv` is the displayed quartet of the rank caterpillar. -/
def Together {n : ℕ} (rank : Fin n → ℕ) (x y u v : Fin n) : Prop :=
  (rank x < rank u ∧ rank x < rank v ∧ rank y < rank u ∧ rank y < rank v) ∨
  (rank u < rank x ∧ rank u < rank y ∧ rank v < rank x ∧ rank v < rank y)

/-- One ordered completion.  Summing both orders of the other two leaves gives
the factor 2 in Rhodes's QDS separation distance. -/
noncomputable def contribution {n : ℕ} (W : Finset (Fin n) → ℝ)
    (rank : Fin n → ℕ) (x y u v : Fin n) : ℝ := by
  letI : Decidable (Distinct4 x y u v ∧ ¬ Together rank x y u v) := by
    unfold Distinct4 Together
    infer_instance
  exact if Distinct4 x y u v ∧ ¬ Together rank x y u v then W {x, y, u, v} else 0

/-- The separation part of QDS.  The omitted `2*n-4` is common to all
off-diagonal entries and cancels in every cherry four-point equality. -/
noncomputable def distance {n : ℕ} (W : Finset (Fin n) → ℝ)
    (rank : Fin n → ℕ) (x y : Fin n) : ℝ :=
  ∑ u : Fin n, ∑ v : Fin n, contribution W rank x y u v

def IsFirstCherry {n : ℕ} (rank : Fin n → ℕ) (a b : Fin n) : Prop :=
  a ≠ b ∧ ∀ x, x ≠ a → x ≠ b → rank a < rank x ∧ rank b < rank x

/-- A necessary condition for the distance to be additive on each input
caterpillar, allowing arbitrary real pendant-edge corrections. -/
def UniversalCherryAdditivity {n : ℕ} (W : Finset (Fin n) → ℝ) : Prop :=
  ∀ rank : Fin n → ℕ, Function.Injective rank →
    ∀ a b c d : Fin n, Distinct4 a b c d → IsFirstCherry rank a b →
      distance W rank a c + distance W rank b d =
        distance W rank a d + distance W rank b c

def UniformOnQuartets {n : ℕ} (W : Finset (Fin n) → ℝ) : Prop :=
  ∀ S T : Finset (Fin n), S.card = 4 → T.card = 4 → W S = W T

/-- Put a,b first and t,r,s last, with the other taxa in numeric order. -/
def rankOne {n : ℕ} (F : Five n) (x : Fin n) : ℕ :=
  if x = F.a then 0 else if x = F.b then 1 else
  if x = F.r then n + 3 else if x = F.s then n + 4 else
  if x = F.t then n + 2 else x.val + 2

/-- Put a,b first and s,r,t last, with the other taxa in numeric order. -/
def rankTwo {n : ℕ} (F : Five n) (x : Fin n) : ℕ :=
  if x = F.a then 0 else if x = F.b then 1 else
  if x = F.r then n + 3 else if x = F.s then n + 2 else
  if x = F.t then n + 4 else x.val + 2

noncomputable def cherryDefect {n : ℕ} (W : Finset (Fin n) → ℝ)
    (rank : Fin n → ℕ) (F : Five n) : ℝ :=
  distance W rank F.a F.r + distance W rank F.b F.s -
    distance W rank F.a F.s - distance W rank F.b F.r

/-- The quartet on 1235 receives weight t on the caterpillar in numeric order. -/
noncomputable def exampleWeight (t : ℝ) (Q : Finset (Fin 6)) : ℝ :=
  if Q = {1, 2, 3, 5} then t else 1

noncomputable def exampleDistance (t : ℝ) (x y : Fin 6) : ℝ :=
  if x = y then 0 else distance (exampleWeight t) Fin.val x y + 8

def pairAt (k : Fin 15) : Fin 6 × Fin 6 :=
  ![(0,1), (0,2), (0,3), (0,4), (0,5),
    (1,2), (1,3), (1,4), (1,5), (2,3),
    (2,4), (2,5), (3,4), (3,5), (4,5)] k

noncomputable def njCriterion (t : ℝ) (k : Fin 15) : ℝ :=
  let x := (pairAt k).1
  let y := (pairAt k).2
  4 * exampleDistance t x y -
    (∑ z : Fin 6, exampleDistance t x z) -
    (∑ z : Fin 6, exampleDistance t y z)

def IsNJMinimum (t : ℝ) (k : Fin 15) : Prop :=
  ∀ j : Fin 15, njCriterion t k ≤ njCriterion t j

noncomputable def normalizedDistance (t : ℝ) (x y : Fin 6) : ℝ :=
  if x = y then 0 else
    distance (fun Q => exampleWeight t Q / t) Fin.val x y + 8

noncomputable def normalizedCriterion (t : ℝ) (k : Fin 15) : ℝ :=
  let x := (pairAt k).1
  let y := (pairAt k).2
  4 * normalizedDistance t x y -
    (∑ z : Fin 6, normalizedDistance t x z) -
    (∑ z : Fin 6, normalizedDistance t y z)

def IsNormalizedMinimum (t : ℝ) (k : Fin 15) : Prop :=
  ∀ j : Fin 15, normalizedCriterion t k ≤ normalizedCriterion t j


noncomputable def criterionTable (t : ℝ) : Fin 15 → ℝ :=
  ![-4*t-124, -4*t-100, -4*t-84, -80, -4*t-76,
    -8*t-96, -88, -4*t-76, -80, -96,
    -4*t-84, -88, -4*t-100, -8*t-96, -4*t-124]


/-- A slot is the direct report, or an external taxon and an omitted leaf. -/
abbrev Slot (E : Type*) := Option (E × Fin 4)

abbrev Placement := Option (Fin 4)

/-- Labels 0, 1 and 2 pair leaf 0 with 1, 2 and 3 respectively. -/
def mate (q : Fin 3) (i : Fin 4) : Fin 4 :=
  ![![1,0,3,2], ![2,3,0,1], ![3,2,1,0]] q i

/-- A central attachment retains the target cherries. A pendant attachment
pairs the external leaf with its neighbor and retains the opposite cherry. -/
def cherryPair (q : Fin 3) (p : Placement) (i j : Option (Fin 4)) : Bool :=
  match i, j with
  | none, none => false
  | none, some x | some x, none => p == some x
  | some x, some y => (mate q x == y) && (p != some x) && (p != some y)

/-- After deleting the external taxon, a surviving cherry determines the quartet. -/
def displaysTarget (q : Fin 3) (p : Placement) (r : Fin 3) : Prop :=
  ∃ i : Fin 4, cherryPair q p (some i) (some (mate r i)) = true

/-- After deleting i, the external leaf pairs with j if they are a cherry
or the remaining target pair is a cherry. -/
def displaysPartner (q : Fin 3) (p : Placement) (i j : Fin 4) : Prop :=
  i ≠ j ∧ (cherryPair q p none (some j) = true ∨
    ∃ a b : Fin 4, Distinct4 i j a b ∧ cherryPair q p (some a) (some b) = true)

def partner (q : Fin 3) (p : Placement) (i : Fin 4) : Fin 4 :=
  match p with
  | none => mate q i
  | some x => if x = i then mate q i else x

def neighborhood {E : Type*} (q : Fin 3) (a : E → Placement) : Slot E → Fin 4
  | none => q.castSucc
  | some (e,i) => partner q (a e) i

noncomputable section

def mismatch {α : Type*} [DecidableEq α] (w : ℝ) (x y : α) : ℝ :=
  if x = y then 0 else w

def blockLoss {E : Type*} (w : Slot E → ℝ) (y : Slot E → Fin 4)
    (q : Fin 3) (e : E) (p : Placement) : ℝ :=
  ∑ i : Fin 4, mismatch (w (some (e,i))) (y (some (e,i))) (partner q p i)

def groupCost {E : Type*} (w : Slot E → ℝ) (y : Slot E → Fin 4)
    (q : Fin 3) (a : E → Placement) : Option E → ℝ
  | none => mismatch (w none) (y none) q.castSucc
  | some e => blockLoss w y q e (a e)

def totalLoss {E : Type*} [Fintype E] (w : Slot E → ℝ) (y : Slot E → Fin 4)
    (q : Fin 3) (a : E → Placement) : ℝ :=
  ∑ g, groupCost w y q a g

def localScore {E : Type*} [Fintype E] (w : Slot E → ℝ) (y : Slot E → Fin 4)
    (q : Fin 3) : ℝ :=
  mismatch (w none) (y none) q.castSucc +
    ∑ e, Finset.univ.inf' Finset.univ_nonempty (blockLoss w y q e)

def IsMinimum {E : Type*} [Fintype E] (w : Slot E → ℝ) (y : Slot E → Fin 4)
    (q : Fin 3) : Prop :=
  ∀ r, localScore w y q ≤ localScore w y r

def floorWeight {E : Type*} (w : Slot E → ℝ) : Option E → ℝ
  | none => w none
  | some e => Finset.univ.inf' Finset.univ_nonempty (fun i => w (some (e,i)))

def splitMass {E : Type*} [Fintype E] (w : Slot E → ℝ) (s : Option E → Bool)
    (b : Bool) : ℝ :=
  ∑ g, if s g = b then floorWeight w g else 0

def Separable {E : Type*} [Fintype E] (w : Slot E → ℝ) (B : ℝ) : Prop :=
  ∀ s : Option E → Bool, B < splitMass w s true ∨ B < splitMass w s false

def reportLoss {A : Type*} [Fintype A] (w : A → ℝ) (y q : A → Fin 3) : ℝ :=
  ∑ a, mismatch (w a) (y a) (q a)

/-- Reindex a global quartet call by its local partner label. -/
def localView {A E : Type*} (index : Slot E → A) (label : Slot E → Fin 3 → Fin 4)
    (z : A → Fin 3) : Slot E → Fin 4 :=
  fun i => label i (z (index i))

def separates {X : Type*} (o : Fin 4 → X) (q : Fin 3) (x y : X) : Prop :=
  ∃ i j : Fin 4, o i = x ∧ o j = y ∧ i ≠ j ∧ mate q i ≠ j

/-- Original QDS normalization on a list of quartet resolutions. -/
def quartetMatrix {A X : Type*} [Fintype A] [Fintype X] [DecidableEq X]
    (o : A → Fin 4 → X) (q : A → Fin 3) (x y : X) : ℝ := by
  classical
  exact if x = y then 0 else
    2 * (∑ a, if separates (o a) (q a) x y then (1 : ℝ) else 0) +
      2 * (Fintype.card X : ℝ) - 4

end

/-- Increasing four-tuples on a catalogue of k+3 labels. -/
abbrev OrderedQuad (k : ℕ) := {p : Fin (k+3) × Fin (k+3) × Fin (k+3) × Fin (k+3) //
  p.1 < p.2.1 ∧ p.2.1 < p.2.2.1 ∧ p.2.2.1 < p.2.2.2}

def reversedEnd (k : ℕ) (x : Fin (k+3)) : ℕ :=
  if x.val < k then x.val else k + (k + 2 - x.val)

def rankQuartet {k : ℕ} (rank : Fin (k+3) → ℕ) (p : OrderedQuad k) : Fin 3 := by
  let a := p.val.1
  let b := p.val.2.1
  let c := p.val.2.2.1
  let d := p.val.2.2.2
  letI : Decidable (Together rank a b c d) := by unfold Together; infer_instance
  letI : Decidable (Together rank a c b d) := by unfold Together; infer_instance
  exact if Together rank a b c d then 0 else if Together rank a c b d then 1 else 2

def endQuad {k : ℕ} (i : Fin k) : OrderedQuad k :=
  ⟨(⟨i.val, Nat.lt_succ_of_lt (Nat.lt_succ_of_lt (Nat.lt_succ_of_lt i.isLt))⟩,
    ⟨k, Nat.lt_succ_of_lt (Nat.lt_succ_of_lt (Nat.lt_succ_self k))⟩,
    ⟨k+1, Nat.lt_succ_of_lt (Nat.lt_succ_self (k+1))⟩, ⟨k+2, Nat.lt_succ_self (k+2)⟩),
    i.isLt, Nat.lt_succ_self k, Nat.lt_succ_self (k+1)⟩

end ConfidenceQDS

open scoped BigOperators
open ConfidenceQDS
noncomputable section
namespace ConfidenceQDSChallenge

set_option linter.unusedSectionVars false
set_option warningAsError false

section

theorem five_leaf_coverage :
    ∀ a b c d : Option (Fin 4), Distinct4 a b c d →
      ∃ (q : Fin 3) (p : Placement), cherryPair q p a b = true ∧ cherryPair q p c d = true := by
  sorry

theorem five_leaf_realization :
    ∀ (q : Fin 3) (p : Placement), ∃ a b c d : Option (Fin 4),
      Distinct4 a b c d ∧ cherryPair q p a b = true ∧ cherryPair q p c d = true := by
  sorry

theorem target_after_deletion :
    ∀ (q : Fin 3) (p : Placement) (r : Fin 3), displaysTarget q p r ↔ q = r := by
  sorry

theorem partner_after_deletion :
    ∀ (q : Fin 3) (p : Placement) (i j : Fin 4),
      displaysPartner q p i j ↔ partner q p i = j := by
  sorry

theorem partner_distinct :
    ∀ (q : Fin 3) (p : Placement) (i : Fin 4), partner q p i ≠ i := by
  sorry

theorem neighborhood_from_cherries {E : Type*} (q : Fin 3) (y : Slot E → Fin 4)
    (hd : y none = q.castSucc)
    (hc : ∀ e, ∃ (s : Fin 3) (p : Placement), displaysTarget s p q ∧
      ∀ i, displaysPartner s p i (y (some (e,i)))) :
    ∃ a : E → Placement, y = neighborhood q a := by
  sorry

theorem loss_by_slot {E : Type*} [Fintype E] (w : Slot E → ℝ) (y : Slot E → Fin 4)
    (q : Fin 3) (a : E → Placement) :
    totalLoss w y q a = ∑ s, mismatch (w s) (y s) (neighborhood q a s) := by
  sorry

theorem score_le_loss {E : Type*} [Fintype E] (w : Slot E → ℝ) (y : Slot E → Fin 4)
    (q : Fin 3) (a : E → Placement) : localScore w y q ≤ totalLoss w y q a := by
  sorry

theorem score_attained {E : Type*} [Fintype E] (w : Slot E → ℝ) (y : Slot E → Fin 4)
    (q : Fin 3) : ∃ a : E → Placement, totalLoss w y q a = localScore w y q := by
  sorry

theorem minimum_exists {E : Type*} [Fintype E] (w : Slot E → ℝ) (y : Slot E → Fin 4) :
    ∃ q, IsMinimum w y q := by
  sorry

theorem placement_difference :
    ∀ (q r : Fin 3) (p t : Placement), q ≠ r →
      ∃ i : Fin 4, partner q p i ≠ partner r t i := by
  sorry

theorem single_difference :
    ∀ (q r : Fin 3) (x i : Fin 4), q ≠ r →
      (partner q (some x) i ≠ partner r (some x) i ↔ i = x) := by
  sorry

theorem floor_attained {E : Type*} (w : Slot E → ℝ) :
    ∃ i : E → Fin 4, ∀ e, w (some (e, i e)) = floorWeight w (some e) := by
  sorry

theorem group_nonneg {E : Type*} (w : Slot E → ℝ) (hw : ∀ j, 0 ≤ w j)
    (y : Slot E → Fin 4) (q : Fin 3) (a : E → Placement) (g : Option E) :
    0 ≤ groupCost w y q a g := by
  sorry

theorem group_difference {E : Type*} (w : Slot E → ℝ) (hw : ∀ j, 0 ≤ w j)
    (y : Slot E → Fin 4) (q r : Fin 3) (hne : q ≠ r) (a b : E → Placement)
    (g : Option E) :
    floorWeight w g ≤ groupCost w y q a g ∨ floorWeight w g ≤ groupCost w y r b g := by
  sorry

theorem budget_implies_unique {E : Type*} [Fintype E] (w : Slot E → ℝ)
    (hw : ∀ j, 0 ≤ w j) (B : ℝ) (hs : Separable w B) (y : Slot E → Fin 4)
    (q r : Fin 3) (hq : localScore w y q ≤ B) (hr : localScore w y r ≤ B) : q = r := by
  sorry

theorem split_witness {E : Type*} [Fintype E] (w : Slot E → ℝ)
    (q r : Fin 3) (hne : q ≠ r) (s : Option E → Bool) :
    ∃ (a : E → Placement) (y : Slot E → Fin 4),
      totalLoss w y q a = splitMass w s true ∧ totalLoss w y r a = splitMass w s false ∧
      y none < 3 ∧ ∀ e i, y (some (e,i)) ≠ i := by
  sorry

theorem exact_budget_criterion {E : Type*} [Fintype E] (w : Slot E → ℝ)
    (hw : ∀ j, 0 ≤ w j) (B : ℝ) :
    Separable w B ↔
      ∀ (y : Slot E → Fin 4) (q r : Fin 3),
        localScore w y q ≤ B → localScore w y r ≤ B → q = r := by
  sorry

theorem half_mass {E : Type*} [Fintype E] (w : Slot E → ℝ) (B : ℝ)
    (h : 2 * B < ∑ g, floorWeight w g) : Separable w B := by
  sorry

theorem unit_mass {E : Type*} [Fintype E] :
    (∑ g : Option E, floorWeight (fun _ => 1) g) = (Fintype.card E : ℝ) + 1 := by
  sorry

theorem decode_budget {E : Type*} [Fintype E] (w : Slot E → ℝ) (hw : ∀ j, 0 ≤ w j)
    (y : Slot E → Fin 4) (q : Fin 3) (a : E → Placement) (B : ℝ)
    (hs : Separable w B) (hb : totalLoss w y q a ≤ B)
    (r : Fin 3) (hr : IsMinimum w y r) : r = q := by
  sorry

theorem restrict_loss {A E : Type*} [Fintype A] [Fintype E] (w : A → ℝ)
    (hw : ∀ j, 0 ≤ w j) (index : Slot E → A) (hi : Function.Injective index)
    (label : Slot E → Fin 3 → Fin 4) (y z : A → Fin 3) (q : Fin 3) (a : E → Placement)
    (ht : localView index label z = neighborhood q a) :
    totalLoss (w ∘ index) (localView index label y) q a ≤ reportLoss w y z := by
  sorry

theorem matrix_recovery {A E X : Type*} [Fintype A] [Fintype E] [Fintype X] [DecidableEq X]
    (o : A → Fin 4 → X) (w : A → ℝ) (hw : ∀ j, 0 ≤ w j)
    (index : A → Slot E → A) (hi : ∀ t, Function.Injective (index t))
    (label : A → Slot E → Fin 3 → Fin 4)
    (y z r : A → Fin 3) (a : A → E → Placement) (B : ℝ)
    (ht : ∀ t, localView (index t) (label t) z = neighborhood (z t) (a t))
    (hs : ∀ t, Separable (w ∘ index t) B) (hb : reportLoss w y z ≤ B)
    (hr : ∀ t, IsMinimum (w ∘ index t) (localView (index t) (label t) y) (r t)) :
    r = z ∧ quartetMatrix o r = quartetMatrix o z := by
  sorry

theorem unweighted_recovery {A E X : Type*} [Fintype A] [Fintype E] [Fintype X] [DecidableEq X]
    (o : A → Fin 4 → X) (index : A → Slot E → A) (hi : ∀ t, Function.Injective (index t))
    (label : A → Slot E → Fin 3 → Fin 4)
    (y z r : A → Fin 3) (a : A → E → Placement)
    (ht : ∀ t, localView (index t) (label t) z = neighborhood (z t) (a t))
    (hb : 2 * reportLoss (fun _ => 1) y z < (Fintype.card E : ℝ) + 1)
    (hr : ∀ t, IsMinimum (fun _ => 1) (localView (index t) (label t) y) (r t)) :
    r = z ∧ quartetMatrix o r = quartetMatrix o z := by
  sorry

theorem tree_recovery {A E X : Type*} [Fintype A] [Fintype E] [Fintype X] [DecidableEq X]
    (o : A → Fin 4 → X) (w : A → ℝ) (hw : ∀ j, 0 ≤ w j)
    (index : A → Slot E → A) (hi : ∀ t, Function.Injective (index t))
    (label : A → Slot E → Fin 3 → Fin 4) (y z r : A → Fin 3) (B : ℝ)
    (hd : ∀ t, localView (index t) (label t) z none = (z t).castSucc)
    (hc : ∀ t e, ∃ (s : Fin 3) (p : Placement), displaysTarget s p (z t) ∧
      ∀ i, displaysPartner s p i (localView (index t) (label t) z (some (e,i))))
    (hs : ∀ t, 2 * B < ∑ g, floorWeight (w ∘ index t) g)
    (hb : reportLoss w y z ≤ B)
    (hr : ∀ t, IsMinimum (w ∘ index t) (localView (index t) (label t) y) (r t)) :
    r = z ∧ quartetMatrix o r = quartetMatrix o z := by
  sorry

theorem certificate {A E : Type*} [Fintype A] [Fintype E] (w : A → ℝ)
    (hw : ∀ j, 0 ≤ w j) (index : A → Slot E → A) (hi : ∀ t, Function.Injective (index t))
    (label : A → Slot E → Fin 3 → Fin 4)
    (y z r : A → Fin 3) (a : A → E → Placement)
    (ht : ∀ t, localView (index t) (label t) z = neighborhood (z t) (a t))
    (hc : ∀ t q, q ≠ r t → reportLoss w y r <
      localScore (w ∘ index t) (localView (index t) (label t) y) q)
    (hne : z ≠ r) : reportLoss w y r < reportLoss w y z := by
  sorry

theorem strict_certificate {E : Type*} [Fintype E] (w : Slot E → ℝ)
    (hw : ∀ j, 0 ≤ w j) (B : ℝ) (hs : Separable w B)
    (y : Slot E → Fin 4) (q : Fin 3) (a : E → Placement)
    (hb : totalLoss w y q a ≤ B) (r : Fin 3) (hne : r ≠ q) :
    B < localScore w y r := by
  sorry

theorem reversed_injective (k : ℕ) : Function.Injective (reversedEnd k) := by
  sorry

theorem ordered_pairings {k : ℕ} (p : OrderedQuad k) :
    rankQuartet Fin.val p = 0 ∧
    rankQuartet (reversedEnd k) p = if p.val.2.1.val < k then 0 else 2 := by
  sorry

theorem reversed_difference {k : ℕ} (p : OrderedQuad k) :
    rankQuartet Fin.val p ≠ rankQuartet (reversedEnd k) p ↔
      p ∈ Finset.univ.image (endQuad (k := k)) := by
  sorry

theorem end_count (k : ℕ) :
    (Finset.univ.image (endQuad (k := k))).card = k := by
  sorry

theorem midpoint_table (k : ℕ) (hk : 0 < k) :
    (rankQuartet Fin.val : OrderedQuad k → Fin 3) ≠ rankQuartet (reversedEnd k) ∧
    ∃ y : OrderedQuad k → Fin 3,
      reportLoss (fun _ => 1) y (rankQuartet Fin.val) = (↑(k/2 : ℕ) : ℝ) ∧
      reportLoss (fun _ => 1) y (rankQuartet (reversedEnd k)) = (↑(k - k/2 : ℕ) : ℝ) := by
  sorry

end

section

variable {n : ℕ}

theorem rankOne_injective (F : Five n) : Function.Injective (rankOne F) := by
  sorry

theorem rankTwo_injective (F : Five n) : Function.Injective (rankTwo F) := by
  sorry

theorem rankOne_first (F : Five n) : IsFirstCherry (rankOne F) F.a F.b := by
  sorry

theorem rankTwo_first (F : Five n) : IsFirstCherry (rankTwo F) F.a F.b := by
  sorry

theorem local_defect_identity (W : Finset (Fin n) → ℝ) (F : Five n) :
    cherryDefect W (rankTwo F) F - cherryDefect W (rankOne F) F =
      2 * (W {F.a, F.r, F.s, F.t} - W {F.b, F.r, F.s, F.t}) := by
  sorry

theorem local_exchange (W : Finset (Fin n) → ℝ)
    (h : UniversalCherryAdditivity W) (F : Five n) :
    W {F.a, F.r, F.s, F.t} = W {F.b, F.r, F.s, F.t} := by
  sorry

theorem local_witness (W : Finset (Fin n) → ℝ) (F : Five n)
    (hne : W {F.a, F.r, F.s, F.t} ≠ W {F.b, F.r, F.s, F.t}) :
    cherryDefect W (rankOne F) F ≠ 0 ∨ cherryDefect W (rankTwo F) F ≠ 0 := by
  sorry

theorem exchange_connects (W : Finset (Fin n) → ℝ)
    (hex : ∀ R : Finset (Fin n), R.card = 3 →
      ∀ a b : Fin n, a ∉ R → b ∉ R → W (insert a R) = W (insert b R)) :
    UniformOnQuartets W := by
  sorry

theorem exchange_from_five (W : Finset (Fin n) → ℝ)
    (hex : ∀ F : Five n, W {F.a,F.r,F.s,F.t} = W {F.b,F.r,F.s,F.t}) :
    UniformOnQuartets W := by
  sorry

theorem universal_rigidity (W : Finset (Fin n) → ℝ)
    (h : UniversalCherryAdditivity W) : UniformOnQuartets W := by
  sorry

theorem uniform_iff_switches (W : Finset (Fin n) → ℝ) :
    UniformOnQuartets W ↔ ∀ F : Five n,
      cherryDefect W (rankTwo F) F - cherryDefect W (rankOne F) F = 0 := by
  sorry

theorem nonuniform_has_caterpillar_witness (W : Finset (Fin n) → ℝ)
    (h : ¬ UniformOnQuartets W) :
    ∃ F : Five n,
      cherryDefect W (rankOne F) F ≠ 0 ∨ cherryDefect W (rankTwo F) F ≠ 0 := by
  sorry

theorem pendant_corrections_cancel {α : Type*} (d : α → α → ℝ) (h : α → ℝ)
    (a b r s : α) :
    ((d a r + h a + h r) + (d b s + h b + h s) -
      (d a s + h a + h s) - (d b r + h b + h r)) =
      d a r + d b s - d a s - d b r := by
  sorry

end

section

theorem nj_table (t : ℝ) (k : Fin 15) : njCriterion t k = criterionTable t k := by
  sorry

theorem nj_minimum_below (t : ℝ) (ht : 0 < t) (h7 : t < 7) (k : Fin 15) :
    IsNJMinimum t k ↔ k = 0 ∨ k = 14 := by
  sorry

theorem nj_minimum_tie (k : Fin 15) :
    IsNJMinimum 7 k ↔ k = 0 ∨ k = 5 ∨ k = 13 ∨ k = 14 := by
  sorry

theorem nj_minimum_above (t : ℝ) (ht : 7 < t) (k : Fin 15) :
    IsNJMinimum t k ↔ k = 5 ∨ k = 13 := by
  sorry

theorem wrong_pairs_are_noncherries (k : Fin 15) (h : k = 5 ∨ k = 13) :
    pairAt k ≠ (0,1) ∧ pairAt k ≠ (4,5) := by
  sorry

theorem example_weights_positive (t : ℝ) (ht : 0 < t) (Q : Finset (Fin 6)) :
    0 < exampleWeight t Q := by
  sorry

theorem normalized_weights_valid (t : ℝ) (ht : 7 < t) (Q : Finset (Fin 6)) :
    0 < exampleWeight t Q / t ∧ exampleWeight t Q / t ≤ 1 := by
  sorry

theorem normalized_criterion_formula (t : ℝ) (ht : t ≠ 0) (k : Fin 15) :
    normalizedCriterion t k = (njCriterion t k + 48) / t - 48 := by
  sorry

theorem normalized_minimum_iff (t : ℝ) (ht : 0 < t) (k : Fin 15) :
    IsNormalizedMinimum t k ↔ IsNJMinimum t k := by
  sorry

theorem normalized_wrong_first_merge (t : ℝ) (ht : 7 < t) (k : Fin 15) :
    IsNormalizedMinimum t k ↔ k = 5 ∨ k = 13 := by
  sorry

end

end ConfidenceQDSChallenge
