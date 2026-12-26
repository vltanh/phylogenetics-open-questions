import Mathlib

noncomputable section
open scoped BigOperators List Classical

/- Independent specification: no proof-library imports. -/

-- BEGIN SHARED DEFINITIONS
namespace TrivialAlignment

abbrev Column (n : ℕ) (α : Type*) := Fin (n + 1) → Option α
abbrev Alignment (n : ℕ) (α : Type*) := List (Column n α)

def wordWeight {α : Type*} (π : α → ℝ) (w : List α) : ℝ :=
  (w.map π).prod

def row {n : ℕ} {α : Type*} (A : Alignment n α) (i : Fin (n + 1)) : List α :=
  A.filterMap (fun c => c i)

def Realizes {n : ℕ} {α : Type*} (A : Alignment n α)
    (input : Fin (n + 1) → List α) : Prop := ∀ i, row A i = input i

def Common {n : ℕ} {α : Type*} (input : Fin (n + 1) → List α) (w : List α) : Prop :=
  ∀ i, input i <+ w

def columnSupport {n : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (c : Column n α) : Finset α :=
  Finset.univ.filter (fun a => ∃ i, c i = some a)

def columnLetters {n : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (c : Column n α) : List α := (columnSupport c).toList

def expand {n : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (A : Alignment n α) : List α := A.flatMap columnLetters

def columnBound {n : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (π : α → ℝ) (c : Column n α) : ℝ := ∏ a ∈ columnSupport c, π a

/-- The actual probability of a column when every tree edge has length zero:
one root state with law π is shared by all leaves, and missing entries impose
no restriction.  In particular an all-gap column has probability one. -/
def zeroMass {n : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (π : α → ℝ) (c : Column n α) : ℝ :=
  ∑ a, if (∀ i, c i = none ∨ c i = some a) then π a else 0

def zeroLikelihood {n : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (π : α → ℝ) (A : Alignment n α) : ℝ := (A.map (zeroMass π)).prod

end TrivialAlignment

namespace TrivialAlignment

/-- A labelling of partition components fits every observed row of the column. -/
def ColumnCompatible {n : ℕ} {α κ : Type*}
    (component : Fin (n + 1) → κ) (c : Column n α) (state : κ → α) : Prop :=
  ∀ i, c i = none ∨ c i = some (state (component i))

/-- The observations in one component allow this component state. -/
def componentAllows {n : ℕ} {α κ : Type*}
    (component : Fin (n + 1) → κ) (c : Column n α) (k : κ) (a : α) : Prop :=
  ∀ i, component i = k → c i = none ∨ c i = some a

/-- Marginal mass of the observations belonging to one iid-labelled component. -/
def componentFactor {n : ℕ} {α κ : Type*} [Fintype α]
    (π : α → ℝ) (component : Fin (n + 1) → κ) (c : Column n α) (k : κ) : ℝ := by
  classical
  exact ∑ a, if componentAllows component c k a then π a else 0

/-- Components that contain at least one observed, nonmissing row. -/
def observedComponents {n : ℕ} {α κ : Type*} [Fintype κ]
    (component : Fin (n + 1) → κ) (c : Column n α) : Finset κ := by
  classical
  exact Finset.univ.filter (fun k => ∃ i a, component i = k ∧ c i = some a)

/-- Actual finite iid partition experiment: independently assign each component
a state with mass π, and sum the weights of all compatible assignments. -/
def partitionMass {n : ℕ} {α κ : Type*} [Fintype α] [Fintype κ]
    (π : α → ℝ) (component : Fin (n + 1) → κ) (c : Column n α) : ℝ := by
  classical
  exact ∑ state : κ → α,
    if ColumnCompatible component c state then ∏ k, π (state k) else 0

/-- A finite mixture of actual iid-labelled partition experiments. -/
def forestMixture {n : ℕ} {α κ H : Type*}
    [Fintype α] [Fintype κ] [Fintype H]
    (π : α → ℝ) (weight : H → ℝ)
    (component : H → Fin (n + 1) → κ) (c : Column n α) : ℝ :=
  ∑ h, weight h * partitionMass π (component h) c

end TrivialAlignment

namespace TrivialAlignment

/-- Consume exactly the current head when it agrees with the next supersequence letter. -/
def consumeLetter {α : Type*} [DecidableEq α] (a : α) : List α → List α
  | [] => []
  | b :: w => if b = a then w else b :: w

def afterLetter {n : ℕ} {α : Type*} [DecidableEq α]
    (input : Fin (n + 1) → List α) (a : α) : Fin (n + 1) → List α :=
  fun i => consumeLetter a (input i)

def greedyColumn {n : ℕ} {α : Type*} [DecidableEq α]
    (input : Fin (n + 1) → List α) (a : α) : Column n α :=
  fun i => match input i with
    | [] => none
    | b :: _ => if b = a then some a else none

/-- Each supersequence letter supplies one actual alignment column.
Unused letters are all-gap columns and are allowed by the model. -/
def greedyAlignment {n : ℕ} {α : Type*} [DecidableEq α]
    (input : Fin (n + 1) → List α) : List α → Alignment n α
  | [] => []
  | a :: w => greedyColumn input a :: greedyAlignment (afterLetter input a) w

/-- Enforce the usual no-empty-column convention without changing any row. -/
def removeGapColumns {n : ℕ} {α : Type*} [DecidableEq α] :
    Alignment n α → Alignment n α
  | [] => []
  | c :: A => if (∃ i, c i ≠ none) then c :: removeGapColumns A else removeGapColumns A

end TrivialAlignment

namespace TrivialAlignment

/-- Independent columns, each given its actual finite partition mixture.
The parameters may depend on the column occurrence; shared-parameter models are special
cases of this larger class. -/
def forestLikelihoodFrom {n : ℕ} {α κ H : Type*}
    [Fintype α] [Fintype κ] [Fintype H]
    (π : α → ℝ) (weight : ℕ → H → ℝ)
    (component : ℕ → H → Fin (n + 1) → κ) : ℕ → Alignment n α → ℝ
  | _, [] => 1
  | j, c :: A => forestMixture π (weight j) (component j) c *
      forestLikelihoodFrom π weight component (j + 1) A

def forestLikelihood {n : ℕ} {α κ H : Type*}
    [Fintype α] [Fintype κ] [Fintype H]
    (π : α → ℝ) (weight : ℕ → H → ℝ)
    (component : ℕ → H → Fin (n + 1) → κ)
    (A : Alignment n α) : ℝ := forestLikelihoodFrom π weight component 0 A

/-- Columns paired with their occurrence indices, including repeated patterns. -/
def indexedColumns {n : ℕ} {α : Type*} : ℕ → Alignment n α →
    List (ℕ × Column n α)
  | _, [] => []
  | j, c :: A => (j, c) :: indexedColumns (j + 1) A

def BestCommon {n : ℕ} {α : Type*} (π : α → ℝ)
    (input : Fin (n + 1) → List α) (w : List α) : Prop :=
  Common input w ∧ ∀ z, Common input z → wordWeight π z ≤ wordWeight π w

/-- K80 transition probability in terms of its two nontrivial exponential
eigenvalues; the continuous-time interpretation is cited background. -/
def k80Transition (x y : ℝ) : ℝ := 1 / 4 + x / 4 - y / 2

end TrivialAlignment
-- END SHARED DEFINITIONS

namespace TrivialAlignmentChallenge

open TrivialAlignment

theorem iid_assignment_weights_sum {α κ : Type*} [Fintype α] [Fintype κ]
    (π : α → ℝ) (hsum : ∑ a, π a = 1) :
    (∑ state : κ → α, ∏ k, π (state k)) = 1 := by
  sorry

theorem partitionMass_factorization {n : ℕ} {α κ : Type*}
    [Fintype α] [Fintype κ]
    (π : α → ℝ) (component : Fin (n + 1) → κ) (c : Column n α) :
    partitionMass π component c = ∏ k, componentFactor π component c k := by
  sorry

theorem partitionMass_compatible_formula {n : ℕ} {α κ : Type*}
    [Fintype α] [Fintype κ]
    (π : α → ℝ) (hsum : ∑ a, π a = 1)
    (component : Fin (n + 1) → κ) (c : Column n α)
    (state : κ → α) (hc : ColumnCompatible component c state) :
    partitionMass π component c =
      ∏ k ∈ observedComponents component c, π (state k) := by
  sorry

theorem partitionMass_eq_zero_of_incompatible {n : ℕ} {α κ : Type*}
    [Fintype α] [Fintype κ]
    (π : α → ℝ) (component : Fin (n + 1) → κ) (c : Column n α)
    (h : ¬∃ state, ColumnCompatible component c state) :
    partitionMass π component c = 0 := by
  sorry

theorem partitionMass_le_columnBound {n : ℕ} {α κ : Type*}
    [Fintype α] [DecidableEq α] [Fintype κ]
    (π : α → ℝ) (hπ : ∀ a, 0 ≤ π a) (hsum : ∑ a, π a = 1)
    (component : Fin (n + 1) → κ) (c : Column n α) :
    partitionMass π component c ≤ columnBound π c := by
  sorry

theorem forestMixture_le_columnBound {n : ℕ} {α κ H : Type*}
    [Fintype α] [DecidableEq α] [Fintype κ] [Fintype H]
    (π : α → ℝ) (hπ : ∀ a, 0 ≤ π a) (hsum : ∑ a, π a = 1)
    (weight : H → ℝ) (hw : ∀ h, 0 ≤ weight h) (hweight : ∑ h, weight h = 1)
    (component : H → Fin (n + 1) → κ) (c : Column n α) :
    forestMixture π weight component c ≤ columnBound π c := by
  sorry

theorem partitionMass_eq_columnBound_iff {n : ℕ} {α κ : Type*}
    [Fintype α] [DecidableEq α] [Fintype κ]
    (π : α → ℝ) (hπ0 : ∀ a, 0 < π a) (hπ1 : ∀ a, π a < 1)
    (hsum : ∑ a, π a = 1)
    (component : Fin (n + 1) → κ) (c : Column n α) :
    partitionMass π component c = columnBound π c ↔
      ∃ state, ColumnCompatible component c state ∧
        Set.InjOn state (observedComponents component c) := by
  sorry

theorem zeroMass_eq_partitionMass {n : ℕ} {α : Type*}
    [Fintype α] [DecidableEq α] (π : α → ℝ) (c : Column n α) :
    zeroMass π c = partitionMass π (fun _ : Fin (n + 1) => ()) c := by
  sorry

theorem row_sublist_expand {n : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (A : Alignment n α) (i : Fin (n + 1)) : row A i <+ expand A := by
  sorry

theorem expand_realizes_common {n : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (A : Alignment n α) (input : Fin (n + 1) → List α)
    (hA : Realizes A input) : Common input (expand A) := by
  sorry

theorem wordWeight_expand {n : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (π : α → ℝ) (A : Alignment n α) :
    wordWeight π (expand A) = (A.map (columnBound π)).prod := by
  sorry

theorem greedyAlignment_realizes {n : ℕ} {α : Type*} [DecidableEq α]
    (input : Fin (n + 1) → List α) (w : List α) :
    Common input w → Realizes (greedyAlignment input w) input := by
  sorry

theorem greedyAlignment_weight {n : ℕ} {α : Type*}
    [Fintype α] [DecidableEq α] (π : α → ℝ) (hπ : ∀ a, 0 ≤ π a)
    (input : Fin (n + 1) → List α) (w : List α) :
    wordWeight π w ≤ zeroLikelihood π (greedyAlignment input w) := by
  sorry

theorem exists_nonempty_alignment_of_common {n : ℕ} {α : Type*}
    [Fintype α] [DecidableEq α] (π : α → ℝ) (hπ : ∀ a, 0 ≤ π a)
    (hπsum : ∑ a, π a = 1) (input : Fin (n + 1) → List α)
    (w : List α) (hw : Common input w) :
    ∃ A : Alignment n α, Realizes A input ∧ (∀ c ∈ A, ∃ i, c i ≠ none) ∧
      wordWeight π w ≤ zeroLikelihood π A := by
  sorry

theorem row_removeGapColumns {n : ℕ} {α : Type*} [DecidableEq α]
    (A : Alignment n α) (i : Fin (n + 1)) :
    row (removeGapColumns A) i = row A i := by
  sorry

theorem zeroLikelihood_removeGapColumns {n : ℕ} {α : Type*}
    [Fintype α] [DecidableEq α] (π : α → ℝ) (hπ : ∑ a, π a = 1)
    (A : Alignment n α) :
    zeroLikelihood π (removeGapColumns A) = zeroLikelihood π A := by
  sorry

theorem removeGapColumns_nonempty {n : ℕ} {α : Type*} [DecidableEq α]
    (A : Alignment n α) : ∀ c ∈ removeGapColumns A, ∃ i, c i ≠ none := by
  sorry

theorem expand_length_le {n : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (A : Alignment n α) : (expand A).length ≤ ∑ i, (row A i).length := by
  sorry

theorem bounded_common_dominator {n : ℕ} {α : Type*}
    [Fintype α] [DecidableEq α] (π : α → ℝ) (hπ : ∀ a, 0 ≤ π a)
    (hsum : ∑ a, π a = 1) (input : Fin (n + 1) → List α)
    (w : List α) (hw : Common input w) :
    ∃ z : List α, Common input z ∧ z.length ≤ ∑ i, (input i).length ∧
      wordWeight π w ≤ wordWeight π z := by
  sorry

theorem exists_best_common {n : ℕ} {α : Type*}
    [Fintype α] [DecidableEq α] (π : α → ℝ) (hπ : ∀ a, 0 ≤ π a)
    (hsum : ∑ a, π a = 1) (input : Fin (n + 1) → List α) :
    ∃ w : List α, BestCommon π input w ∧ w.length ≤ ∑ i, (input i).length := by
  sorry

theorem exists_optimal_zero_alignment {n : ℕ} {α : Type*}
    [Fintype α] [DecidableEq α] (π : α → ℝ) (hπ : ∀ a, 0 ≤ π a)
    (hsum : ∑ a, π a = 1) (input : Fin (n + 1) → List α) :
    ∃ A : Alignment n α, Realizes A input ∧
      ∀ B : Alignment n α, Realizes B input → zeroLikelihood π B ≤ zeroLikelihood π A := by
  sorry

theorem zeroLikelihood_le_expand {n : ℕ} {α : Type*}
    [Fintype α] [DecidableEq α]
    (π : α → ℝ) (hπ : ∀ a, 0 ≤ π a) (hsum : ∑ a, π a = 1)
    (A : Alignment n α) : zeroLikelihood π A ≤ wordWeight π (expand A) := by
  sorry

theorem forestLikelihood_le_expand {n : ℕ} {α κ H : Type*}
    [Fintype α] [DecidableEq α] [Fintype κ] [Fintype H]
    (π : α → ℝ) (hπ : ∀ a, 0 ≤ π a) (hsum : ∑ a, π a = 1)
    (weight : ℕ → H → ℝ) (hw : ∀ j h, 0 ≤ weight j h)
    (hweight : ∀ j, ∑ h, weight j h = 1)
    (component : ℕ → H → Fin (n + 1) → κ)
    (A : Alignment n α) :
    forestLikelihood π weight component A ≤ wordWeight π (expand A) := by
  sorry

theorem dominating_zero_alignment {n : ℕ} {α κ H : Type*}
    [Fintype α] [DecidableEq α] [Fintype κ] [Fintype H]
    (π : α → ℝ) (hπ : ∀ a, 0 ≤ π a) (hsum : ∑ a, π a = 1)
    (weight : ℕ → H → ℝ) (hw : ∀ c h, 0 ≤ weight c h)
    (hweight : ∀ c, ∑ h, weight c h = 1)
    (component : ℕ → H → Fin (n + 1) → κ)
    (A : Alignment n α) (input : Fin (n + 1) → List α)
    (hA : Realizes A input) :
    ∃ B : Alignment n α, Realizes B input ∧
      forestLikelihood π weight component A ≤ zeroLikelihood π B := by
  sorry

theorem zero_feasibility_iff {n : ℕ} {α : Type*}
    [Fintype α] [DecidableEq α]
    (π : α → ℝ) (hπ : ∀ a, 0 ≤ π a) (hsum : ∑ a, π a = 1)
    (input : Fin (n + 1) → List α) (threshold : ℝ) :
    (∃ A : Alignment n α, Realizes A input ∧ threshold ≤ zeroLikelihood π A) ↔
      ∃ w : List α, Common input w ∧ threshold ≤ wordWeight π w := by
  sorry

theorem optimal_common_witness {n : ℕ} {α : Type*}
    [Fintype α] [DecidableEq α]
    (π : α → ℝ) (hπ : ∀ a, 0 ≤ π a) (hsum : ∑ a, π a = 1)
    (input : Fin (n + 1) → List α) (w : List α) (hbest : BestCommon π input w) :
    ∃ A : Alignment n α, Realizes A input ∧ zeroLikelihood π A = wordWeight π w := by
  sorry

theorem optimal_common_upper {n : ℕ} {α κ H : Type*}
    [Fintype α] [DecidableEq α] [Fintype κ] [Fintype H]
    (π : α → ℝ) (hπ : ∀ a, 0 ≤ π a) (hsum : ∑ a, π a = 1)
    (weight : ℕ → H → ℝ) (hw : ∀ c h, 0 ≤ weight c h)
    (hweight : ∀ c, ∑ h, weight c h = 1)
    (component : ℕ → H → Fin (n + 1) → κ)
    (A : Alignment n α) (input : Fin (n + 1) → List α)
    (hA : Realizes A input) (w : List α) (hbest : BestCommon π input w) :
    forestLikelihood π weight component A ≤ wordWeight π w := by
  sorry

theorem uniform_wordWeight {α : Type*} (ρ : ℝ) (w : List α) :
    wordWeight (fun _ : α => ρ) w = ρ ^ w.length := by
  sorry

theorem uniform_threshold {α : Type*} {ρ : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ < 1) (w : List α) (k : ℕ) :
    ρ ^ k ≤ wordWeight (fun _ : α => ρ) w ↔ w.length ≤ k := by
  sorry

theorem uniform_feasibility_iff {n : ℕ} {α : Type*}
    [Fintype α] [DecidableEq α] {ρ : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ < 1) (hsum : ∑ _a : α, ρ = 1)
    (input : Fin (n + 1) → List α) (k : ℕ) :
    (∃ A : Alignment n α, Realizes A input ∧ ρ ^ k ≤ zeroLikelihood (fun _ : α => ρ) A) ↔
      ∃ w : List α, Common input w ∧ w.length ≤ k := by
  sorry

theorem estimated_composition_feasibility {n : ℕ} {α : Type*}
    [Fintype α] [DecidableEq α]
    (Allowed : (α → ℝ) → Prop)
    (hprob : ∀ π, Allowed π → (∀ a, 0 ≤ π a) ∧ (∑ a, π a = 1))
    (input : Fin (n + 1) → List α) (threshold : ℝ) :
    (∃ π, Allowed π ∧ ∃ A : Alignment n α,
      Realizes A input ∧ threshold ≤ zeroLikelihood π A) ↔
    (∃ π, Allowed π ∧ ∃ w : List α,
      Common input w ∧ threshold ≤ wordWeight π w) := by
  sorry

theorem list_product_eq_iff {ι : Type*} (items : List ι) (score bound : ι → ℝ)
    (hscore : ∀ i ∈ items, 0 ≤ score i)
    (hle : ∀ i ∈ items, score i ≤ bound i)
    (hbound : ∀ i ∈ items, 0 < bound i) :
    (items.map score).prod = (items.map bound).prod ↔
      ∀ i ∈ items, score i = bound i := by
  sorry

theorem list_attainment_iff {ι : Type*} (items : List ι) (score bound : ι → ℝ)
    (target : ℝ) (hscore : ∀ i ∈ items, 0 ≤ score i)
    (hle : ∀ i ∈ items, score i ≤ bound i)
    (hbound : ∀ i ∈ items, 0 < bound i)
    (htarget : (items.map bound).prod ≤ target) :
    (items.map score).prod = target ↔
      (items.map bound).prod = target ∧ ∀ i ∈ items, score i = bound i := by
  sorry

theorem forestLikelihoodFrom_indexed {n : ℕ} {α κ H : Type*}
    [Fintype α] [Fintype κ] [Fintype H]
    (π : α → ℝ) (weight : ℕ → H → ℝ)
    (component : ℕ → H → Fin (n + 1) → κ) (start : ℕ)
    (A : Alignment n α) :
    forestLikelihoodFrom π weight component start A =
      ((indexedColumns start A).map (fun jc =>
        forestMixture π (weight jc.1) (component jc.1) jc.2)).prod := by
  sorry

theorem indexed_bound_product {n : ℕ} {α : Type*}
    [Fintype α] [DecidableEq α] (π : α → ℝ) (start : ℕ)
    (A : Alignment n α) :
    ((indexedColumns start A).map (fun jc => columnBound π jc.2)).prod =
      wordWeight π (expand A) := by
  sorry

theorem forest_optimal_iff {n : ℕ} {α κ H : Type*}
    [Fintype α] [DecidableEq α] [Fintype κ] [Fintype H]
    (π : α → ℝ) (hπ : ∀ a, 0 < π a) (hsum : ∑ a, π a = 1)
    (weight : ℕ → H → ℝ) (hw : ∀ j h, 0 ≤ weight j h)
    (hweight : ∀ j, ∑ h, weight j h = 1)
    (component : ℕ → H → Fin (n + 1) → κ)
    (A : Alignment n α) (input : Fin (n + 1) → List α)
    (hA : Realizes A input) (w : List α) (hbest : BestCommon π input w) :
    forestLikelihood π weight component A = wordWeight π w ↔
      wordWeight π (expand A) = wordWeight π w ∧
        ∀ jc ∈ indexedColumns 0 A,
          forestMixture π (weight jc.1) (component jc.1) jc.2 = columnBound π jc.2 := by
  sorry

theorem forestMixture_eq_columnBound_iff {n : ℕ} {α κ H : Type*}
    [Fintype α] [DecidableEq α] [Fintype κ] [Fintype H]
    (π : α → ℝ) (hπ0 : ∀ a, 0 < π a) (hπ1 : ∀ a, π a < 1)
    (hsum : ∑ a, π a = 1)
    (weight : H → ℝ) (hw : ∀ h, 0 ≤ weight h) (hweight : ∑ h, weight h = 1)
    (component : H → Fin (n + 1) → κ) (c : Column n α) :
    forestMixture π weight component c = columnBound π c ↔
      ∀ h, 0 < weight h → ∃ state, ColumnCompatible (component h) c state ∧
        Set.InjOn state (observedComponents (component h) c) := by
  sorry

theorem forest_optimal_certificate {n : ℕ} {α κ H : Type*}
    [Fintype α] [DecidableEq α] [Fintype κ] [Fintype H]
    (π : α → ℝ) (hπ0 : ∀ a, 0 < π a) (hπ1 : ∀ a, π a < 1)
    (hsum : ∑ a, π a = 1)
    (weight : ℕ → H → ℝ) (hw : ∀ j h, 0 ≤ weight j h)
    (hweight : ∀ j, ∑ h, weight j h = 1)
    (component : ℕ → H → Fin (n + 1) → κ)
    (A : Alignment n α) (input : Fin (n + 1) → List α)
    (hA : Realizes A input) (w : List α) (hbest : BestCommon π input w) :
    forestLikelihood π weight component A = wordWeight π w ↔
      wordWeight π (expand A) = wordWeight π w ∧
        ∀ jc ∈ indexedColumns 0 A, ∀ h, 0 < weight jc.1 h →
          ∃ state, ColumnCompatible (component jc.1 h) jc.2 state ∧
            Set.InjOn state (observedComponents (component jc.1 h) jc.2) := by
  sorry

theorem shared_saturation_iff {n : ℕ} {α κ H : Type*}
    [Fintype α] [DecidableEq α] [Fintype κ] [Fintype H]
    (π : α → ℝ) (hπ : ∀ a, 0 ≤ π a) (hsum : ∑ a, π a = 1)
    (component : H → Fin (n + 1) → κ) (A : Alignment n α) :
    (∃ weight : H → ℝ, (∀ h, 0 ≤ weight h) ∧ (∑ h, weight h) = 1 ∧
      ∀ c ∈ A, forestMixture π weight component c = columnBound π c) ↔
    ∃ h : H, ∀ c ∈ A, partitionMass π (component h) c = columnBound π c := by
  sorry

theorem k80_counterexample :
    k80Transition (1 / 2) (1 / 8) = 5 / 16 ∧
    (1 / 4 : ℝ) * k80Transition (1 / 2) (1 / 8) = 5 / 64 ∧
    (1 / 4 : ℝ) ^ 2 < (1 / 4) * k80Transition (1 / 2) (1 / 8) := by
  sorry

end TrivialAlignmentChallenge
