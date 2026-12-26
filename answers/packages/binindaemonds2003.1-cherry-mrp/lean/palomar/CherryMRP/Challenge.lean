import Mathlib

namespace CherryMRPChallenge

noncomputable section
open scoped BigOperators
variable {α : Type*} [DecidableEq α]

abbrev Family (α : Type*) := Finset (Finset α)

def Laminar (H : Family α) : Prop :=
  ∀ A ∈ H, ∀ B ∈ H, A ⊆ B ∨ B ⊆ A ∨ Disjoint A B

def IsHierarchy (X : Finset α) (H : Family α) : Prop :=
  X ∈ H ∧
  (∀ x ∈ X, ({x} : Finset α) ∈ H) ∧
  (∀ A ∈ H, A.Nonempty ∧ A ⊆ X) ∧ Laminar H

/-- Observed 1-states after the selected edge changes, starting at outgroup 0. -/
def leafStates (X : Finset α) (changes : Family α) : Finset α :=
  X.filter fun x => (changes.filter fun C => x ∈ C).card % 2 = 1

def Feasible (X : Finset α) (H : Family α) (A : Finset α) (k : ℕ) : Prop :=
  ∃ changes : Family α, changes ⊆ H ∧ changes.card = k ∧ leafStates X changes = A

/-- The otherwise branch is irrelevant for valid trees and pair characters. -/
def fitchScore (X : Finset α) (H : Family α) (A : Finset α) : ℕ := by
  classical
  exact if h : ∃ k, Feasible X H A k then Nat.find h else 0

def pairs (X : Finset α) : Family α := X.powersetCard 2

def Matching (M : Family α) : Prop :=
  (∀ e ∈ M, e.card = 2) ∧
  (∀ e ∈ M, ∀ f ∈ M, e ≠ f → Disjoint e f)

def matchingFamily (E : Family α) : Finset (Family α) := by
  classical
  exact E.powerset.filter Matching

def weight (w : Finset α → ℚ) (M : Family α) : ℚ := ∑ e ∈ M, w e

def matchingNumber (E : Family α) (w : Finset α → ℚ) : ℚ := by
  classical
  exact ((matchingFamily E).image (weight w)).max' (by
    apply Finset.Nonempty.image
    exact ⟨∅, by simp [matchingFamily, Matching]⟩)

def MaxMatching (E : Family α) (w : Finset α → ℚ) (M : Family α) : Prop :=
  M ⊆ E ∧ Matching M ∧ weight w M = matchingNumber E w

def cherries (X : Finset α) (H : Family α) : Family α :=
  (pairs X).filter fun e => e ∈ H

def starMatching (X : Finset α) (M : Family α) : Family α :=
  insert X ((X.image fun x => ({x} : Finset α)) ∪ M)

def withClade (X C : Finset α) (M : Family α) : Family α :=
  insert C (starMatching X M)

def splitPairs (X C : Finset α) : Family α :=
  pairs C ∪ pairs (X \ C)

def totalWeight (X : Finset α) (w : Finset α → ℚ) : ℚ := weight w (pairs X)

def mrpScore (X : Finset α) (w : Finset α → ℚ) (H : Family α) : ℚ :=
  ∑ e ∈ pairs X, w e * (fitchScore X H e : ℚ)

def nontrivialClusters (X : Finset α) (H : Family α) : Family α :=
  H.filter fun C => 2 ≤ C.card ∧ C ≠ X

def CherrySource (X : Finset α) (H : Family α) : Prop :=
  IsHierarchy X H ∧ ∀ C ∈ nontrivialClusters X H, C.card = 2

def profileWeight {ι : Type*} (I : Finset ι) (a : ι → ℚ)
    (X : Finset α) (input : ι → Family α) (e : Finset α) : ℚ :=
  ∑ i ∈ I, if e ∈ nontrivialClusters X (input i) then a i else 0

def profileScore {ι : Type*} (I : Finset ι) (a : ι → ℚ)
    (X : Finset α) (input : ι → Family α) (H : Family α) : ℚ :=
  ∑ i ∈ I, a i * ∑ e ∈ nontrivialClusters X (input i), (fitchScore X H e : ℚ)

def Optimal (X : Finset α) (w : Finset α → ℚ) (H : Family α) : Prop :=
  IsHierarchy X H ∧ ∀ K, IsHierarchy X K → mrpScore X w H ≤ mrpScore X w K

/-- Maximal hierarchies are exactly fully resolved rooted phylogenetic trees. -/
def BinaryHierarchy (X : Finset α) (H : Family α) : Prop :=
  IsHierarchy X H ∧ ∀ K, IsHierarchy X K → H ⊆ K → K = H

def BinaryOptimal (X : Finset α) (w : Finset α → ℚ) (H : Family α) : Prop :=
  BinaryHierarchy X H ∧
    ∀ K, BinaryHierarchy X K → mrpScore X w H ≤ mrpScore X w K

def Nonnegative (X : Finset α) (w : Finset α → ℚ) : Prop :=
  ∀ e ∈ pairs X, 0 ≤ w e

end

noncomputable section
open scoped BigOperators
variable {α : Type*} [DecidableEq α]

theorem pair_character_cost {X e : Finset α} {H : Family α}
    (hH : IsHierarchy X H) (he : e ∈ pairs X) :
    fitchScore X H e = if e ∈ H then 1 else 2 := by
  sorry

theorem mrp_score_identity {X : Finset α} {H : Family α}
    (w : Finset α → ℚ) (hH : IsHierarchy X H) :
    mrpScore X w H = 2 * totalWeight X w - weight w (cherries X H) := by
  sorry

theorem minimum_mrp_score (X : Finset α) (w : Finset α → ℚ) (hn : 3 ≤ X.card) :
    (∃ H, IsHierarchy X H ∧
      mrpScore X w H = 2 * totalWeight X w - matchingNumber (pairs X) w) ∧
    ∀ H, IsHierarchy X H →
      2 * totalWeight X w - matchingNumber (pairs X) w ≤ mrpScore X w H := by
  sorry

theorem optimizer_characterization {X : Finset α} {H : Family α}
    (w : Finset α → ℚ) (hn : 3 ≤ X.card) (hH : IsHierarchy X H) :
    Optimal X w H ↔ MaxMatching (pairs X) w (cherries X H) := by
  sorry

theorem split_number (X C : Finset α) (w : Finset α → ℚ) :
    matchingNumber (splitPairs X C) w =
      matchingNumber (pairs C) w + matchingNumber (pairs (X \ C)) w := by
  sorry

theorem forced_clade_minimum {X C : Finset α} (w : Finset α → ℚ)
    (hn : 3 ≤ X.card) (hCX : C ⊆ X) (hc : 2 ≤ C.card)
    (hw : Nonnegative X w) :
    (∃ H, IsHierarchy X H ∧ C ∈ H ∧
      mrpScore X w H = 2 * totalWeight X w - matchingNumber (splitPairs X C) w) ∧
    (∀ H, IsHierarchy X H → C ∈ H →
      2 * totalWeight X w - matchingNumber (splitPairs X C) w ≤ mrpScore X w H) := by
  sorry

theorem clade_cost_decomposition {X C : Finset α} (w : Finset α → ℚ)
    (hn : 3 ≤ X.card) (hCX : C ⊆ X) (hc : 2 ≤ C.card)
    (hw : Nonnegative X w) :
    (∃ H, IsHierarchy X H ∧ C ∈ H ∧
      mrpScore X w H = 2 * totalWeight X w -
        matchingNumber (pairs C) w - matchingNumber (pairs (X \ C)) w) ∧
    (∀ H, IsHierarchy X H → C ∈ H →
      2 * totalWeight X w - matchingNumber (pairs C) w -
        matchingNumber (pairs (X \ C)) w ≤ mrpScore X w H) := by
  sorry

theorem clade_possible_iff {X C : Finset α} (w : Finset α → ℚ)
    (hn : 3 ≤ X.card) (hCX : C ⊆ X) (hc : 2 ≤ C.card)
    (hw : Nonnegative X w) :
    (∃ H, Optimal X w H ∧ C ∈ H) ↔
      matchingNumber (pairs C) w + matchingNumber (pairs (X \ C)) w =
        matchingNumber (pairs X) w := by
  sorry

theorem forbidden_pair_minimum {X e : Finset α} (w : Finset α → ℚ)
    (hn : 3 ≤ X.card) (he : e ∈ pairs X) :
    (∃ H, IsHierarchy X H ∧ e ∉ H ∧
      mrpScore X w H = 2 * totalWeight X w - matchingNumber ((pairs X).erase e) w) ∧
    (∀ H, IsHierarchy X H → e ∉ H →
      2 * totalWeight X w - matchingNumber ((pairs X).erase e) w ≤ mrpScore X w H) := by
  sorry

theorem strict_consensus_characterization {X C : Finset α} (w : Finset α → ℚ)
    (hn : 3 ≤ X.card) (hCX : C ⊆ X) (hc : 2 ≤ C.card) (hproper : C ≠ X) :
    (∀ H, Optimal X w H → C ∈ H) ↔
      C.card = 2 ∧
        matchingNumber ((pairs X).erase C) w < matchingNumber (pairs X) w := by
  sorry

theorem exists_binary_refinement {X : Finset α} {H : Family α}
    (hH : IsHierarchy X H) :
    ∃ K, BinaryHierarchy X K ∧ H ⊆ K := by
  sorry

theorem matching_binary_avoiding {X C : Finset α} {M : Family α}
    (hn : 3 ≤ X.card) (hMX : M ⊆ pairs X) (hM : Matching M)
    (hCX : C ⊆ X) (hc : 2 ≤ C.card) (hproper : C ≠ X)
    (habs : C ∉ starMatching X M) :
    ∃ K, BinaryHierarchy X K ∧ starMatching X M ⊆ K ∧ C ∉ K := by
  sorry

theorem binary_optimal_iff {X : Finset α} {H : Family α}
    (w : Finset α → ℚ) (hn : 3 ≤ X.card) (hw : Nonnegative X w)
    (hbin : BinaryHierarchy X H) : BinaryOptimal X w H ↔ Optimal X w H := by
  sorry

theorem binary_minimum_mrp_score (X : Finset α) (w : Finset α → ℚ)
    (hn : 3 ≤ X.card) (hw : Nonnegative X w) :
    (∃ H, BinaryHierarchy X H ∧
      mrpScore X w H = 2 * totalWeight X w - matchingNumber (pairs X) w) ∧
    (∀ H, BinaryHierarchy X H →
      2 * totalWeight X w - matchingNumber (pairs X) w ≤ mrpScore X w H) := by
  sorry

theorem binary_forced_clade_minimum {X C : Finset α} (w : Finset α → ℚ)
    (hn : 3 ≤ X.card) (hCX : C ⊆ X) (hc : 2 ≤ C.card)
    (hw : Nonnegative X w) :
    (∃ H, BinaryHierarchy X H ∧ C ∈ H ∧
      mrpScore X w H = 2 * totalWeight X w - matchingNumber (splitPairs X C) w) ∧
    (∀ H, BinaryHierarchy X H → C ∈ H →
      2 * totalWeight X w - matchingNumber (splitPairs X C) w ≤ mrpScore X w H) := by
  sorry

theorem binary_forbidden_pair_minimum {X e : Finset α} (w : Finset α → ℚ)
    (hn : 3 ≤ X.card) (he : e ∈ pairs X) (hw : Nonnegative X w) :
    (∃ H, BinaryHierarchy X H ∧ e ∉ H ∧
      mrpScore X w H = 2 * totalWeight X w - matchingNumber ((pairs X).erase e) w) ∧
    (∀ H, BinaryHierarchy X H → e ∉ H →
      2 * totalWeight X w - matchingNumber ((pairs X).erase e) w ≤ mrpScore X w H) := by
  sorry

theorem binary_clade_possible_iff {X C : Finset α} (w : Finset α → ℚ)
    (hn : 3 ≤ X.card) (hCX : C ⊆ X) (hc : 2 ≤ C.card)
    (hw : Nonnegative X w) :
    (∃ H, BinaryOptimal X w H ∧ C ∈ H) ↔
      matchingNumber (pairs C) w + matchingNumber (pairs (X \ C)) w =
        matchingNumber (pairs X) w := by
  sorry

theorem binary_strict_consensus_characterization {X C : Finset α} (w : Finset α → ℚ)
    (hn : 3 ≤ X.card) (hCX : C ⊆ X) (hc : 2 ≤ C.card) (hproper : C ≠ X)
    (hw : Nonnegative X w) :
    (∀ H, BinaryOptimal X w H → C ∈ H) ↔
      C.card = 2 ∧
        matchingNumber ((pairs X).erase C) w < matchingNumber (pairs X) w := by
  sorry

theorem star_matching_source {X : Finset α} {M : Family α}
    (hn : 3 ≤ X.card) (hMX : M ⊆ pairs X) (hM : Matching M) :
    CherrySource X (starMatching X M) := by
  sorry

theorem source_clusters_eq_cherries {X : Finset α} {H : Family α}
    (hn : 3 ≤ X.card) (hH : CherrySource X H) :
    nontrivialClusters X H = cherries X H := by
  sorry

theorem profile_score_bridge {ι : Type*} (I : Finset ι) (a : ι → ℚ)
    (X : Finset α) (input : ι → Family α) (H : Family α)
    (hn : 3 ≤ X.card) (hinput : ∀ i ∈ I, CherrySource X (input i)) :
    profileScore I a X input H = mrpScore X (profileWeight I a X input) H := by
  sorry

theorem profile_weight_nonnegative {ι : Type*} (I : Finset ι) (a : ι → ℚ)
    (X : Finset α) (input : ι → Family α) (ha : ∀ i ∈ I, 0 ≤ a i) :
    Nonnegative X (profileWeight I a X input) := by
  sorry

theorem pair_sources_realize (X : Finset α) (w : Finset α → ℚ)
    (hn : 3 ≤ X.card) :
    (∀ e ∈ pairs X, CherrySource X (starMatching X {e})) ∧
    (∀ e ∈ pairs X,
      profileWeight (pairs X) w X (fun f => starMatching X {f}) e = w e) := by
  sorry

end

end CherryMRPChallenge
