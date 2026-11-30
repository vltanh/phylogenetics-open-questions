import Mathlib


/-!
Root-to-tip ranks encode rooted caterpillars; their final two leaves are unordered.
The definitions below are finite, literal spine coordinates. The two standard
network/AAF equivalence theorems are cited in the manuscript, not added as axioms.
-/
namespace TwoLineChallenge

open Finset
variable {α : Type*} [DecidableEq α]

def Aligned (p q : α → ℕ) (A : Finset α) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, p x < p y ↔ q x < q y

def Before (p q : α → ℕ) (P : Finset α) (x y : α) : Prop :=
  ∀ z ∈ P, p z < p x ∧ p z < p y ∧ q z < q x ∧ q z < q y

/-- Exactly the common rooted-caterpillar restriction: a common ordered stem
followed by an unordered terminal cherry. -/
def Agreement (p q : α → ℕ) (A : Finset α) : Prop :=
  A.card ≤ 1 ∨ ∃ P : Finset α, ∃ x y : α,
    x ≠ y ∧ x ∉ P ∧ y ∉ P ∧ A = insert x (insert y P) ∧
    Aligned p q P ∧ Before p q P x y

/-- A non-singleton agreement component, with its terminal pair oriented only
by the first tree's ranks. -/
structure Component (p q : α → ℕ) where
  stem : Finset α
  low : α
  high : α
  tips_ne : low ≠ high
  low_fresh : low ∉ stem
  high_fresh : high ∉ stem
  tips_order : p low < p high
  stem_aligned : Aligned p q stem
  stem_before : Before p q stem low high

def Component.leaves {p q : α → ℕ} (B : Component p q) : Finset α :=
  insert B.low (insert B.high B.stem)

def Component.kept {p q : α → ℕ} (B : Component p q) : Finset α :=
  insert B.low B.stem

/-- The integer intervals are closed spans of the connecting subgraphs on the
spine. A rank h has spine parent min(h,cap), accounting for the final cherry.
Components are indexed in first-spine order. No-reversed-root-pair is the
literal two-cycle condition of the inheritance graph. -/
structure SpineForest (p q : α → ℕ) (U : Finset α) (cap k : ℕ) where
  block : Fin k → Component p q
  singles : Finset α
  leftLo : Fin k → ℕ
  leftHi : Fin k → ℕ
  rightLo : Fin k → ℕ
  rightHi : Fin k → ℕ
  left_bounds : ∀ i x, x ∈ (block i).leaves → leftLo i ≤ p x ∧ p x ≤ leftHi i
  right_bounds : ∀ i x, x ∈ (block i).leaves → rightLo i ≤ q x ∧ q x ≤ rightHi i
  left_nonempty : ∀ i, leftLo i ≤ leftHi i
  right_nonempty : ∀ i, rightLo i ≤ rightHi i
  left_root_bound : ∀ i, leftLo i ≤ cap
  right_root_bound : ∀ i, rightLo i ≤ cap
  left_order : ∀ i j, i < j → leftLo i < leftLo j
  left_disjoint : ∀ i j, i ≠ j →
    min (leftHi i) cap < leftLo j ∨ min (leftHi j) cap < leftLo i
  right_disjoint : ∀ i j, i ≠ j →
    min (rightHi i) cap < rightLo j ∨ min (rightHi j) cap < rightLo i
  no_two_cycle : ∀ i j, i < j → ¬rightLo j < rightLo i
  block_disjoint : ∀ i j, i ≠ j → Disjoint (block i).leaves (block j).leaves
  singles_disjoint : ∀ i, Disjoint singles (block i).leaves
  cover : U = singles ∪ univ.biUnion (fun i => (block i).leaves)
  components_positive : 0 < k + singles.card

def SpineForest.components {p q : α → ℕ} {U : Finset α} {cap k : ℕ}
    (F : SpineForest p q U cap k) : ℕ := k + F.singles.card

def SpineForest.cost {p q : α → ℕ} {U : Finset α} {cap k : ℕ}
    (F : SpineForest p q U cap k) : ℕ := F.components - 1

def SpineForest.kept {p q : α → ℕ} {U : Finset α} {cap k : ℕ}
    (F : SpineForest p q U cap k) : Finset α :=
  univ.biUnion (fun i => (F.block i).kept)

noncomputable def Mast (p q : α → ℕ) (U : Finset α) : ℕ := by
  classical
  exact (U.powerset.filter (Agreement p q)).sup Finset.card

end TwoLineChallenge


namespace TwoLineChallenge
open Finset
variable {α : Type*} [DecidableEq α]
variable {p q : α → ℕ}

theorem aligned_mono {A B : Finset α} (h : Aligned p q B) (hAB : A ⊆ B) :
    Aligned p q A := by
  sorry

theorem Component.kept_subset (B : Component p q) : B.kept ⊆ B.leaves := by
  sorry

theorem Component.high_not_kept (B : Component p q) : B.high ∉ B.kept := by
  sorry

theorem Component.kept_aligned (B : Component p q) : Aligned p q B.kept := by
  sorry

theorem Component.card_identity (B : Component p q) :
    B.leaves.card = B.kept.card + 1 := by
  sorry

theorem unclipped_before {a b c d cap : ℕ}
    (hac : a < c) (hcd : c ≤ d) (hcap : c ≤ cap)
    (hdis : min b cap < c ∨ min d cap < a) : b < c := by
  sorry

variable {U : Finset α} {cap k : ℕ}

theorem SpineForest.left_separation (F : SpineForest p q U cap k)
    (i j : Fin k) (hij : i < j) : F.leftHi i < F.leftLo j := by
  sorry

theorem SpineForest.right_separation (F : SpineForest p q U cap k)
    (i j : Fin k) (hij : i < j) : F.rightHi i < F.rightLo j := by
  sorry

theorem SpineForest.leaf_separation (F : SpineForest p q U cap k)
    (i j : Fin k) (hij : i < j) {x y : α}
    (hx : x ∈ (F.block i).leaves) (hy : y ∈ (F.block j).leaves) :
    p x < p y ∧ q x < q y := by
  sorry

theorem SpineForest.kept_aligned (F : SpineForest p q U cap k) :
    Aligned p q F.kept := by
  sorry

theorem SpineForest.block_subset (F : SpineForest p q U cap k) (i : Fin k) :
    (F.block i).leaves ⊆ U := by
  sorry

theorem SpineForest.kept_subset (F : SpineForest p q U cap k) : F.kept ⊆ U := by
  sorry

theorem SpineForest.high_not_kept (F : SpineForest p q U cap k) (j : Fin k) :
    (F.block j).high ∉ F.kept := by
  sorry

theorem SpineForest.kept_card (F : SpineForest p q U cap k) :
    F.kept.card = ∑ i : Fin k, (F.block i).kept.card := by
  sorry

theorem SpineForest.card_identity (F : SpineForest p q U cap k) :
    U.card = F.kept.card + F.components := by
  sorry

theorem SpineForest.kept_before_last (F : SpineForest p q U cap (k + 1)) :
    Before p q (F.kept.erase (F.block (Fin.last k)).low)
      (F.block (Fin.last k)).low (F.block (Fin.last k)).high := by
  sorry

/-- The actual component-concatenation lemma, including the final cherry. -/
theorem SpineForest.extract (F : SpineForest p q U cap (k + 1)) :
    ∃ A : Finset α, A ⊆ U ∧ Agreement p q A ∧ A.card + F.components = U.card + 1 := by
  sorry

/-- Deleting the artificial first-rank root taxon preserves a rooted restriction. -/
theorem agreement_erase_root {rho : α} (hr : p rho = 0)
    {A : Finset α} (hA : Agreement p q A) : Agreement p q (A.erase rho) := by
  sorry

/-- Uniform lower-bound certificate for a literal caterpillar AAF. -/
theorem forest_compression {rho : α} (hr : p rho = 0)
    (F : SpineForest p q U cap k) :
    ∃ A : Finset α, A ⊆ U.erase rho ∧ Agreement p q A ∧
      U.card ≤ A.card + F.cost + 1 := by
  sorry

theorem agreement_card_le_mast {A U : Finset α} (hAU : A ⊆ U)
    (hA : Agreement p q A) : A.card ≤ Mast p q U := by
  sorry

theorem forest_cost_lower_bound {rho : α} (hr : p rho = 0)
    (F : SpineForest p q U cap k) :
    U.card - 1 - Mast p q (U.erase rho) ≤ F.cost := by
  sorry

end TwoLineChallenge


namespace TwoLineChallenge
open Finset
variable {α : Type*} [DecidableEq α] {p q : α → ℕ}

theorem exists_component {A : Finset α} (hp : Function.Injective p)
    (hA : Agreement p q A) (hcard : 2 ≤ A.card) :
    ∃ B : Component p q, B.leaves = A := by
  sorry

theorem positive_rank {rho x : α} (hp : Function.Injective p)
    (hr : p rho = 0) (hx : x ≠ rho) : 0 < p x := by
  sorry

noncomputable def Component.adjoinRoot (B : Component p q) (rho : α)
    (hp : Function.Injective p) (hq : Function.Injective q)
    (hrp : p rho = 0) (hrq : q rho = 0) (hr : rho ∉ B.leaves) : Component p q := by
  have hrl : rho ≠ B.low := by
    intro h
    subst rho
    exact hr (by simp [Component.leaves])
  have hrh : rho ≠ B.high := by
    intro h
    subst rho
    exact hr (by simp [Component.leaves])
  have hrs : rho ∉ B.stem := by
    intro h
    exact hr (by simp [Component.leaves, h])
  refine ⟨insert rho B.stem, B.low, B.high, B.tips_ne, ?_, ?_, B.tips_order, ?_, ?_⟩
  · simp [B.low_fresh, Ne.symm hrl]
  · simp [B.high_fresh, Ne.symm hrh]
  · intro x hx y hy
    rcases mem_insert.mp hx with rfl | hx <;> rcases mem_insert.mp hy with rfl | hy
    · simp
    · have hne : y ≠ rho := by intro he; subst y; exact hrs hy
      have hl := positive_rank hp hrp hne
      have hq' := positive_rank hq hrq hne
      simpa [hrp, hrq] using (iff_of_true hl hq')
    · have hne : x ≠ rho := by intro he; subst x; exact hrs hx
      have hl := positive_rank hp hrp hne
      have hq' := positive_rank hq hrq hne
      simp [hrp, hrq]
    · exact B.stem_aligned x hx y hy
  · intro z hz
    rcases mem_insert.mp hz with rfl | hz
    · have hpl := positive_rank hp hrp (Ne.symm hrl)
      have hph := positive_rank hp hrp (Ne.symm hrh)
      have hql := positive_rank hq hrq (Ne.symm hrl)
      have hqh := positive_rank hq hrq (Ne.symm hrh)
      simpa only [hrp, hrq] using ⟨hpl, hph, hql, hqh⟩
    · exact B.stem_before z hz

theorem Component.adjoinRoot_leaves (B : Component p q) (rho : α)
    (hp : Function.Injective p) (hq : Function.Injective q)
    (hrp : p rho = 0) (hrq : q rho = 0) (hr : rho ∉ B.leaves) :
    (B.adjoinRoot rho hp hq hrp hrq hr).leaves = insert rho B.leaves := by
  sorry

/-- The root-containing agreement component and all omitted leaves as singleton
components form a literal AAF. Only one spine interval is nonempty. -/
noncomputable def singletonForest (U : Finset α) (cap : ℕ) (B : Component p q)
    (hBU : B.leaves ⊆ U) : SpineForest p q U cap 1 where
  block := fun _ => B
  singles := U \ B.leaves
  leftLo := fun _ => 0
  rightLo := fun _ => 0
  leftHi := fun _ => B.leaves.sup p
  rightHi := fun _ => B.leaves.sup q
  left_bounds := by intro i x hx; exact ⟨Nat.zero_le _, le_sup hx⟩
  right_bounds := by intro i x hx; exact ⟨Nat.zero_le _, le_sup hx⟩
  left_nonempty := by intro i; exact Nat.zero_le _
  right_nonempty := by intro i; exact Nat.zero_le _
  left_root_bound := by intro i; exact Nat.zero_le _
  right_root_bound := by intro i; exact Nat.zero_le _
  left_order := by
    intro i j hij
    have he : i = j := Subsingleton.elim _ _
    subst j
    exact False.elim ((lt_irrefl i) hij)
  left_disjoint := by
    intro i j hne
    exact False.elim (hne (Subsingleton.elim _ _))
  right_disjoint := by
    intro i j hne
    exact False.elim (hne (Subsingleton.elim _ _))
  no_two_cycle := by
    intro i j hij
    simp
  block_disjoint := by
    intro i j hne
    exact False.elim (hne (Subsingleton.elim _ _))
  singles_disjoint := by intro i; exact sdiff_disjoint
  cover := by
    ext z
    constructor
    · intro hz
      by_cases hb : z ∈ B.leaves
      · exact mem_union_right _ (mem_biUnion.mpr ⟨0, mem_univ _, hb⟩)
      · exact mem_union_left _ (mem_sdiff.mpr ⟨hz, hb⟩)
    · intro hz
      rcases mem_union.mp hz with hs | hb
      · exact (mem_sdiff.mp hs).1
      · obtain ⟨i, _, hi⟩ := mem_biUnion.mp hb
        exact hBU hi
  components_positive := by omega

theorem singletonForest_cost (U : Finset α) (cap : ℕ) (B : Component p q)
    (hBU : B.leaves ⊆ U) :
    (singletonForest U cap B hBU).cost = U.card - B.leaves.card := by
  sorry

theorem mast_attained (U : Finset α) :
    ∃ A : Finset α, A ⊆ U ∧ Agreement p q A ∧ A.card = Mast p q U := by
  sorry

theorem two_le_mast (U : Finset α) (hU : 2 ≤ U.card) : 2 ≤ Mast p q U := by
  sorry

/-- Exact minimum over the literal AAF certificates; the number of real leaves
is U.card-1. This is the formal core of the network corollary. -/
theorem two_line_optimum (U : Finset α) (rho : α) (cap : ℕ)
    (hp : Function.Injective p) (hq : Function.Injective q)
    (hrp : p rho = 0) (hrq : q rho = 0) (hrU : rho ∈ U)
    (hU : 2 ≤ (U.erase rho).card) :
    (∃ F : SpineForest p q U cap 1,
      F.cost = U.card - 1 - Mast p q (U.erase rho)) ∧
    (∀ k, ∀ F : SpineForest p q U cap k,
      U.card - 1 - Mast p q (U.erase rho) ≤ F.cost) := by
  sorry

theorem mast_singleton (x : α) : Mast p q ({x} : Finset α) = 1 := by
  sorry

/-- The remaining one-real-taxon case: the root marker and that taxon form
one component, attaining cost zero. Every other certificate has nonnegative cost. -/
theorem singleton_two_line_optimum (rho x : α) (cap : ℕ)
    (hp : Function.Injective p) (hrp : p rho = 0) (hne : rho ≠ x) :
    (∃ F : SpineForest p q ({rho, x} : Finset α) cap 1, F.cost = 0) ∧
    Mast p q ({x} : Finset α) = 1 ∧
    (∀ k, ∀ F : SpineForest p q ({rho, x} : Finset α) cap k, 0 ≤ F.cost) := by
  sorry

end TwoLineChallenge


namespace TwoLineChallenge
open Finset
variable {α : Type*} [DecidableEq α] {p q : α → ℕ}

def Endpoint (p q : α → ℕ) (P : Finset α) (i : α) : Prop :=
  i ∈ P ∧ ∀ z ∈ P, p z ≤ p i ∧ q z ≤ q i

def TwoLater (p q : α → ℕ) (U : Finset α) (i : α) : Prop :=
  ∃ x ∈ U, ∃ y ∈ U, x ≠ y ∧
    p i < p x ∧ p i < p y ∧ q i < q x ∧ q i < q y

noncomputable def PrefixMaximum (p q : α → ℕ) (U : Finset α) : ℕ := by
  classical
  exact (U.powerset.filter (fun P =>
    Aligned p q P ∧ ∃ i, Endpoint p q P i ∧ TwoLater p q U i)).sup Finset.card

theorem eligible_endpoint_extends {U P : Finset α} {i : α}
    (hPU : P ⊆ U) (ha : Aligned p q P) (he : Endpoint p q P i)
    (hl : TwoLater p q U i) :
    ∃ A : Finset α, A ⊆ U ∧ Agreement p q A ∧ A.card = P.card + 2 := by
  sorry

theorem agreement_has_endpoint {U A : Finset α} (hAU : A ⊆ U)
    (hA : Agreement p q A) (hsize : 2 < A.card) :
    ∃ P : Finset α, P ⊆ U ∧ Aligned p q P ∧
      (∃ i, Endpoint p q P i ∧ TwoLater p q U i) ∧ P.card + 2 = A.card := by
  sorry

/-- Exact finite score formula used by the O(n log n) LIS implementation. -/
theorem mast_prefix_formula (U : Finset α) (hU : 2 ≤ U.card) :
    Mast p q U = 2 + PrefixMaximum p q U := by
  sorry

end TwoLineChallenge

