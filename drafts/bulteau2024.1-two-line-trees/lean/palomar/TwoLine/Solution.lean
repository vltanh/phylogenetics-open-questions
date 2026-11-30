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
  intro x hx y hy
  exact h x (hAB hx) y (hAB hy)

theorem Component.kept_subset (B : Component p q) : B.kept ⊆ B.leaves := by
  intro z hz
  simp only [Component.kept, Component.leaves, mem_insert] at hz ⊢
  tauto

theorem Component.high_not_kept (B : Component p q) : B.high ∉ B.kept := by
  simp only [Component.kept, mem_insert, not_or]
  exact ⟨Ne.symm B.tips_ne, B.high_fresh⟩

theorem Component.kept_aligned (B : Component p q) : Aligned p q B.kept := by
  intro x hx y hy
  simp only [Component.kept, mem_insert] at hx hy
  rcases hx with rfl | hx <;> rcases hy with rfl | hy
  · simp
  · have h := B.stem_before y hy
    constructor <;> intro hxy <;> omega
  · have h := B.stem_before x hx
    constructor <;> intro hxy <;> omega
  · exact B.stem_aligned x hx y hy

theorem Component.card_identity (B : Component p q) :
    B.leaves.card = B.kept.card + 1 := by
  have h : B.low ∉ insert B.high B.stem := by
    simp only [mem_insert, not_or]
    exact ⟨B.tips_ne, B.low_fresh⟩
  simp only [Component.leaves, Component.kept, card_insert_of_notMem h,
    card_insert_of_notMem B.low_fresh, card_insert_of_notMem B.high_fresh]
  omega

theorem unclipped_before {a b c d cap : ℕ}
    (hac : a < c) (hcd : c ≤ d) (hcap : c ≤ cap)
    (hdis : min b cap < c ∨ min d cap < a) : b < c := by
  rcases hdis with h | h
  · by_contra hn
    have hcb : c ≤ b := Nat.le_of_not_gt hn
    exact (not_lt_of_ge (le_min hcb hcap)) h
  · have hc : c ≤ min d cap := le_min hcd hcap
    omega

variable {U : Finset α} {cap k : ℕ}

theorem SpineForest.left_separation (F : SpineForest p q U cap k)
    (i j : Fin k) (hij : i < j) : F.leftHi i < F.leftLo j := by
  exact unclipped_before (F.left_order i j hij) (F.left_nonempty j)
    (F.left_root_bound j) (F.left_disjoint i j (ne_of_lt hij))

theorem SpineForest.right_separation (F : SpineForest p q U cap k)
    (i j : Fin k) (hij : i < j) : F.rightHi i < F.rightLo j := by
  have hdis := F.right_disjoint i j (ne_of_lt hij)
  have hlo : F.rightLo i < F.rightLo j := by
    rcases hdis with h | h
    · exact lt_of_le_of_lt (le_min (F.right_nonempty i) (F.right_root_bound i)) h
    · have hj : F.rightLo j < F.rightLo i :=
        lt_of_le_of_lt (le_min (F.right_nonempty j) (F.right_root_bound j)) h
      exact False.elim (F.no_two_cycle i j hij hj)
  exact unclipped_before hlo (F.right_nonempty j) (F.right_root_bound j)
    (F.right_disjoint i j (ne_of_lt hij))

theorem SpineForest.leaf_separation (F : SpineForest p q U cap k)
    (i j : Fin k) (hij : i < j) {x y : α}
    (hx : x ∈ (F.block i).leaves) (hy : y ∈ (F.block j).leaves) :
    p x < p y ∧ q x < q y := by
  have hxl := (F.left_bounds i x hx).2
  have hyl := (F.left_bounds j y hy).1
  have hxr := (F.right_bounds i x hx).2
  have hyr := (F.right_bounds j y hy).1
  have hl := F.left_separation i j hij
  have hr := F.right_separation i j hij
  constructor <;> omega

theorem SpineForest.kept_aligned (F : SpineForest p q U cap k) :
    Aligned p q F.kept := by
  intro x hx y hy
  obtain ⟨i, _, hx⟩ := mem_biUnion.mp hx
  obtain ⟨j, _, hy⟩ := mem_biUnion.mp hy
  rcases lt_trichotomy i j with hij | rfl | hji
  · have h := F.leaf_separation i j hij ((F.block i).kept_subset hx)
      ((F.block j).kept_subset hy)
    exact iff_of_true h.1 h.2
  · exact (F.block i).kept_aligned x hx y hy
  · have h := F.leaf_separation j i hji ((F.block j).kept_subset hy)
      ((F.block i).kept_subset hx)
    constructor <;> intro hxy <;> omega

theorem SpineForest.block_subset (F : SpineForest p q U cap k) (i : Fin k) :
    (F.block i).leaves ⊆ U := by
  intro x hx
  rw [F.cover]
  exact mem_union_right _ (mem_biUnion.mpr ⟨i, mem_univ _, hx⟩)

theorem SpineForest.kept_subset (F : SpineForest p q U cap k) : F.kept ⊆ U := by
  intro x hx
  obtain ⟨i, _, hx⟩ := mem_biUnion.mp hx
  exact F.block_subset i ((F.block i).kept_subset hx)

theorem SpineForest.high_not_kept (F : SpineForest p q U cap k) (j : Fin k) :
    (F.block j).high ∉ F.kept := by
  intro h
  obtain ⟨i, _, hi⟩ := mem_biUnion.mp h
  by_cases hij : i = j
  · subst i
    exact (F.block j).high_not_kept hi
  · have hd := F.block_disjoint i j hij
    have hl : (F.block j).high ∈ (F.block j).leaves := by
      simp [Component.leaves]
    exact (disjoint_left.mp hd) ((F.block i).kept_subset hi) hl

theorem SpineForest.kept_card (F : SpineForest p q U cap k) :
    F.kept.card = ∑ i : Fin k, (F.block i).kept.card := by
  apply card_biUnion
  intro i hi j hj hij
  exact (F.block_disjoint i j hij).mono (F.block i).kept_subset (F.block j).kept_subset

theorem SpineForest.card_identity (F : SpineForest p q U cap k) :
    U.card = F.kept.card + F.components := by
  have hd : Disjoint F.singles (univ.biUnion (fun i => (F.block i).leaves)) := by
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨i, _, hi⟩ := mem_biUnion.mp hy
    exact (disjoint_left.mp (F.singles_disjoint i)) hx hi
  have hb : (univ.biUnion (fun i => (F.block i).leaves)).card =
      ∑ i : Fin k, (F.block i).leaves.card := by
    apply card_biUnion
    intro i hi j hj hij
    exact F.block_disjoint i j hij
  rw [F.cover, card_union_of_disjoint hd, hb]
  simp_rw [Component.card_identity]
  rw [sum_add_distrib, ← F.kept_card]
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one,
    SpineForest.components]
  omega

theorem SpineForest.kept_before_last (F : SpineForest p q U cap (k + 1)) :
    Before p q (F.kept.erase (F.block (Fin.last k)).low)
      (F.block (Fin.last k)).low (F.block (Fin.last k)).high := by
  intro z hz
  obtain ⟨hzneq, hzmem⟩ := mem_erase.mp hz
  obtain ⟨i, _, hi⟩ := mem_biUnion.mp hzmem
  by_cases hilast : i = Fin.last k
  · subst i
    have hs : z ∈ (F.block (Fin.last k)).stem := by
      simpa only [Component.kept, mem_insert, hzneq, false_or] using hi
    exact (F.block (Fin.last k)).stem_before z hs
  · have hlt : i < Fin.last k := by
      have hv := i.isLt
      have hne : i.val ≠ k := by
        intro he
        apply hilast
        apply Fin.ext
        exact he
      change i.val < k
      omega
    have hlo : (F.block (Fin.last k)).low ∈ (F.block (Fin.last k)).leaves := by
      simp [Component.leaves]
    have hhi : (F.block (Fin.last k)).high ∈ (F.block (Fin.last k)).leaves := by
      simp [Component.leaves]
    have hl := F.leaf_separation i (Fin.last k) hlt ((F.block i).kept_subset hi) hlo
    have hh := F.leaf_separation i (Fin.last k) hlt ((F.block i).kept_subset hi) hhi
    exact ⟨hl.1, hh.1, hl.2, hh.2⟩

/-- The actual component-concatenation lemma, including the final cherry. -/
theorem SpineForest.extract (F : SpineForest p q U cap (k + 1)) :
    ∃ A : Finset α, A ⊆ U ∧ Agreement p q A ∧ A.card + F.components = U.card + 1 := by
  let B := F.block (Fin.last k)
  let A := insert B.high F.kept
  have hlo : B.low ∈ F.kept :=
    mem_biUnion.mpr ⟨Fin.last k, mem_univ _, by simp [B, Component.kept]⟩
  have hhi : B.high ∉ F.kept := F.high_not_kept (Fin.last k)
  refine ⟨A, ?_, ?_, ?_⟩
  · intro z hz
    rcases mem_insert.mp hz with rfl | hz
    · apply F.block_subset (Fin.last k)
      simp [B, Component.leaves]
    · exact F.kept_subset hz
  · right
    refine ⟨F.kept.erase B.low, B.low, B.high, B.tips_ne, notMem_erase _ _, ?_, ?_, ?_, ?_⟩
    · intro h
      exact hhi (mem_of_mem_erase h)
    · dsimp [A]
      rw [insert_comm B.low B.high, insert_erase hlo]
    · exact aligned_mono F.kept_aligned (erase_subset _ _)
    · exact F.kept_before_last
  · have hcard : A.card = F.kept.card + 1 := card_insert_of_notMem hhi
    have htotal := F.card_identity
    omega

/-- Deleting the artificial first-rank root taxon preserves a rooted restriction. -/
theorem agreement_erase_root {rho : α} (hr : p rho = 0)
    {A : Finset α} (hA : Agreement p q A) : Agreement p q (A.erase rho) := by
  rcases hA with hsmall | ⟨P, x, y, hxy, hx, hy, hset, ha, hb⟩
  · left
    exact le_trans (card_le_card (erase_subset _ _)) hsmall
  · by_cases hrx : rho = x
    · subst x
      have hP : P = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro z hz
        have h := (hb z hz).1
        omega
      subst P
      left
      simp [hset, hxy, Ne.symm hxy]
    · by_cases hry : rho = y
      · subst y
        have hP : P = ∅ := by
          apply eq_empty_iff_forall_notMem.mpr
          intro z hz
          have h := (hb z hz).2.1
          omega
        subst P
        left
        simp [hset, hxy, Ne.symm hxy]
      · right
        refine ⟨P.erase rho, x, y, hxy, ?_, ?_, ?_, ?_, ?_⟩
        · exact fun h => hx (mem_of_mem_erase h)
        · exact fun h => hy (mem_of_mem_erase h)
        · simp only [hset, erase_insert_of_ne (Ne.symm hrx), erase_insert_of_ne (Ne.symm hry)]
        · exact aligned_mono ha (erase_subset _ _)
        · intro z hz
          exact hb z (mem_of_mem_erase hz)

/-- Uniform lower-bound certificate for a literal caterpillar AAF. -/
theorem forest_compression {rho : α} (hr : p rho = 0)
    (F : SpineForest p q U cap k) :
    ∃ A : Finset α, A ⊆ U.erase rho ∧ Agreement p q A ∧
      U.card ≤ A.card + F.cost + 1 := by
  cases k with
  | zero =>
      have htotal := F.card_identity
      have hempty : F.kept = ∅ := by simp [SpineForest.kept]
      have hpos := F.components_positive
      refine ⟨∅, empty_subset _, Or.inl (by simp), ?_⟩
      simp only [hempty, card_empty, SpineForest.components] at htotal
      simp only [card_empty, zero_add, SpineForest.cost, SpineForest.components]
      omega
  | succ k =>
      obtain ⟨B, hBU, hB, hcard⟩ := F.extract
      refine ⟨B.erase rho, erase_subset_erase rho hBU, agreement_erase_root hr hB, ?_⟩
      have he : B.card ≤ (B.erase rho).card + 1 := by
        by_cases hmem : rho ∈ B
        · exact le_of_eq (card_erase_add_one hmem).symm
        · simp [erase_eq_of_notMem hmem]
      have hpos := F.components_positive
      simp only [SpineForest.cost, SpineForest.components] at *
      omega

theorem agreement_card_le_mast {A U : Finset α} (hAU : A ⊆ U)
    (hA : Agreement p q A) : A.card ≤ Mast p q U := by
  classical
  apply le_sup
  exact mem_filter.mpr ⟨mem_powerset.mpr hAU, hA⟩

theorem forest_cost_lower_bound {rho : α} (hr : p rho = 0)
    (F : SpineForest p q U cap k) :
    U.card - 1 - Mast p q (U.erase rho) ≤ F.cost := by
  obtain ⟨A, hAU, hA, hc⟩ := forest_compression hr F
  have hm := agreement_card_le_mast hAU hA
  omega

end TwoLineChallenge


namespace TwoLineChallenge
open Finset
variable {α : Type*} [DecidableEq α] {p q : α → ℕ}

theorem exists_component {A : Finset α} (hp : Function.Injective p)
    (hA : Agreement p q A) (hcard : 2 ≤ A.card) :
    ∃ B : Component p q, B.leaves = A := by
  rcases hA with hs | ⟨P, x, y, hxy, hx, hy, hset, ha, hb⟩
  · omega
  · have hpne : p x ≠ p y := fun he => hxy (hp he)
    rcases lt_or_gt_of_ne hpne with hlt | hgt
    · refine ⟨⟨P, x, y, hxy, hx, hy, hlt, ha, hb⟩, ?_⟩
      exact hset.symm
    · have hbs : Before p q P y x := by
        intro z hz
        obtain ⟨h1, h2, h3, h4⟩ := hb z hz
        exact ⟨h2, h1, h4, h3⟩
      refine ⟨⟨P, y, x, Ne.symm hxy, hy, hx, hgt, ha, hbs⟩, ?_⟩
      simp only [Component.leaves]
      exact (insert_comm y x P).trans hset.symm

theorem positive_rank {rho x : α} (hp : Function.Injective p)
    (hr : p rho = 0) (hx : x ≠ rho) : 0 < p x := by
  by_contra h
  have he : p x = 0 := Nat.eq_zero_of_not_pos h
  exact hx (hp (he.trans hr.symm))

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
  ext z
  simp only [Component.adjoinRoot, Component.leaves, mem_insert]
  tauto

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
  simp only [SpineForest.cost, SpineForest.components, singletonForest]
  rw [card_sdiff_of_subset hBU]
  omega

theorem mast_attained (U : Finset α) :
    ∃ A : Finset α, A ⊆ U ∧ Agreement p q A ∧ A.card = Mast p q U := by
  classical
  let C := U.powerset.filter (Agreement p q)
  have hC : C.Nonempty := by
    refine ⟨∅, ?_⟩
    simp only [C, mem_filter, mem_powerset]
    exact ⟨empty_subset _, Or.inl (by simp)⟩
  obtain ⟨A, hA, he⟩ := exists_mem_eq_sup C hC Finset.card
  obtain ⟨hAU, ha⟩ := mem_filter.mp hA
  exact ⟨A, mem_powerset.mp hAU, ha, he.symm⟩

theorem two_le_mast (U : Finset α) (hU : 2 ≤ U.card) : 2 ≤ Mast p q U := by
  obtain ⟨x, y, hx, hy, hxy⟩ := one_lt_card_iff.mp (by omega : 1 < U.card)
  have hs : ({x, y} : Finset α) ⊆ U := by
    intro z hz
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl <;> assumption
  have ha : Agreement p q ({x, y} : Finset α) := by
    right
    refine ⟨∅, x, y, hxy, by simp, by simp, rfl, ?_, ?_⟩
    · intro z hz; simp at hz
    · intro z hz; simp at hz
  have h := agreement_card_le_mast hs ha
  simpa [hxy] using h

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
  constructor
  · obtain ⟨A, hAU, hA, hsize⟩ := mast_attained (p := p) (q := q) (U.erase rho)
    have hA2 : 2 ≤ A.card := by
      have hm := two_le_mast (p := p) (q := q) (U.erase rho) hU
      omega
    obtain ⟨B, hB⟩ := exists_component hp hA hA2
    have hrB : rho ∉ B.leaves := by
      intro h
      have hh := hAU (hB ▸ h)
      exact (mem_erase.mp hh).1 rfl
    let C := B.adjoinRoot rho hp hq hrp hrq hrB
    have hC : C.leaves = insert rho A := by
      dsimp [C]
      rw [Component.adjoinRoot_leaves, hB]
    have hCU : C.leaves ⊆ U := by
      rw [hC]
      intro x hx
      rcases mem_insert.mp hx with rfl | hx
      · exact hrU
      · exact mem_of_mem_erase (hAU hx)
    refine ⟨singletonForest U cap C hCU, ?_⟩
    rw [singletonForest_cost, hC]
    have hrA : rho ∉ A := by
      intro h
      exact (mem_erase.mp (hAU h)).1 rfl
    rw [card_insert_of_notMem hrA, hsize]
    omega
  · intro k F
    exact forest_cost_lower_bound hrp F

theorem mast_singleton (x : α) : Mast p q ({x} : Finset α) = 1 := by
  obtain ⟨A, hAU, _, hsize⟩ := mast_attained (p := p) (q := q) ({x} : Finset α)
  have hle : A.card ≤ 1 := by simpa only [card_singleton] using card_le_card hAU
  have ha : Agreement p q ({x} : Finset α) := Or.inl (by simp)
  have hge : 1 ≤ Mast p q ({x} : Finset α) := by
    simpa only [card_singleton] using
      (agreement_card_le_mast (p := p) (q := q) (A := ({x} : Finset α))
        (U := ({x} : Finset α)) (by intro z hz; exact hz) ha)
  omega

/-- The remaining one-real-taxon case: the root marker and that taxon form
one component, attaining cost zero. Every other certificate has nonnegative cost. -/
theorem singleton_two_line_optimum (rho x : α) (cap : ℕ)
    (hp : Function.Injective p) (hrp : p rho = 0) (hne : rho ≠ x) :
    (∃ F : SpineForest p q ({rho, x} : Finset α) cap 1, F.cost = 0) ∧
    Mast p q ({x} : Finset α) = 1 ∧
    (∀ k, ∀ F : SpineForest p q ({rho, x} : Finset α) cap k, 0 ≤ F.cost) := by
  let B : Component p q := {
    stem := ∅
    low := rho
    high := x
    tips_ne := hne
    low_fresh := by simp
    high_fresh := by simp
    tips_order := by
      have hx := positive_rank hp hrp (Ne.symm hne)
      simpa only [hrp] using hx
    stem_aligned := by intro z hz; simp at hz
    stem_before := by intro z hz; simp at hz
  }
  have hB : B.leaves = ({rho, x} : Finset α) := rfl
  have hBU : B.leaves ⊆ ({rho, x} : Finset α) := by
    intro z hz
    simpa only [hB] using hz
  refine ⟨⟨singletonForest ({rho, x} : Finset α) cap B hBU, ?_⟩,
    mast_singleton (p := p) (q := q) x, ?_⟩
  · simp only [singletonForest_cost, hB, Nat.sub_self]
  · intro k F
    exact Nat.zero_le _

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
  obtain ⟨x, hx, y, hy, hxy, hpx, hpy, hqx, hqy⟩ := hl
  have hxf : x ∉ P := by
    intro h
    have hb := (he.2 x h).1
    omega
  have hyf : y ∉ P := by
    intro h
    have hb := (he.2 y h).1
    omega
  have hb : Before p q P x y := by
    intro z hz
    have h := he.2 z hz
    constructor
    · omega
    constructor
    · omega
    constructor <;> omega
  refine ⟨insert x (insert y P), ?_, ?_, ?_⟩
  · intro z hz
    simp only [mem_insert] at hz
    rcases hz with rfl | rfl | hz
    · exact hx
    · exact hy
    · exact hPU hz
  · exact Or.inr ⟨P, x, y, hxy, hxf, hyf, rfl, ha, hb⟩
  · have hxf' : x ∉ insert y P := by simp [hxy, hxf]
    rw [card_insert_of_notMem hxf', card_insert_of_notMem hyf]
    omega

theorem agreement_has_endpoint {U A : Finset α} (hAU : A ⊆ U)
    (hA : Agreement p q A) (hsize : 2 < A.card) :
    ∃ P : Finset α, P ⊆ U ∧ Aligned p q P ∧
      (∃ i, Endpoint p q P i ∧ TwoLater p q U i) ∧ P.card + 2 = A.card := by
  rcases hA with hsmall | ⟨P, x, y, hxy, hx, hy, hset, ha, hb⟩
  · omega
  · have hx' : x ∉ insert y P := by simp [hxy, hx]
    have hcard : A.card = P.card + 2 := by
      rw [hset, card_insert_of_notMem hx', card_insert_of_notMem hy]
      omega
    have hP : P.Nonempty := card_pos.mp (by omega)
    obtain ⟨i, hi, hmax⟩ := exists_mem_eq_sup P hP p
    have hend : Endpoint p q P i := by
      refine ⟨hi, ?_⟩
      intro z hz
      have hpz : p z ≤ p i := by rw [← hmax]; exact le_sup hz
      have hqz : q z ≤ q i := by
        by_contra hn
        have hq' : q i < q z := Nat.lt_of_not_ge hn
        have hp' := (ha i hi z hz).mpr hq'
        omega
      exact ⟨hpz, hqz⟩
    have hPU : P ⊆ U := by
      intro z hz
      apply hAU
      simp [hset, hz]
    refine ⟨P, hPU, ha, ⟨i, hend, ?_⟩, hcard.symm⟩
    have hxu : x ∈ U := hAU (by simp [hset])
    have hyu : y ∈ U := hAU (by simp [hset])
    exact ⟨x, hxu, y, hyu, hxy, hb i hi⟩

/-- Exact finite score formula used by the O(n log n) LIS implementation. -/
theorem mast_prefix_formula (U : Finset α) (hU : 2 ≤ U.card) :
    Mast p q U = 2 + PrefixMaximum p q U := by
  classical
  apply Nat.le_antisymm
  · obtain ⟨A, hAU, hA, hsize⟩ := mast_attained (p := p) (q := q) U
    by_cases hsmall : A.card ≤ 2
    · omega
    · obtain ⟨P, hPU, ha, he, hc⟩ := agreement_has_endpoint hAU hA (by omega)
      have hle : P.card ≤ PrefixMaximum p q U := by
        apply le_sup
        exact mem_filter.mpr ⟨mem_powerset.mpr hPU, ha, he⟩
      omega
  · let C := U.powerset.filter (fun P =>
      Aligned p q P ∧ ∃ i, Endpoint p q P i ∧ TwoLater p q U i)
    by_cases hC : C.Nonempty
    · obtain ⟨P, hP, hc⟩ := exists_mem_eq_sup C hC Finset.card
      obtain ⟨hPU, ha, i, he, hl⟩ := mem_filter.mp hP
      obtain ⟨A, hAU, hA, hsize⟩ := eligible_endpoint_extends
        (mem_powerset.mp hPU) ha he hl
      have hle := agreement_card_le_mast hAU hA
      change 2 + C.sup Finset.card ≤ Mast p q U
      omega
    · have hempty : C = ∅ := not_nonempty_iff_eq_empty.mp hC
      have hz : PrefixMaximum p q U = 0 := by
        change C.sup Finset.card = 0
        rw [hempty]
        rfl
      rw [hz, add_zero]
      exact two_le_mast U hU

end TwoLineChallenge

