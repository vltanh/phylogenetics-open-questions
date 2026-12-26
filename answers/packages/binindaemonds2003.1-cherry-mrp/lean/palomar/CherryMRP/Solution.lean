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

@[simp] theorem mem_pairs {X e : Finset α} :
    e ∈ pairs X ↔ e ⊆ X ∧ e.card = 2 := by
  simp [pairs]

@[simp] theorem leafStates_empty (X : Finset α) : leafStates X ∅ = ∅ := by
  simp [leafStates]

theorem leafStates_singleton {X C : Finset α} (hC : C ⊆ X) :
    leafStates X {C} = C := by
  ext x
  by_cases hx : x ∈ C
  · simp [leafStates, Finset.filter_insert, Finset.filter_singleton, hx, hC hx]
  · simp [leafStates, Finset.filter_insert, Finset.filter_singleton, hx]

theorem leafStates_pair {X : Finset α} {a b : α}
    (ha : a ∈ X) (hb : b ∈ X) (hab : a ≠ b) :
    leafStates X {{a}, {b}} = ({a, b} : Finset α) := by
  have hs : ({a} : Finset α) ≠ {b} := by simpa using hab
  ext x
  by_cases hxa : x = a
  · subst x; simp [leafStates, Finset.filter_insert, Finset.filter_singleton, ha, hab, hab.symm, hs]
  · by_cases hxb : x = b
    · subst x; simp [leafStates, Finset.filter_insert, Finset.filter_singleton, hb, hab, hab.symm, hs]
    · simp [leafStates, Finset.filter_insert, Finset.filter_singleton, hxa, hxb, hs]

theorem fitch_spec {X A : Finset α} {H : Family α}
    (h : ∃ k, Feasible X H A k) : Feasible X H A (fitchScore X H A) := by
  classical
  simp only [fitchScore, dif_pos h]
  exact Nat.find_spec h

theorem fitch_le {X A : Finset α} {H : Family α} {k : ℕ}
    (h : Feasible X H A k) : fitchScore X H A ≤ k := by
  have hex : ∃ j, Feasible X H A j := ⟨k, h⟩
  classical
  simp only [fitchScore, dif_pos hex]
  exact Nat.find_min' hex h

theorem fitch_pos {X A : Finset α} {H : Family α}
    (hA : A.Nonempty) (hex : ∃ k, Feasible X H A k) : 0 < fitchScore X H A := by
  rcases fitch_spec hex with ⟨D, hDH, hcard, hstates⟩
  by_contra h
  have hz : D.card = 0 := by omega
  have hD : D = ∅ := Finset.card_eq_zero.mp hz
  subst D
  have : A = ∅ := by simpa using hstates.symm
  exact hA.ne_empty this

theorem one_change_iff {X A : Finset α} {H : Family α}
    (hH : IsHierarchy X H) (hA : A.Nonempty) (hAX : A ⊆ X)
    (hex : ∃ k, Feasible X H A k) :
    fitchScore X H A = 1 ↔ A ∈ H := by
  constructor
  · intro h
    rcases fitch_spec hex with ⟨D, hDH, hcard, hstates⟩
    rw [h] at hcard
    rcases Finset.card_eq_one.mp hcard with ⟨C, rfl⟩
    have hCH : C ∈ H := hDH (by simp)
    have hCX : C ⊆ X := (hH.2.2.1 C hCH).2
    rw [leafStates_singleton hCX] at hstates
    simpa [← hstates] using hCH
  · intro hAH
    have hf : Feasible X H A 1 := by
      refine ⟨{A}, ?_, by simp, leafStates_singleton hAX⟩
      simpa using hAH
    have hle := fitch_le hf
    have hpos := fitch_pos hA hex
    omega

set_option maxHeartbeats 800000 in
/-- Literal pair-character parsimony, including arbitrary multifurcations. -/
theorem pair_character_cost {X e : Finset α} {H : Family α}
    (hH : IsHierarchy X H) (he : e ∈ pairs X) :
    fitchScore X H e = if e ∈ H then 1 else 2 := by
  rcases mem_pairs.mp he with ⟨heX, hecard⟩
  rcases Finset.card_eq_two.mp hecard with ⟨a, b, hab, rfl⟩
  have ha : a ∈ X := heX (by simp)
  have hb : b ∈ X := heX (by simp)
  have hs : ({a} : Finset α) ≠ {b} := by simpa using hab
  have hf : Feasible X H ({a, b} : Finset α) 2 := by
    have heq := leafStates_pair (X := X) (a := a) (b := b) ha hb hab
    have hcard : ({{a}, {b}} : Family α).card = 2 := by simp [hs]
    refine ⟨_, ?_, hcard, ?_⟩
    swap
    · exact heq
    intro C hC
    simp only [Finset.mem_insert, Finset.mem_singleton] at hC
    rcases hC with rfl | rfl
    · exact hH.2.1 a ha
    · exact hH.2.1 b hb
  have hex : ∃ k, Feasible X H ({a, b} : Finset α) k := ⟨2, hf⟩
  have hpos := fitch_pos (Finset.insert_nonempty a {b}) hex
  have hle := fitch_le hf
  have hone := one_change_iff hH (Finset.insert_nonempty a {b}) heX hex
  split_ifs with hmem
  · exact hone.mpr hmem
  · have hne : fitchScore X H ({a, b} : Finset α) ≠ 1 := by
      intro h; exact hmem (hone.mp h)
    omega

/-- The mathematical objective is derived from state-change parsimony. -/
theorem mrp_score_identity {X : Finset α} {H : Family α}
    (w : Finset α → ℚ) (hH : IsHierarchy X H) :
    mrpScore X w H = 2 * totalWeight X w - weight w (cherries X H) := by
  classical
  unfold mrpScore totalWeight weight cherries
  rw [Finset.sum_filter, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro e he
  rw [pair_character_cost hH he]
  by_cases h : e ∈ H <;> simp [h] <;> ring

end

noncomputable section
open scoped BigOperators
variable {α : Type*} [DecidableEq α]

@[simp] theorem matching_empty : Matching (∅ : Family α) := by simp [Matching]

@[simp] theorem weight_empty (w : Finset α → ℚ) : weight w ∅ = 0 := by simp [weight]

@[simp] theorem mem_matchingFamily {E M : Family α} :
    M ∈ matchingFamily E ↔ M ⊆ E ∧ Matching M := by
  classical
  simp [matchingFamily]

theorem matching_mono {M N : Family α} (hM : Matching M) (hNM : N ⊆ M) :
    Matching N := by
  exact ⟨fun e he => hM.1 e (hNM he),
    fun e he f hf hne => hM.2 e (hNM he) f (hNM hf) hne⟩

theorem weight_le_number {E M : Family α} (w : Finset α → ℚ)
    (hME : M ⊆ E) (hM : Matching M) : weight w M ≤ matchingNumber E w := by
  classical
  unfold matchingNumber
  exact Finset.le_max' _ _ (Finset.mem_image_of_mem _ (mem_matchingFamily.mpr ⟨hME, hM⟩))

theorem number_le {E : Family α} {w : Finset α → ℚ} {b : ℚ}
    (h : ∀ M, M ⊆ E → Matching M → weight w M ≤ b) :
    matchingNumber E w ≤ b := by
  classical
  unfold matchingNumber
  apply Finset.max'_le
  intro v hv
  rcases Finset.mem_image.mp hv with ⟨M, hM, rfl⟩
  exact h M (mem_matchingFamily.mp hM).1 (mem_matchingFamily.mp hM).2

theorem exists_max_matching (E : Family α) (w : Finset α → ℚ) :
    ∃ M, MaxMatching E w M := by
  classical
  have hne : (matchingFamily E).Nonempty := ⟨∅, by simp⟩
  obtain ⟨M, hM, hmax⟩ := Finset.exists_max_image (matchingFamily E) (weight w) hne
  rcases mem_matchingFamily.mp hM with ⟨hME, hmatch⟩
  refine ⟨M, hME, hmatch, le_antisymm (weight_le_number w hME hmatch) ?_⟩
  exact number_le (fun N hNE hN => hmax N (mem_matchingFamily.mpr ⟨hNE, hN⟩))

theorem number_mono {E F : Family α} (w : Finset α → ℚ) (hEF : E ⊆ F) :
    matchingNumber E w ≤ matchingNumber F w := by
  exact number_le (fun M hME hM => weight_le_number w (hME.trans hEF) hM)

theorem number_nonnegative (E : Family α) (w : Finset α → ℚ) :
    0 ≤ matchingNumber E w := by
  simpa using weight_le_number w (Finset.empty_subset E) matching_empty

theorem weight_mono {M N : Family α} {w : Finset α → ℚ}
    (hMN : M ⊆ N) (hw : ∀ e ∈ N, 0 ≤ w e) : weight w M ≤ weight w N := by
  unfold weight
  exact Finset.sum_le_sum_of_subset_of_nonneg hMN (fun e he _ => hw e he)

theorem matching_union {M N : Family α}
    (hM : Matching M) (hN : Matching N)
    (hc : ∀ e ∈ M, ∀ f ∈ N, Disjoint e f) : Matching (M ∪ N) := by
  constructor
  · intro e he
    rcases Finset.mem_union.mp he with he | he
    · exact hM.1 e he
    · exact hN.1 e he
  · intro e he f hf hne
    rcases Finset.mem_union.mp he with he | he <;>
      rcases Finset.mem_union.mp hf with hf | hf
    · exact hM.2 e he f hf hne
    · exact hc e he f hf
    · exact (hc f hf e he).symm
    · exact hN.2 e he f hf hne

theorem cross_disjoint_edges {E F : Family α}
    (hE : ∀ e ∈ E, e.Nonempty)
    (hc : ∀ e ∈ E, ∀ f ∈ F, Disjoint e f) : Disjoint E F := by
  apply Finset.disjoint_left.mpr
  intro e he hf
  have hd := hc e he e hf
  rcases hE e he with ⟨x, hx⟩
  exact Finset.disjoint_left.mp hd hx hx

/-- Independent vertex blocks factorize weighted matching exactly. -/
theorem matching_number_union {E F : Family α} (w : Finset α → ℚ)
    (hE : ∀ e ∈ E, e.card = 2) (hF : ∀ e ∈ F, e.card = 2)
    (hc : ∀ e ∈ E, ∀ f ∈ F, Disjoint e f) :
    matchingNumber (E ∪ F) w = matchingNumber E w + matchingNumber F w := by
  classical
  have hEF : Disjoint E F := cross_disjoint_edges
    (fun e he => Finset.card_pos.mp (by rw [hE e he]; omega)) hc
  apply le_antisymm
  · apply number_le
    intro M hM hmatch
    let A := M ∩ E
    let B := M ∩ F
    have hA : A ⊆ E := Finset.inter_subset_right
    have hB : B ⊆ F := Finset.inter_subset_right
    have hmA : Matching A := matching_mono hmatch Finset.inter_subset_left
    have hmB : Matching B := matching_mono hmatch Finset.inter_subset_left
    have hAB : Disjoint A B := hEF.mono hA hB
    have hun : A ∪ B = M := by
      ext e
      simp only [A, B, Finset.mem_union, Finset.mem_inter]
      constructor
      · tauto
      · intro he
        have : e ∈ E ∨ e ∈ F := Finset.mem_union.mp (hM he)
        tauto
    have hw : weight w M = weight w A + weight w B := by
      rw [← hun]
      exact Finset.sum_union hAB
    rw [hw]
    exact add_le_add (weight_le_number w hA hmA) (weight_le_number w hB hmB)
  · obtain ⟨M, hME, hM, hvM⟩ := exists_max_matching E w
    obtain ⟨N, hNF, hN, hvN⟩ := exists_max_matching F w
    have hm : Matching (M ∪ N) := matching_union hM hN
      (fun e he f hf => hc e (hME he) f (hNF hf))
    have hsub : M ∪ N ⊆ E ∪ F := Finset.union_subset_union hME hNF
    have hd : Disjoint M N := hEF.mono hME hNF
    have hw : weight w (M ∪ N) = weight w M + weight w N := Finset.sum_union hd
    have hh := weight_le_number w hsub hm
    rw [hw, hvM, hvN] at hh
    exact hh

/-- The two induced taxon graphs in a clade query are independent. -/
theorem split_number (X C : Finset α) (w : Finset α → ℚ) :
    matchingNumber (splitPairs X C) w =
      matchingNumber (pairs C) w + matchingNumber (pairs (X \ C)) w := by
  apply matching_number_union w
  · intro e he; exact (mem_pairs.mp he).2
  · intro e he; exact (mem_pairs.mp he).2
  · intro e he f hf
    apply Finset.disjoint_left.mpr
    intro x hx hxf
    have hxC := (mem_pairs.mp he).1 hx
    have hxout := (mem_pairs.mp hf).1 hxf
    exact (Finset.mem_sdiff.mp hxout).2 hxC

end

noncomputable section
open scoped BigOperators
variable {α : Type*} [DecidableEq α]

theorem hierarchy_cherries_matching {X : Finset α} {H : Family α}
    (hH : IsHierarchy X H) : Matching (cherries X H) := by
  constructor
  · intro e he
    exact (mem_pairs.mp (Finset.mem_filter.mp he).1).2
  · intro e he f hf hne
    rcases Finset.mem_filter.mp he with ⟨heX, heH⟩
    rcases Finset.mem_filter.mp hf with ⟨hfX, hfH⟩
    have hec := (mem_pairs.mp heX).2
    have hfc := (mem_pairs.mp hfX).2
    rcases hH.2.2.2 e heH f hfH with h | h | h
    · exact False.elim (hne (Finset.eq_of_subset_of_card_le h (by omega)))
    · exact False.elim (hne (Finset.eq_of_subset_of_card_le h (by omega)).symm)
    · exact h

theorem cherries_subset (X : Finset α) (H : Family α) : cherries X H ⊆ pairs X :=
  Finset.filter_subset _ _

theorem cherries_mem {X e : Finset α} {H : Family α} (he : e ∈ pairs X) :
    e ∈ cherries X H ↔ e ∈ H := by simp [cherries, he]

theorem mem_starMatching {X e : Finset α} {M : Family α} :
    e ∈ starMatching X M ↔
      e = X ∨ (∃ x ∈ X, ({x} : Finset α) = e) ∨ e ∈ M := by
  simp [starMatching, or_assoc]

theorem star_matching_hierarchy {X : Finset α} {M : Family α}
    (hX : X.Nonempty) (hMX : M ⊆ pairs X) (hM : Matching M) :
    IsHierarchy X (starMatching X M) := by
  have bound : ∀ A ∈ starMatching X M, A.Nonempty ∧ A ⊆ X := by
    intro A hA
    rcases mem_starMatching.mp hA with rfl | hs | hm
    · exact ⟨hX, Finset.Subset.refl _⟩
    · rcases hs with ⟨x, hx, rfl⟩
      exact ⟨Finset.singleton_nonempty x, by simpa using hx⟩
    · have hh := mem_pairs.mp (hMX hm)
      exact ⟨Finset.card_pos.mp (by rw [hh.2]; omega), hh.1⟩
  refine ⟨by simp [starMatching], ?_, bound, ?_⟩
  · intro x hx
    exact mem_starMatching.mpr (Or.inr (Or.inl ⟨x, hx, rfl⟩))
  · intro A hA B hB
    rcases mem_starMatching.mp hA with rfl | hsA | hmA
    · exact Or.inr (Or.inl (bound B hB).2)
    · rcases hsA with ⟨x, hx, rfl⟩
      by_cases hxB : x ∈ B
      · exact Or.inl (by simpa using hxB)
      · exact Or.inr (Or.inr (by simpa using hxB))
    · rcases mem_starMatching.mp hB with rfl | hsB | hmB
      · exact Or.inl (bound A (mem_starMatching.mpr (Or.inr (Or.inr hmA)))).2
      · rcases hsB with ⟨x, hx, rfl⟩
        by_cases hxA : x ∈ A
        · exact Or.inr (Or.inl (by simpa using hxA))
        · exact Or.inr (Or.inr (by simpa using hxA))
      · by_cases hAB : A = B
        · exact Or.inl (hAB ▸ Finset.Subset.refl _)
        · exact Or.inr (Or.inr (hM.2 A hmA B hmB hAB))

/-- The coarsest witness adds precisely the matching's pair clusters. -/
theorem star_matching_cherries {X : Finset α} {M : Family α}
    (hn : 3 ≤ X.card) (hMX : M ⊆ pairs X) :
    cherries X (starMatching X M) = M := by
  ext e
  constructor
  · intro he
    rcases Finset.mem_filter.mp he with ⟨heX, heH⟩
    have hec := (mem_pairs.mp heX).2
    rcases mem_starMatching.mp heH with hroot | hs | hM
    · subst e; omega
    · rcases hs with ⟨x, hx, hxe⟩
      rw [← hxe] at hec
      simp at hec
    · exact hM
  · intro he
    exact Finset.mem_filter.mpr ⟨hMX he, mem_starMatching.mpr (Or.inr (Or.inr he))⟩

theorem split_pairs_subset {X C : Finset α} (hCX : C ⊆ X) :
    splitPairs X C ⊆ pairs X := by
  intro e he
  rcases Finset.mem_union.mp he with he | he
  · rcases mem_pairs.mp he with ⟨heC, hecard⟩
    exact mem_pairs.mpr ⟨heC.trans hCX, hecard⟩
  · rcases mem_pairs.mp he with ⟨heC, hecard⟩
    exact mem_pairs.mpr ⟨heC.trans Finset.sdiff_subset, hecard⟩

/-- Every cherry of a tree displaying C stays on one side of C. -/
theorem clade_cherries_split {X C : Finset α} {H : Family α}
    (hH : IsHierarchy X H) (hC : C ∈ H) (hc : 2 ≤ C.card) :
    cherries X H ⊆ splitPairs X C := by
  intro e he
  rcases Finset.mem_filter.mp he with ⟨heX, heH⟩
  rcases mem_pairs.mp heX with ⟨hebound, hecard⟩
  rcases hH.2.2.2 e heH C hC with heC | hCe | hd
  · exact Finset.mem_union_left _ (mem_pairs.mpr ⟨heC, hecard⟩)
  · have heq : C = e := Finset.eq_of_subset_of_card_le hCe (by omega)
    exact Finset.mem_union_left _ (mem_pairs.mpr ⟨by simpa [heq], hecard⟩)
  · apply Finset.mem_union_right
    apply mem_pairs.mpr
    refine ⟨?_, hecard⟩
    intro x hx
    exact Finset.mem_sdiff.mpr ⟨hebound hx, fun hxC => Finset.disjoint_left.mp hd hx hxC⟩

theorem with_clade_hierarchy {X C : Finset α} {M : Family α}
    (hX : X.Nonempty) (hC : C.Nonempty) (hCX : C ⊆ X)
    (hMsplit : M ⊆ splitPairs X C) (hM : Matching M) :
    IsHierarchy X (withClade X C M) := by
  have hMX := hMsplit.trans (split_pairs_subset hCX)
  have hH := star_matching_hierarchy hX hMX hM
  have compat : ∀ A ∈ starMatching X M, C ⊆ A ∨ A ⊆ C ∨ Disjoint C A := by
    intro A hA
    rcases mem_starMatching.mp hA with rfl | hs | hm
    · exact Or.inl hCX
    · rcases hs with ⟨x, hx, rfl⟩
      by_cases hxC : x ∈ C
      · exact Or.inr (Or.inl (by simpa using hxC))
      · exact Or.inr (Or.inr (by simpa using hxC))
    · rcases Finset.mem_union.mp (hMsplit hm) with hin | hout
      · exact Or.inr (Or.inl (mem_pairs.mp hin).1)
      · apply Or.inr; apply Or.inr
        apply Finset.disjoint_left.mpr
        intro x hxC hxA
        exact (Finset.mem_sdiff.mp ((mem_pairs.mp hout).1 hxA)).2 hxC
  refine ⟨by simp [withClade, hH.1], ?_, ?_, ?_⟩
  · intro x hx
    exact Finset.mem_insert_of_mem (hH.2.1 x hx)
  · intro A hA
    rcases Finset.mem_insert.mp hA with rfl | hA
    · exact ⟨hC, hCX⟩
    · exact hH.2.2.1 A hA
  · intro A hA B hB
    rcases Finset.mem_insert.mp hA with rfl | hAstar
    · rcases Finset.mem_insert.mp hB with rfl | hB
      · exact Or.inl (Finset.Subset.refl _)
      · exact compat B hB
    · rcases Finset.mem_insert.mp hB with rfl | hB
      · rcases compat A hAstar with h | h | h
        · exact Or.inr (Or.inl h)
        · exact Or.inl h
        · exact Or.inr (Or.inr h.symm)
      · exact hH.2.2.2 A hAstar B hB

/-- A prescribed matching survives the addition of its noncrossing clade. -/
theorem matching_subset_with_clade_cherries {X C : Finset α} {M : Family α}
    (hMX : M ⊆ pairs X) : M ⊆ cherries X (withClade X C M) := by
  intro e he
  apply Finset.mem_filter.mpr
  refine ⟨hMX he, ?_⟩
  exact Finset.mem_insert_of_mem (mem_starMatching.mpr (Or.inr (Or.inr he)))

end

noncomputable section
open scoped BigOperators
variable {α : Type*} [DecidableEq α]

theorem mrp_lower_bound {X : Finset α} {H : Family α}
    (w : Finset α → ℚ) (hH : IsHierarchy X H) :
    2 * totalWeight X w - matchingNumber (pairs X) w ≤ mrpScore X w H := by
  rw [mrp_score_identity w hH]
  have hh := weight_le_number w (cherries_subset X H) (hierarchy_cherries_matching hH)
  linarith

theorem maximum_matching_tree {X : Finset α} {M : Family α}
    (w : Finset α → ℚ) (hn : 3 ≤ X.card) (hM : MaxMatching (pairs X) w M) :
    IsHierarchy X (starMatching X M) ∧
    mrpScore X w (starMatching X M) = 2 * totalWeight X w - matchingNumber (pairs X) w := by
  have hX : X.Nonempty := Finset.card_pos.mp (by omega)
  have hH := star_matching_hierarchy hX hM.1 hM.2.1
  refine ⟨hH, ?_⟩
  rw [mrp_score_identity w hH, star_matching_cherries hn hM.1, hM.2.2]

/-- A matching gives an actual optimal rooted tree, at unrestricted taxon count. -/
theorem minimum_mrp_score (X : Finset α) (w : Finset α → ℚ) (hn : 3 ≤ X.card) :
    (∃ H, IsHierarchy X H ∧
      mrpScore X w H = 2 * totalWeight X w - matchingNumber (pairs X) w) ∧
    ∀ H, IsHierarchy X H →
      2 * totalWeight X w - matchingNumber (pairs X) w ≤ mrpScore X w H := by
  obtain ⟨M, hM⟩ := exists_max_matching (pairs X) w
  exact ⟨⟨starMatching X M, maximum_matching_tree w hn hM⟩,
    fun H hH => mrp_lower_bound w hH⟩

theorem optimal_iff_value {X : Finset α} {H : Family α}
    (w : Finset α → ℚ) (hn : 3 ≤ X.card) (hH : IsHierarchy X H) :
    Optimal X w H ↔
      mrpScore X w H = 2 * totalWeight X w - matchingNumber (pairs X) w := by
  constructor
  · intro hopt
    obtain ⟨K, hK, hv⟩ := (minimum_mrp_score X w hn).1
    have hle := hopt.2 K hK
    have hge := mrp_lower_bound w hH
    rw [hv] at hle
    exact le_antisymm hle hge
  · intro hv
    refine ⟨hH, ?_⟩
    intro K hK
    rw [hv]
    exact mrp_lower_bound w hK

/-- All optimal topologies, not just one selected optimum. -/
theorem optimizer_characterization {X : Finset α} {H : Family α}
    (w : Finset α → ℚ) (hn : 3 ≤ X.card) (hH : IsHierarchy X H) :
    Optimal X w H ↔ MaxMatching (pairs X) w (cherries X H) := by
  rw [optimal_iff_value w hn hH, mrp_score_identity w hH]
  have hm := hierarchy_cherries_matching hH
  have hs := cherries_subset X H
  simp only [MaxMatching, hs, hm, true_and]
  constructor <;> intro h <;> linarith

/-- Exact constrained cost: both a universal lower bound and a witness. -/
theorem forced_clade_minimum {X C : Finset α} (w : Finset α → ℚ)
    (hn : 3 ≤ X.card) (hCX : C ⊆ X) (hc : 2 ≤ C.card)
    (hw : Nonnegative X w) :
    (∃ H, IsHierarchy X H ∧ C ∈ H ∧
      mrpScore X w H = 2 * totalWeight X w - matchingNumber (splitPairs X C) w) ∧
    (∀ H, IsHierarchy X H → C ∈ H →
      2 * totalWeight X w - matchingNumber (splitPairs X C) w ≤ mrpScore X w H) := by
  have hX : X.Nonempty := Finset.card_pos.mp (by omega)
  have hC : C.Nonempty := Finset.card_pos.mp (by omega)
  have lower : ∀ H, IsHierarchy X H → C ∈ H →
      2 * totalWeight X w - matchingNumber (splitPairs X C) w ≤ mrpScore X w H := by
    intro H hH hCH
    rw [mrp_score_identity w hH]
    have hweight := weight_le_number w (clade_cherries_split hH hCH hc)
      (hierarchy_cherries_matching hH)
    linarith
  refine ⟨?_, lower⟩
  obtain ⟨M, hMS, hM, hvM⟩ := exists_max_matching (splitPairs X C) w
  let H := withClade X C M
  have hH : IsHierarchy X H := with_clade_hierarchy hX hC hCX hMS hM
  have hCH : C ∈ H := by simp [H, withClade]
  have hMX := hMS.trans (split_pairs_subset hCX)
  have hsub : M ⊆ cherries X H := matching_subset_with_clade_cherries hMX
  have hup : weight w M ≤ weight w (cherries X H) :=
    weight_mono hsub (fun e he => hw e (cherries_subset X H he))
  have hlo := lower H hH hCH
  refine ⟨H, hH, hCH, ?_⟩
  rw [mrp_score_identity w hH] at hlo ⊢
  rw [hvM] at hup
  linarith

/-- The forcing penalty separates into two induced matching problems. -/
theorem clade_cost_decomposition {X C : Finset α} (w : Finset α → ℚ)
    (hn : 3 ≤ X.card) (hCX : C ⊆ X) (hc : 2 ≤ C.card)
    (hw : Nonnegative X w) :
    (∃ H, IsHierarchy X H ∧ C ∈ H ∧
      mrpScore X w H = 2 * totalWeight X w -
        matchingNumber (pairs C) w - matchingNumber (pairs (X \ C)) w) ∧
    (∀ H, IsHierarchy X H → C ∈ H →
      2 * totalWeight X w - matchingNumber (pairs C) w -
        matchingNumber (pairs (X \ C)) w ≤ mrpScore X w H) := by
  have h := forced_clade_minimum w hn hCX hc hw
  rw [split_number] at h
  simpa only [sub_add_eq_sub_sub] using h

theorem clade_possible_iff {X C : Finset α} (w : Finset α → ℚ)
    (hn : 3 ≤ X.card) (hCX : C ⊆ X) (hc : 2 ≤ C.card)
    (hw : Nonnegative X w) :
    (∃ H, Optimal X w H ∧ C ∈ H) ↔
      matchingNumber (pairs C) w + matchingNumber (pairs (X \ C)) w =
        matchingNumber (pairs X) w := by
  rw [← split_number]
  constructor
  · rintro ⟨H, hopt, hCH⟩
    have hv := (optimal_iff_value w hn hopt.1).mp hopt
    have hlo := (forced_clade_minimum w hn hCX hc hw).2 H hopt.1 hCH
    have hup := number_mono w (split_pairs_subset hCX)
    linarith
  · intro hv
    obtain ⟨H, hH, hCH, hscore⟩ := (forced_clade_minimum w hn hCX hc hw).1
    refine ⟨H, (optimal_iff_value w hn hH).mpr ?_, hCH⟩
    simpa [hv] using hscore

/-- Excluding a specified pair has the exact graph-edge deletion cost. -/
theorem forbidden_pair_minimum {X e : Finset α} (w : Finset α → ℚ)
    (hn : 3 ≤ X.card) (he : e ∈ pairs X) :
    (∃ H, IsHierarchy X H ∧ e ∉ H ∧
      mrpScore X w H = 2 * totalWeight X w - matchingNumber ((pairs X).erase e) w) ∧
    (∀ H, IsHierarchy X H → e ∉ H →
      2 * totalWeight X w - matchingNumber ((pairs X).erase e) w ≤ mrpScore X w H) := by
  have hX : X.Nonempty := Finset.card_pos.mp (by omega)
  have lower : ∀ H, IsHierarchy X H → e ∉ H →
      2 * totalWeight X w - matchingNumber ((pairs X).erase e) w ≤ mrpScore X w H := by
    intro H hH hnH
    have hs : cherries X H ⊆ (pairs X).erase e := by
      intro f hf
      refine Finset.mem_erase.mpr ⟨?_, cherries_subset X H hf⟩
      intro hfe
      subst f
      exact hnH ((cherries_mem he).mp hf)
    have hh := weight_le_number w hs (hierarchy_cherries_matching hH)
    rw [mrp_score_identity w hH]
    linarith
  refine ⟨?_, lower⟩
  obtain ⟨M, hME, hM, hvM⟩ := exists_max_matching ((pairs X).erase e) w
  have hMX : M ⊆ pairs X := hME.trans (Finset.erase_subset _ _)
  have hH := star_matching_hierarchy hX hMX hM
  have hmiss : e ∉ starMatching X M := by
    intro heH
    have hec : e ∈ cherries X (starMatching X M) := (cherries_mem he).mpr heH
    rw [star_matching_cherries hn hMX] at hec
    have : e ∈ (pairs X).erase e := hME hec
    simpa using this
  refine ⟨starMatching X M, hH, hmiss, ?_⟩
  rw [mrp_score_identity w hH, star_matching_cherries hn hMX, hvM]

theorem forced_pair_iff {X e : Finset α} (w : Finset α → ℚ)
    (hn : 3 ≤ X.card) (he : e ∈ pairs X) :
    (∀ H, Optimal X w H → e ∈ H) ↔
      matchingNumber ((pairs X).erase e) w < matchingNumber (pairs X) w := by
  constructor
  · intro hforced
    have hle := number_mono w (Finset.erase_subset e (pairs X))
    by_contra hnlt
    have heq : matchingNumber ((pairs X).erase e) w = matchingNumber (pairs X) w := by
      linarith
    obtain ⟨H, hH, hmiss, hv⟩ := (forbidden_pair_minimum w hn he).1
    have hopt : Optimal X w H := (optimal_iff_value w hn hH).mpr (by simpa [heq] using hv)
    exact hmiss (hforced H hopt)
  · intro hstrict H hopt
    by_contra hmiss
    have hlo := (forbidden_pair_minimum w hn he).2 H hopt.1 hmiss
    have hv := (optimal_iff_value w hn hopt.1).mp hopt
    linarith

/-- No larger proper clade is forced: a coarsest matching witness omits it. -/
theorem larger_clade_not_forced {X C : Finset α} (w : Finset α → ℚ)
    (hn : 3 ≤ X.card) (hc : 2 < C.card) (hproper : C ≠ X) :
    ∃ H, Optimal X w H ∧ C ∉ H := by
  obtain ⟨M, hM⟩ := exists_max_matching (pairs X) w
  have hH := maximum_matching_tree w hn hM
  refine ⟨starMatching X M, (optimal_iff_value w hn hH.1).mpr hH.2, ?_⟩
  intro hC
  rcases mem_starMatching.mp hC with hroot | hs | hm
  · exact hproper hroot
  · rcases hs with ⟨x, hx, hxe⟩
    rw [← hxe] at hc
    simp at hc
  · have hcard := hM.2.1.1 C hm
    omega

/-- Exact nontrivial strict consensus of all optimal rooted trees. -/
theorem strict_consensus_characterization {X C : Finset α} (w : Finset α → ℚ)
    (hn : 3 ≤ X.card) (hCX : C ⊆ X) (hc : 2 ≤ C.card) (hproper : C ≠ X) :
    (∀ H, Optimal X w H → C ∈ H) ↔
      C.card = 2 ∧
        matchingNumber ((pairs X).erase C) w < matchingNumber (pairs X) w := by
  by_cases htwo : C.card = 2
  · rw [forced_pair_iff w hn (mem_pairs.mpr ⟨hCX, htwo⟩)]
    simp [htwo]
  · have hlarge : 2 < C.card := by omega
    obtain ⟨H, hopt, hmiss⟩ := larger_clade_not_forced w hn hlarge hproper
    constructor
    · intro h; exact False.elim (hmiss (h H hopt))
    · intro h; exact False.elim (htwo h.1)

end

noncomputable section
open scoped BigOperators
variable {α : Type*} [DecidableEq α]

/-- Complete a finite hierarchy to a maximal (binary) hierarchy. -/
theorem exists_binary_refinement {X : Finset α} {H : Family α}
    (hH : IsHierarchy X H) :
    ∃ K, BinaryHierarchy X K ∧ H ⊆ K := by
  classical
  let F := X.powerset.powerset.filter fun K => IsHierarchy X K ∧ H ⊆ K
  have hHmem : H ∈ F := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_powerset.mpr ?_, hH, Finset.Subset.refl _⟩
    intro A hA
    exact Finset.mem_powerset.mpr (hH.2.2.1 A hA).2
  obtain ⟨K, hK, hmax⟩ := Finset.exists_max_image F Finset.card ⟨H, hHmem⟩
  rcases (Finset.mem_filter.mp hK).2 with ⟨hKH, hHK⟩
  refine ⟨K, ⟨hKH, ?_⟩, hHK⟩
  intro J hJ hKJ
  have hJF : J ∈ F := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_powerset.mpr ?_, hJ, hHK.trans hKJ⟩
    intro A hA
    exact Finset.mem_powerset.mpr (hJ.2.2.1 A hA).2
  exact (Finset.eq_of_subset_of_card_le hKJ (hmax J hJF)).symm

theorem refinement_score_le {X : Finset α} {H K : Family α}
    (w : Finset α → ℚ) (hH : IsHierarchy X H) (hK : IsHierarchy X K)
    (hHK : H ⊆ K) (hw : Nonnegative X w) : mrpScore X w K ≤ mrpScore X w H := by
  have hsub : cherries X H ⊆ cherries X K := by
    intro e he
    rcases Finset.mem_filter.mp he with ⟨heX, heH⟩
    exact Finset.mem_filter.mpr ⟨heX, hHK heH⟩
  have hh := weight_mono hsub (fun e he => hw e (cherries_subset X K he))
  rw [mrp_score_identity w hH, mrp_score_identity w hK]
  linarith

theorem optimal_refinement {X : Finset α} {H K : Family α}
    (w : Finset α → ℚ) (hopt : Optimal X w H) (hK : IsHierarchy X K)
    (hHK : H ⊆ K) (hw : Nonnegative X w) : Optimal X w K := by
  refine ⟨hK, ?_⟩
  intro J hJ
  exact (refinement_score_le w hopt.1 hK hHK hw).trans (hopt.2 J hJ)

theorem binary_optimal_of_optimal {X : Finset α} {H : Family α}
    {w : Finset α → ℚ} (hopt : Optimal X w H) (hbin : BinaryHierarchy X H) :
    BinaryOptimal X w H :=
  ⟨hbin, fun K hK => hopt.2 K hK.1⟩

theorem binary_optimal_iff {X : Finset α} {H : Family α}
    (w : Finset α → ℚ) (hn : 3 ≤ X.card) (hw : Nonnegative X w)
    (hbin : BinaryHierarchy X H) : BinaryOptimal X w H ↔ Optimal X w H := by
  constructor
  · intro hbopt
    obtain ⟨K, hK, hval⟩ := (minimum_mrp_score X w hn).1
    have hkopt : Optimal X w K := (optimal_iff_value w hn hK).mpr hval
    obtain ⟨J, hJ, hKJ⟩ := exists_binary_refinement hK
    have hjopt := optimal_refinement w hkopt hJ.1 hKJ hw
    have hh := hbopt.2 J hJ
    have hjval := (optimal_iff_value w hn hJ.1).mp hjopt
    apply (optimal_iff_value w hn hbin.1).mpr
    have hlo := mrp_lower_bound w hbin.1
    rw [hjval] at hh
    exact le_antisymm hh hlo
  · intro ho; exact binary_optimal_of_optimal ho hbin

private def AtomOf (M : Family α) (x : α) (A : Finset α) : Prop :=
  (A ∈ M ∧ x ∈ A) ∨ (A = {x} ∧ ∀ e ∈ M, x ∉ e)

private theorem atom_exists (M : Family α) (x : α) : ∃ A, AtomOf M x A := by
  classical
  by_cases h : ∃ A ∈ M, x ∈ A
  · rcases h with ⟨A, hA, hx⟩
    exact ⟨A, Or.inl ⟨hA, hx⟩⟩
  · refine ⟨{x}, Or.inr ⟨rfl, ?_⟩⟩
    intro e he hx
    exact h ⟨e, he, hx⟩

private theorem atom_mem_star {X A : Finset α} {M : Family α} {x : α}
    (hx : x ∈ X) (hA : AtomOf M x A) : A ∈ starMatching X M := by
  rcases hA with ⟨hAM, _⟩ | ⟨rfl, _⟩
  · exact mem_starMatching.mpr (Or.inr (Or.inr hAM))
  · exact mem_starMatching.mpr (Or.inr (Or.inl ⟨x, hx, rfl⟩))

private theorem atom_contains {A : Finset α} {M : Family α} {x : α}
    (hA : AtomOf M x A) : x ∈ A := by
  rcases hA with ⟨_, hx⟩ | ⟨rfl, _⟩
  · exact hx
  · simp

private theorem edge_atom {A e : Finset α} {M : Family α} {x : α}
    (hM : Matching M) (hA : AtomOf M x A) (he : e ∈ M) :
    e = A ∨ Disjoint e A := by
  rcases hA with ⟨hAM, _⟩ | ⟨rfl, hu⟩
  · by_cases h : e = A
    · exact Or.inl h
    · exact Or.inr (hM.2 e he A hAM h)
  · exact Or.inr (by simpa using hu e he)

private theorem atom_side {X C A : Finset α} {M : Family α} {x : α}
    (hMS : M ⊆ splitPairs X C) (hxC : x ∈ C) (hA : AtomOf M x A) : A ⊆ C := by
  rcases hA with ⟨hAM, hxA⟩ | ⟨rfl, hu⟩
  · rcases Finset.mem_union.mp (hMS hAM) with hleft | hright
    · exact (mem_pairs.mp hleft).1
    · exact False.elim ((Finset.mem_sdiff.mp ((mem_pairs.mp hright).1 hxA)).2 hxC)
  · simpa using hxC

private theorem atom_outside {X C A : Finset α} {M : Family α} {x : α}
    (hMS : M ⊆ splitPairs X C) (hxX : x ∈ X) (hxC : x ∉ C)
    (hA : AtomOf M x A) : A ⊆ X \ C := by
  rcases hA with ⟨hAM, hxA⟩ | ⟨rfl, hu⟩
  · rcases Finset.mem_union.mp (hMS hAM) with hleft | hright
    · exact False.elim (hxC ((mem_pairs.mp hleft).1 hxA))
    · exact (mem_pairs.mp hright).1
  · simpa using Finset.mem_sdiff.mpr ⟨hxX, hxC⟩

/-- Every clade absent from a coarsest matching tree has a binary avoiding refinement. -/
theorem matching_binary_avoiding {X C : Finset α} {M : Family α}
    (hn : 3 ≤ X.card) (hMX : M ⊆ pairs X) (hM : Matching M)
    (hCX : C ⊆ X) (hc : 2 ≤ C.card) (hproper : C ≠ X)
    (habs : C ∉ starMatching X M) :
    ∃ K, BinaryHierarchy X K ∧ starMatching X M ⊆ K ∧ C ∉ K := by
  classical
  have hX : X.Nonempty := Finset.card_pos.mp (by omega)
  have hH := star_matching_hierarchy hX hMX hM
  by_cases hMS : M ⊆ splitPairs X C
  · have hC : C.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨a, haC⟩ := hC
    have hout : (X \ C).Nonempty := by
      apply Finset.nonempty_iff_ne_empty.mpr
      intro hempty
      have hXC : X ⊆ C := Finset.sdiff_eq_empty_iff_subset.mp hempty
      exact hproper (Finset.Subset.antisymm hCX hXC)
    obtain ⟨b, hbout⟩ := hout
    rcases Finset.mem_sdiff.mp hbout with ⟨hbX, hbC⟩
    obtain ⟨A, hA⟩ := atom_exists M a
    obtain ⟨B, hB⟩ := atom_exists M b
    have haA := atom_contains hA
    have hbB := atom_contains hB
    have hAC : A ⊆ C := atom_side hMS haC hA
    have hBout : B ⊆ X \ C := atom_outside hMS hbX hbC hB
    have hAX : A ⊆ X := hAC.trans hCX
    have hBX : B ⊆ X := hBout.trans Finset.sdiff_subset
    have hCA : ¬ C ⊆ A := by
      intro h
      have hEq : C = A := Finset.Subset.antisymm h hAC
      apply habs
      simpa [hEq] using atom_mem_star (hCX haC) hA
    let D := A ∪ B
    have hDX : D ⊆ X := Finset.union_subset hAX hBX
    have hD : D.Nonempty := ⟨a, Finset.mem_union_left _ haA⟩
    have hMD : M ⊆ splitPairs X D := by
      intro e he
      have hec := hM.1 e he
      rcases edge_atom hM hA he with hEqA | hdA
      · apply Finset.mem_union_left
        exact mem_pairs.mpr ⟨by simpa [D, hEqA] using (Finset.subset_union_left : A ⊆ A ∪ B), hec⟩
      · rcases edge_atom hM hB he with hEqB | hdB
        · apply Finset.mem_union_left
          exact mem_pairs.mpr ⟨by simpa [D, hEqB] using (Finset.subset_union_right : B ⊆ A ∪ B), hec⟩
        · apply Finset.mem_union_right
          apply mem_pairs.mpr
          refine ⟨?_, hec⟩
          intro x hx
          apply Finset.mem_sdiff.mpr
          refine ⟨(mem_pairs.mp (hMX he)).1 hx, ?_⟩
          intro hxD
          rcases Finset.mem_union.mp hxD with hxA | hxB
          · exact Finset.disjoint_left.mp hdA hx hxA
          · exact Finset.disjoint_left.mp hdB hx hxB
    have hDtree := with_clade_hierarchy hX hD hDX hMD hM
    obtain ⟨K, hK, hsup⟩ := exists_binary_refinement hDtree
    have hHK : starMatching X M ⊆ K := (Finset.subset_insert _ _).trans hsup
    refine ⟨K, hK, hHK, ?_⟩
    intro hCK
    have hDK : D ∈ K := hsup (by simp [withClade])
    rcases hK.1.2.2.2 C hCK D hDK with hCD | hDC | hdis
    · apply hCA
      intro x hxC
      rcases Finset.mem_union.mp (hCD hxC) with hxA | hxB
      · exact hxA
      · exact False.elim ((Finset.mem_sdiff.mp (hBout hxB)).2 hxC)
    · exact hbC (hDC (Finset.mem_union_right _ hbB))
    · exact Finset.disjoint_left.mp hdis haC (Finset.mem_union_left _ haA)
  · obtain ⟨K, hK, hHK⟩ := exists_binary_refinement hH
    refine ⟨K, hK, hHK, ?_⟩
    intro hCK
    apply hMS
    intro e he
    have heK : e ∈ K := hHK (mem_starMatching.mpr (Or.inr (Or.inr he)))
    have heCh : e ∈ cherries X K := (cherries_mem (hMX he)).mpr heK
    exact clade_cherries_split hK.1 hCK hc heCh

/-- Restricting to fully resolved outputs leaves the exact optimum unchanged. -/
theorem binary_minimum_mrp_score (X : Finset α) (w : Finset α → ℚ)
    (hn : 3 ≤ X.card) (hw : Nonnegative X w) :
    (∃ H, BinaryHierarchy X H ∧
      mrpScore X w H = 2 * totalWeight X w - matchingNumber (pairs X) w) ∧
    (∀ H, BinaryHierarchy X H →
      2 * totalWeight X w - matchingNumber (pairs X) w ≤ mrpScore X w H) := by
  obtain ⟨H, hH, hv⟩ := (minimum_mrp_score X w hn).1
  obtain ⟨K, hK, hHK⟩ := exists_binary_refinement hH
  have hopt := optimal_refinement w ((optimal_iff_value w hn hH).mpr hv) hK.1 hHK hw
  exact ⟨⟨K, hK, (optimal_iff_value w hn hK.1).mp hopt⟩,
    fun J hJ => mrp_lower_bound w hJ.1⟩

theorem binary_forced_clade_minimum {X C : Finset α} (w : Finset α → ℚ)
    (hn : 3 ≤ X.card) (hCX : C ⊆ X) (hc : 2 ≤ C.card)
    (hw : Nonnegative X w) :
    (∃ H, BinaryHierarchy X H ∧ C ∈ H ∧
      mrpScore X w H = 2 * totalWeight X w - matchingNumber (splitPairs X C) w) ∧
    (∀ H, BinaryHierarchy X H → C ∈ H →
      2 * totalWeight X w - matchingNumber (splitPairs X C) w ≤ mrpScore X w H) := by
  have hmin := forced_clade_minimum w hn hCX hc hw
  obtain ⟨H, hH, hCH, hv⟩ := hmin.1
  obtain ⟨K, hK, hHK⟩ := exists_binary_refinement hH
  have hCK : C ∈ K := hHK hCH
  have hlo := hmin.2 K hK.1 hCK
  have hup := refinement_score_le w hH hK.1 hHK hw
  refine ⟨⟨K, hK, hCK, ?_⟩, fun J hJ hCJ => hmin.2 J hJ.1 hCJ⟩
  rw [hv] at hup
  exact le_antisymm hup hlo

theorem binary_forbidden_pair_minimum {X e : Finset α} (w : Finset α → ℚ)
    (hn : 3 ≤ X.card) (he : e ∈ pairs X) (hw : Nonnegative X w) :
    (∃ H, BinaryHierarchy X H ∧ e ∉ H ∧
      mrpScore X w H = 2 * totalWeight X w - matchingNumber ((pairs X).erase e) w) ∧
    (∀ H, BinaryHierarchy X H → e ∉ H →
      2 * totalWeight X w - matchingNumber ((pairs X).erase e) w ≤ mrpScore X w H) := by
  have hmin := forbidden_pair_minimum w hn he
  obtain ⟨M, hME, hM, hvM⟩ := exists_max_matching ((pairs X).erase e) w
  have hMX : M ⊆ pairs X := hME.trans (Finset.erase_subset _ _)
  have hX : X.Nonempty := Finset.card_pos.mp (by omega)
  have hH := star_matching_hierarchy hX hMX hM
  have habs : e ∉ starMatching X M := by
    intro heH
    have hm : e ∈ cherries X (starMatching X M) := (cherries_mem he).mpr heH
    rw [star_matching_cherries hn hMX] at hm
    have : e ∈ (pairs X).erase e := hME hm
    simpa using this
  have hecard := (mem_pairs.mp he).2
  have hproper : e ≠ X := by intro heq; subst e; omega
  obtain ⟨K, hK, hHK, hmiss⟩ := matching_binary_avoiding hn hMX hM
    (mem_pairs.mp he).1 (by omega) hproper habs
  have hup := refinement_score_le w hH hK.1 hHK hw
  have hlo := hmin.2 K hK.1 hmiss
  have hv : mrpScore X w (starMatching X M) =
      2 * totalWeight X w - matchingNumber ((pairs X).erase e) w := by
    rw [mrp_score_identity w hH, star_matching_cherries hn hMX, hvM]
  refine ⟨⟨K, hK, hmiss, ?_⟩, fun J hJ hnot => hmin.2 J hJ.1 hnot⟩
  rw [hv] at hup
  exact le_antisymm hup hlo

theorem binary_clade_possible_iff {X C : Finset α} (w : Finset α → ℚ)
    (hn : 3 ≤ X.card) (hCX : C ⊆ X) (hc : 2 ≤ C.card)
    (hw : Nonnegative X w) :
    (∃ H, BinaryOptimal X w H ∧ C ∈ H) ↔
      matchingNumber (pairs C) w + matchingNumber (pairs (X \ C)) w =
        matchingNumber (pairs X) w := by
  constructor
  · rintro ⟨H, hb, hCH⟩
    have ho := (binary_optimal_iff w hn hw hb.1).mp hb
    exact (clade_possible_iff w hn hCX hc hw).mp ⟨H, ho, hCH⟩
  · intro hval
    obtain ⟨H, ho, hCH⟩ := (clade_possible_iff w hn hCX hc hw).mpr hval
    obtain ⟨K, hK, hHK⟩ := exists_binary_refinement ho.1
    have hkopt := optimal_refinement w ho hK.1 hHK hw
    exact ⟨K, binary_optimal_of_optimal hkopt hK, hHK hCH⟩

/-- Binary-only strict consensus agrees with the all-tree strict consensus. -/
theorem binary_strict_consensus_characterization {X C : Finset α} (w : Finset α → ℚ)
    (hn : 3 ≤ X.card) (hCX : C ⊆ X) (hc : 2 ≤ C.card) (hproper : C ≠ X)
    (hw : Nonnegative X w) :
    (∀ H, BinaryOptimal X w H → C ∈ H) ↔
      C.card = 2 ∧
        matchingNumber ((pairs X).erase C) w < matchingNumber (pairs X) w := by
  rw [← strict_consensus_characterization w hn hCX hc hproper]
  constructor
  · intro hbinary H hopt
    by_contra hCH
    let M := cherries X H
    have hmax : MaxMatching (pairs X) w M := (optimizer_characterization w hn hopt.1).mp hopt
    have hstar := maximum_matching_tree w hn hmax
    have habs : C ∉ starMatching X M := by
      intro hC
      rcases mem_starMatching.mp hC with hroot | hs | hm
      · exact hproper hroot
      · rcases hs with ⟨x, hx, hxe⟩
        exact hCH (hxe ▸ hopt.1.2.1 x hx)
      · exact hCH (Finset.mem_filter.mp hm).2
    obtain ⟨K, hK, hsup, hmiss⟩ := matching_binary_avoiding hn hmax.1 hmax.2.1 hCX hc hproper habs
    have hsopt := (optimal_iff_value w hn hstar.1).mpr hstar.2
    have hkopt := optimal_refinement w hsopt hK.1 hsup hw
    exact hmiss (hbinary K (binary_optimal_of_optimal hkopt hK))
  · intro hall H hb
    exact hall H ((binary_optimal_iff w hn hw hb.1).mp hb)

end

noncomputable section
open scoped BigOperators
variable {α : Type*} [DecidableEq α]

theorem star_matching_source {X : Finset α} {M : Family α}
    (hn : 3 ≤ X.card) (hMX : M ⊆ pairs X) (hM : Matching M) :
    CherrySource X (starMatching X M) := by
  have hX : X.Nonempty := Finset.card_pos.mp (by omega)
  refine ⟨star_matching_hierarchy hX hMX hM, ?_⟩
  intro C hC
  rcases Finset.mem_filter.mp hC with ⟨hCS, hc, hne⟩
  rcases mem_starMatching.mp hCS with hEq | ⟨x, hx, hEq⟩ | hCM
  · exact False.elim (hne hEq)
  · subst C
    simp at hc
  · exact hM.1 C hCM

theorem source_clusters_eq_cherries {X : Finset α} {H : Family α}
    (hn : 3 ≤ X.card) (hH : CherrySource X H) :
    nontrivialClusters X H = cherries X H := by
  ext e
  constructor
  · intro he
    have hecard := hH.2 e he
    have heH := (Finset.mem_filter.mp he).1
    apply Finset.mem_filter.mpr
    exact ⟨mem_pairs.mpr ⟨(hH.1.2.2.1 e heH).2, hecard⟩, heH⟩
  · intro he
    rcases Finset.mem_filter.mp he with ⟨heX, heH⟩
    have hecard := (mem_pairs.mp heX).2
    apply Finset.mem_filter.mpr
    refine ⟨heH, by omega, ?_⟩
    intro hEq
    subst e
    omega

/-- Source columns, including repeats and rational source weights, aggregate exactly. -/
theorem profile_score_bridge {ι : Type*} (I : Finset ι) (a : ι → ℚ)
    (X : Finset α) (input : ι → Family α) (H : Family α)
    (hn : 3 ≤ X.card) (hinput : ∀ i ∈ I, CherrySource X (input i)) :
    profileScore I a X input H = mrpScore X (profileWeight I a X input) H := by
  classical
  unfold profileScore mrpScore profileWeight
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  rw [source_clusters_eq_cherries hn (hinput i hi)]
  unfold cherries
  rw [Finset.sum_filter, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e he
  have hnont : e ∈ nontrivialClusters X (input i) ↔ e ∈ input i := by
    rw [source_clusters_eq_cherries hn (hinput i hi)]
    exact cherries_mem he
  by_cases h : e ∈ input i
  · simp [h, hnont.mpr h, cherries, he]
  · have hh : e ∉ nontrivialClusters X (input i) := fun he => h (hnont.mp he)
    simp [h, hh, cherries, he]

theorem profile_weight_nonnegative {ι : Type*} (I : Finset ι) (a : ι → ℚ)
    (X : Finset α) (input : ι → Family α) (ha : ∀ i ∈ I, 0 ≤ a i) :
    Nonnegative X (profileWeight I a X input) := by
  intro e he
  unfold profileWeight
  apply Finset.sum_nonneg
  intro i hi
  split_ifs
  · exact ha i hi
  · exact le_rfl

/-- Every pair-weight graph is the exact column aggregation of genuine sources. -/
theorem pair_sources_realize (X : Finset α) (w : Finset α → ℚ)
    (hn : 3 ≤ X.card) :
    (∀ e ∈ pairs X, CherrySource X (starMatching X {e})) ∧
    (∀ e ∈ pairs X,
      profileWeight (pairs X) w X (fun f => starMatching X {f}) e = w e) := by
  classical
  have hsource : ∀ e ∈ pairs X, CherrySource X (starMatching X {e}) := by
    intro e he
    apply star_matching_source hn (Finset.singleton_subset_iff.mpr he)
    simp [Matching, (mem_pairs.mp he).2]
  refine ⟨hsource, ?_⟩
  intro e he
  unfold profileWeight
  calc
    (∑ f ∈ pairs X, if e ∈ nontrivialClusters X (starMatching X {f}) then w f else 0) =
        ∑ f ∈ pairs X, if f = e then w f else 0 := by
      apply Finset.sum_congr rfl
      intro f hf
      rw [source_clusters_eq_cherries hn (hsource f hf),
        star_matching_cherries hn (Finset.singleton_subset_iff.mpr hf)]
      simp [eq_comm]
    _ = w e := by simp [he]

end

end CherryMRPChallenge
