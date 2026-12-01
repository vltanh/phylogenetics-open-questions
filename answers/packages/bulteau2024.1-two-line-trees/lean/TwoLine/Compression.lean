import TwoLine.Defs

namespace TwoLine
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
  conv_lhs => rw [F.cover]
  rw [card_union_of_disjoint hd, hb]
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

end TwoLine
