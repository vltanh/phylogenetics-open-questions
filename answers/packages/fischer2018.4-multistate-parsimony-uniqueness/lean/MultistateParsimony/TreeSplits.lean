import MultistateParsimony.Repair

namespace MultistateParsimony

universe u v w
open Finset

variable {α : Type u} [Fintype α] [DecidableEq α]

/-- Complementation on the fixed taxon universe is an involution. -/
theorem complement_involutive (A : Finset α) :
    complement (complement A) = A := by
  ext x
  simp [complement]

/-- The complement inside the universe with one taxon deleted is also an involution. -/
theorem relative_complement_involutive (x : α) (A : Finset α) (hx : x ∉ A) :
    univ \ insert x (univ \ insert x A) = A := by
  ext y
  by_cases hy : y = x
  · subst y
    simp [hx]
  · simp [hy]

/-- Empty and singleton sides, and their relative complements, occur in the
deletion deck of every system containing all oriented terminal splits. -/
theorem terminal_small_deck (U : SplitSystem α)
    (hU : ∀ x : α, ({x} : Finset α) ∈ U ∧ complement {x} ∈ U)
    (x : α) (A : Finset α) (hx : x ∉ A) (hcard : A.card ≤ 1) :
    (x,A) ∈ deck U ∧ (x,univ \ insert x A) ∈ deck U := by
  by_cases hzero : A.card = 0
  · have hA : A = ∅ := card_eq_zero.mp hzero
    subst A
    constructor
    · apply (mem_deck_iff U x ∅).mpr
      exact ⟨{x},(hU x).1,by simp⟩
    · apply (mem_deck_iff U x (univ \ insert x ∅)).mpr
      refine ⟨complement {x},(hU x).2,?_⟩
      ext y
      simp [complement]
  · obtain ⟨y,hA⟩ := card_eq_one.mp (by omega : A.card = 1)
    subst A
    have hxy : x ≠ y := by simpa using hx
    constructor
    · apply (mem_deck_iff U x {y}).mpr
      exact ⟨{y},(hU y).1,by simp [hxy]⟩
    · apply (mem_deck_iff U x (univ \ insert x {y})).mpr
      refine ⟨complement {y},(hU y).2,?_⟩
      ext z
      simp [complement] <;> tauto

/-- No missing deletion key is empty, full, terminal, or coterminal.  This
discharges the validity premise used by the singleton-partition construction. -/
theorem missing_deck_valid (S U : SplitSystem α)
    (hU : ∀ x : α, ({x} : Finset α) ∈ U ∧ complement {x} ∈ U) :
    ∀ w ∈ witnesses U S, ValidWitness w := by
  rintro ⟨x,A⟩ hw
  have hs : (x,A) ∈ deck S := (mem_sdiff.mp hw).1
  have hu : (x,A) ∉ deck U := (mem_sdiff.mp hw).2
  obtain ⟨B,hB,hBA⟩ := (mem_deck_iff S x A).mp hs
  have hx : x ∉ A := by rw [← hBA]; simp
  refine ⟨hx,?_,?_⟩
  · change 2 ≤ A.card
    by_contra hn
    have hc : A.card ≤ 1 := by omega
    exact hu (terminal_small_deck U hU x A hx hc).1
  · change 2 ≤ (univ \ insert x A).card
    by_contra hn
    have hc : (univ \ insert x A).card ≤ 1 := by omega
    have hx' : x ∉ (univ \ insert x A : Finset α) := by simp
    have hm := (terminal_small_deck U hU x (univ \ insert x A) hx' hc).2
    rw [relative_complement_involutive x A hx] at hm
    exact hu hm

/-- With all terminal splits present, every proper nonempty missing side is
internal. No tree-specific rank or compatibility premise is needed. -/
theorem missing_internal_of_terminals (S U : SplitSystem α)
    (hS : ∀ x : α, ({x} : Finset α) ∈ S ∧ complement {x} ∈ S)
    (hU : ∀ A ∈ U, A.Nonempty ∧ A ≠ univ) :
    ∀ A ∈ missing S U, Internal A := by
  intro A hA
  have hAU : A ∈ U := (mem_sdiff.mp hA).1
  have hAS : A ∉ S := (mem_sdiff.mp hA).2
  obtain ⟨hne,hproper⟩ := hU A hAU
  constructor
  · by_contra hn
    have hp : 0 < A.card := card_pos.mpr hne
    obtain ⟨x,hx⟩ := card_eq_one.mp (by omega : A.card = 1)
    exact hAS (hx.symm ▸ (hS x).1)
  · by_contra hn
    have hp : 0 < (complement A).card := by
      apply card_pos.mpr
      by_contra hempty
      have hc : complement A = ∅ := not_nonempty_iff_eq_empty.mp hempty
      apply hproper
      ext x
      have hxc : x ∉ complement A := by rw [hc]; simp
      simpa [complement] using hxc
    obtain ⟨x,hx⟩ := card_eq_one.mp (by omega : (complement A).card = 1)
    have hback : A = complement {x} := by
      rw [← hx,complement_involutive]
    exact hAS (hback.symm ▸ (hS x).2)

/-- Distinct equal-rank split systems have a genuinely missing side. -/
theorem missing_positive_of_equal_rank (S U : SplitSystem α)
    (hrank : S.card = U.card) (hne : S ≠ U) :
    0 < (missing S U).card := by
  by_contra hp
  have hz : missing S U = ∅ := card_eq_zero.mp (by omega)
  have hsub : U ⊆ S := by
    intro A hA
    by_contra hAS
    have hm : A ∈ missing S U := mem_sdiff.mpr ⟨hA,hAS⟩
    rw [hz] at hm
    simp at hm
  have heq : U = S := eq_of_subset_of_card_le hsub (by omega)
  exact hne heq.symm

end MultistateParsimony
