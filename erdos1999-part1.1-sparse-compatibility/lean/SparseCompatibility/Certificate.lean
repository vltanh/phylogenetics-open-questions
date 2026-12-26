import SparseCompatibility.Defs

namespace SparseCompatibility

open scoped BigOperators

variable {A : Type*} [DecidableEq A]

private theorem partition_sum (S R : Finset A) (c : A → ℕ) :
    (∑ a ∈ S, c a) = (∑ a ∈ S \ R, c a) + ∑ a ∈ S ∩ R, c a := by
  have heq : S = (S \ R) ∪ (S ∩ R) := by ext a; simp; tauto
  have hd : Disjoint (S \ R) (S ∩ R) := by
    apply Finset.disjoint_left.mpr
    intro a h1 h2
    exact (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp h2).2
  calc
    (∑ a ∈ S, c a) = ∑ a ∈ (S \ R) ∪ (S ∩ R), c a := by rw [← heq]
    _ = (∑ a ∈ S \ R, c a) + ∑ a ∈ S ∩ R, c a := Finset.sum_union hd

private theorem partition_card (S R : Finset A) :
    S.card = (S \ R).card + (S ∩ R).card := by
  simpa using partition_sum S R (fun _ => 1)

/-- An accepted strict-frequency certificate is globally optimal among ALL
equal-cardinality subsets, before imposing tree compatibility. -/
theorem frequency_certificate (U S R : Finset A) (c : A → ℕ) (t : ℕ)
    (hR : R ⊆ U) (hcard : R.card = S.card) (hne : R ≠ S)
    (hhigh : ∀ a ∈ S, t ≤ c a)
    (hlow : ∀ a ∈ U \ S, c a < t) :
    (∑ a ∈ R, c a) < ∑ a ∈ S, c a := by
  have hc : (R \ S).card = (S \ R).card := by
    have h1 := partition_card R S
    have h2 := partition_card S R
    rw [Finset.inter_comm S R] at h2
    omega
  have hneD : (R \ S).Nonempty := by
    by_contra h
    have hempty : R \ S = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
    have hsub : R ⊆ S := by
      intro a ha
      by_contra hn
      have : a ∈ R \ S := Finset.mem_sdiff.mpr ⟨ha, hn⟩
      simpa [hempty] using this
    exact hne (Finset.eq_of_subset_of_card_le hsub hcard.ge)
  have hlo : ∀ a ∈ R \ S, c a < t := by
    intro a ha
    obtain ⟨haR, haS⟩ := Finset.mem_sdiff.mp ha
    exact hlow a (Finset.mem_sdiff.mpr ⟨hR haR, haS⟩)
  obtain ⟨b, hb⟩ := hneD
  have hslt : (∑ a ∈ R \ S, c a) < ∑ _a ∈ R \ S, t :=
    Finset.sum_lt_sum (fun a ha => (hlo a ha).le) ⟨b, hb, hlo b hb⟩
  have hsle : (∑ _a ∈ S \ R, t) ≤ ∑ a ∈ S \ R, c a := by
    apply Finset.sum_le_sum
    intro a ha
    exact hhigh a (Finset.mem_sdiff.mp ha).1
  have hsame : (∑ _a ∈ R \ S, t) = ∑ _a ∈ S \ R, t := by simp [hc]
  rw [partition_sum R S c, partition_sum S R c, Finset.inter_comm S R]
  omega

end SparseCompatibility
