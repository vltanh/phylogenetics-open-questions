module
public import CompletionCosts.Count
import CompletionCosts.Retain

@[expose] public noncomputable section
namespace CompletionCosts
open Finset

theorem matchingLower {ι : Type*} [DecidableEq ι] (R E : Finset ι) (cost : ι → ι → ℝ)
    (nonneg : ∀ i ∈ R, ∀ j ∈ E, 0 ≤ cost i j)
    (lower : ∀ i ∈ R, ∀ j ∈ E, i ≠ j → 1 ≤ cost i j)
    (f : ι → ι) (into : ∀ i ∈ R, f i ∈ E) :
    ((R \ E).card : ℝ) ≤ ∑ i ∈ R, cost i (f i) := by
  calc
    _ = ∑ _i ∈ R \ E, (1 : ℝ) := by simp
    _ ≤ ∑ i ∈ R \ E, cost i (f i) := by
      apply sum_le_sum
      intro i hi
      obtain ⟨r, e⟩ := mem_sdiff.mp hi
      exact lower i r _ (into i r) (fun eq => e (eq.symm ▸ into i r))
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg sdiff_subset
      (fun i hi _ => nonneg i hi _ (into i hi))

private lemma match_remaining {ι : Type*} [DecidableEq ι] (R E : Finset ι)
    (size : R.card = E.card) :
    ∃ f : ι → ι, Set.InjOn f ↑R ∧ R.image f = E ∧ ∀ i ∈ R ∩ E, f i = i := by
  have eq : (R \ E).card = (E \ R).card := by
    have h := card_sdiff_add_card_inter R E
    have g := card_sdiff_add_card_inter E R
    rw [inter_comm] at g
    omega
  let p := Finset.equivOfCardEq eq
  let f (i : ι) := if hi : i ∈ R \ E then (p ⟨i, hi⟩).val else i
  have fix (i : ι) (hi : i ∈ R ∩ E) : f i = i := by simp [f, (mem_inter.mp hi).2]
  have onto : R.image f = E := by
    ext j
    constructor
    · intro h
      obtain ⟨i, hi, rfl⟩ := mem_image.mp h
      by_cases e : i ∈ E
      · rwa [fix i (mem_inter.mpr ⟨hi, e⟩)]
      · have m : i ∈ R \ E := mem_sdiff.mpr ⟨hi, e⟩
        rw [show f i = (p ⟨i, m⟩).val from dite_eq_left m]
        exact (mem_sdiff.mp (p ⟨i, m⟩).property).1
    · intro hj
      by_cases r : j ∈ R
      · exact mem_image.mpr ⟨j, r, fix j (mem_inter.mpr ⟨r, hj⟩)⟩
      · obtain ⟨i, hi⟩ := p.surjective ⟨j, mem_sdiff.mpr ⟨hj, r⟩⟩
        refine mem_image.mpr ⟨i.val, (mem_sdiff.mp i.property).1, ?_⟩
        exact (show f i.val = (p i).val from dite_eq_left i.property).trans (congrArg Subtype.val hi)
  exact ⟨f, card_image_iff.mp (by rw [onto, size]), onto, fix⟩

theorem matchingUpper {ι : Type*} [DecidableEq ι] (R E : Finset ι)
    (size : R.card = E.card) (cost : ι → ι → ℝ) (D : ℝ)
    (zero : ∀ i ∈ R ∩ E, cost i i = 0)
    (bound : ∀ i ∈ R, ∀ j ∈ E, cost i j ≤ D) :
    ∃ f : ι → ι, Set.InjOn f ↑R ∧ R.image f = E ∧ (∀ i ∈ R ∩ E, f i = i) ∧
      ∑ i ∈ R, cost i (f i) ≤ D * (R \ E).card := by
  obtain ⟨f, inj, onto, fix⟩ := match_remaining R E size
  refine ⟨f, inj, onto, fix, ?_⟩
  have no : ∑ i ∈ R ∩ E, cost i (f i) = 0 :=
    sum_eq_zero fun i hi => by rw [fix i hi, zero i hi]
  rw [← sum_inter_add_sum_sdiff R E, no, zero_add]
  calc
    _ ≤ ∑ _i ∈ R \ E, D := by
      refine sum_le_sum fun i hi => bound i (mem_sdiff.mp hi).1 _ ?_
      rw [← onto]
      exact mem_image_of_mem _ (mem_sdiff.mp hi).1
    _ = _ := by simp [mul_comm]

theorem splitMoveBounds {α : Type*} [DecidableEq α] (X A B : Finset α)
    (sa : A ⊆ X) (sb : B ⊆ X) :
    let n := X.card + 1
    let d := ((A \ B) ∪ (B \ A)).card
    (A = B → min d (n - d) = 0) ∧ (A ≠ B → 1 ≤ min d (n - d)) ∧
      min d (n - d) ≤ n / 2 := by
  intro n d
  have top : d ≤ X.card := card_le_card
    (union_subset (sdiff_subset.trans sa) (sdiff_subset.trans sb))
  refine ⟨?_, ?_, by omega⟩
  · intro he
    simp [d, he]
  · intro ne
    have pos : 0 < d := card_pos.mpr (Finset.symmDiff_nonempty.mpr ne)
    omega

theorem matchingApprox {α : Type*} [DecidableEq α] (S g : Tree α)
    (species : (leafList S).Nodup) (gene : (leafList g).Nodup)
    (subset : labels g ⊆ labels S) :
    let n := (labels S).card + 1
    let cost := fun A B : Finset α =>
      let d := ((A \ B) ∪ (B \ A)).card
      min d (n - d)
    ∃ G : Tree α, Completes S g G ∧ splitSides S ∩ splitSides G = eligible S g ∧
      ∃ f : Finset α → Finset α, Set.InjOn f ↑(splitSides S) ∧
        (splitSides S).image f = splitSides G ∧
        (∀ A ∈ splitSides S ∩ splitSides G, f A = A) ∧
        ∀ H : Tree α, Completes S g H →
          ∀ h : Finset α → Finset α, (∀ A ∈ splitSides S, h A ∈ splitSides H) →
            ∑ A ∈ splitSides S, cost A (f A) ≤ (n / 2) * ∑ A ∈ splitSides S, cost A (h A) := by
  intro n cost
  obtain ⟨⟨G, comp, eq⟩, only⟩ := retainAll S g species gene subset
  have size : (splitSides S).card = (splitSides G).card := by
    rw [splitSidesCard S species, splitSidesCard G comp.1, comp.2.1]
  let c := fun A B : Finset α => (cost A B : ℝ)
  have inside {T : Tree α} {A : Finset α} (ha : A ∈ splitSides T) :
      A ⊆ labels T := label_subset (mem_filter.mp ha).1
  have zero (A : Finset α) (_ : A ∈ splitSides S ∩ splitSides G) : c A A = 0 := by
    simp [c, cost]
  have bound (A : Finset α) (ha : A ∈ splitSides S) (B : Finset α) (hb : B ∈ splitSides G) :
      c A B ≤ ((n / 2 : ℕ) : ℝ) := by
    have sb : B ⊆ labels S := comp.2.1 ▸ inside hb
    exact Nat.cast_le.mpr (splitMoveBounds _ _ _ (inside ha) sb).2.2
  obtain ⟨f, inj, onto, fix, upper⟩ := matchingUpper _ _ size c _ zero bound
  refine ⟨G, comp, eq, f, inj, onto, fix, ?_⟩
  intro H good h into
  have cover : splitSides S \ splitSides G ⊆ splitSides S \ splitSides H := by
    intro A ha
    obtain ⟨a, b⟩ := mem_sdiff.mp ha
    refine mem_sdiff.mpr ⟨a, fun ht => b ?_⟩
    have he := only H good (mem_inter.mpr ⟨a, ht⟩)
    rw [← eq] at he
    exact (mem_inter.mp he).2
  have lower (A : Finset α) (ha : A ∈ splitSides S) (B : Finset α) (hb : B ∈ splitSides H)
      (ne : A ≠ B) : 1 ≤ c A B := by
    have sb : B ⊆ labels S := good.2.1 ▸ inside hb
    have step : 1 ≤ cost A B := (splitMoveBounds _ _ _ (inside ha) sb).2.1 ne
    dsimp only [c]
    exact_mod_cast step
  have best := matchingLower (splitSides S) (splitSides H) c
    (fun _ _ _ _ => Nat.cast_nonneg _) lower h into
  have gap := (Nat.cast_le.mpr (card_le_card cover)).trans best
  have total := upper.trans (mul_le_mul_of_nonneg_left gap (Nat.cast_nonneg _))
  dsimp only [c] at total
  exact_mod_cast total

end CompletionCosts
