import SplitCollapse.Defs

namespace SplitCollapse
open scoped BigOperators

theorem restriction_eq_iff {I L K : Type*} [Fintype L] [DecidableEq L]
    [DecidableEq K] (X : I → L → K) (A : Finset L) (i j : I) :
    sideRows X A i = sideRows X A j ↔ A ⊆ agreement (X i) (X j) := by
  constructor
  · intro h l hl
    have hh := congrFun h ⟨l, hl⟩
    simpa [sideRows, agreement] using hh
  · intro h
    funext l
    have hh := h l.property
    simpa [sideRows, agreement] using hh

theorem separated_restriction_injective {I L K : Type*} [Fintype L]
    [DecidableEq L] [DecidableEq K] (X : I → L → K) (b : ℕ)
    (h : Separated X b) (A : Finset L) (hA : b ≤ A.card) :
    Function.Injective (sideRows X A) := by
  intro i j hij
  by_contra hne
  have hc := Finset.card_le_card ((restriction_eq_iff X A i j).mp hij)
  have hs := h i j hne
  omega

theorem separation_iff_all_restrictions {I L K : Type*} [Fintype L]
    [DecidableEq L] [DecidableEq K] (X : I → L → K) (b : ℕ) :
    Separated X b ↔ ∀ A : Finset L, A.card = b →
      Function.Injective (sideRows X A) := by
  constructor
  · intro h A hA
    exact separated_restriction_injective X b h A (by omega)
  · intro h i j hne
    by_contra hbad
    obtain ⟨A, hA, hcard⟩ := Finset.exists_subset_card_eq (Nat.le_of_not_gt hbad)
    have heq := (restriction_eq_iff X A i j).mpr hA
    exact hne (h A hcard heq)

theorem simultaneous_sides {I L K : Type*} [Fintype L] [DecidableEq L]
    [DecidableEq K] (X : I → L → K) (b : ℕ) (h : Separated X b)
    (A : Finset L) (hA : b ≤ A.card) (hB : b ≤ Aᶜ.card) :
    Function.Injective (sideRows X A) ∧ Function.Injective (sideRows X Aᶜ) := by
  exact ⟨separated_restriction_injective X b h A hA,
    separated_restriction_injective X b h Aᶜ hB⟩

theorem separation_subsample {I J L K : Type*} [Fintype L] [DecidableEq L]
    [DecidableEq K] (X : I → L → K) (b : ℕ) (h : Separated X b)
    (f : J → I) (hf : Function.Injective f) : Separated (fun j => X (f j)) b := by
  intro i j hij
  exact h (f i) (f j) (fun heq => hij (hf heq))

theorem ordered_pairs_card {I : Type*} [Fintype I] [LinearOrder I] :
    (orderedPairs (I := I)).card = (Fintype.card I).choose 2 := by
  simpa [orderedPairs] using
    (Finset.card_product_filter_lt (s := (Finset.univ : Finset I)))

theorem separation_iff_no_ordered_collision {I L : Type*} [Fintype I]
    [LinearOrder I] [Fintype L] [DecidableEq L]
    (X : I → L → DNA) (b : ℕ) :
    Separated X b ↔ ∀ ij ∈ orderedPairs (I := I),
      (agreement (X ij.1) (X ij.2)).card < b := by
  constructor
  · intro h ij hij
    exact h _ _ (ne_of_lt (Finset.mem_filter.mp hij).2)
  · intro h i j hij
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact h (i, j) (by simp [orderedPairs, hlt])
    · have hh := h (j, i) (by simp [orderedPairs, hgt])
      have heq : agreement (X i) (X j) = agreement (X j) (X i) := by
        ext l
        simp [agreement, eq_comm]
      simpa [heq] using hh

end SplitCollapse
