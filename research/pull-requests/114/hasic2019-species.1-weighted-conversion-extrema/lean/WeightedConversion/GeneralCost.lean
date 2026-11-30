import WeightedConversion.GeneralDefs

namespace WeightedConversion
namespace General

/-- The local optimum is a lower bound for every permitted same-cell pairing. -/
theorem cellCost_le (d l c : ℝ) (D L C : ℕ) (hD : C ≤ D) (hL : C ≤ L) :
    cellCost d l c D L ≤ d*(D-C : ℕ)+l*(L-C : ℕ)+c*C := by
  have hdif : ((D-C : ℕ) : ℝ)+(C : ℝ) = D := by
    exact_mod_cast Nat.sub_add_cancel hD
  have hlif : ((L-C : ℕ) : ℝ)+(C : ℝ) = L := by
    exact_mod_cast Nat.sub_add_cancel hL
  have hdEq : ((D-C : ℕ) : ℝ) = (D : ℝ)-C := by linarith
  have hlEq : ((L-C : ℕ) : ℝ) = (L : ℝ)-C := by linarith
  rw [hdEq,hlEq]
  have hcm : (C : ℝ) ≤ (min D L : ℕ) := by exact_mod_cast le_min hD hL
  have hc0 : (0 : ℝ) ≤ C := Nat.cast_nonneg _
  unfold cellCost
  by_cases h : 0 ≤ d+l-c
  · rw [max_eq_right h]
    have hm := mul_nonneg h (sub_nonneg.mpr hcm)
    nlinarith
  · rw [max_eq_left (le_of_not_ge h)]
    have hm := mul_nonneg (by linarith : 0 ≤ c-d-l) hc0
    nlinarith

/-- Choose all beneficial pairs or none. Both choices have literal finite
same-species occurrence matchings because their cardinalities fit D and L. -/
theorem cellCost_attained (d l c : ℝ) (D L : ℕ) :
    ∃ C : ℕ, C ≤ D ∧ C ≤ L ∧
      d*(D-C : ℕ)+l*(L-C : ℕ)+c*C = cellCost d l c D L := by
  by_cases h : 0 ≤ d+l-c
  · refine ⟨min D L,min_le_left _ _,min_le_right _ _,?_⟩
    have hdif : ((D-min D L : ℕ) : ℝ)+(min D L : ℕ) = D := by
      exact_mod_cast Nat.sub_add_cancel (min_le_left D L)
    have hlif : ((L-min D L : ℕ) : ℝ)+(min D L : ℕ) = L := by
      exact_mod_cast Nat.sub_add_cancel (min_le_right D L)
    have hdEq : ((D-min D L : ℕ) : ℝ) = (D : ℝ)-(min D L : ℕ) := by linarith
    have hlEq : ((L-min D L : ℕ) : ℝ) = (L : ℝ)-(min D L : ℕ) := by linarith
    rw [hdEq,hlEq]
    unfold cellCost
    rw [max_eq_right h]
    ring
  · refine ⟨0,Nat.zero_le _,Nat.zero_le _,?_⟩
    simp [cellCost,max_eq_left (le_of_not_ge h)]

/-- A hidden duplication and a same-cell loss cancel at cost
min(c,d+l), after optimizing the local pairing. -/
theorem cellCost_add_both (d l c : ℝ) (D L a : ℕ) :
    cellCost d l c (D+a) (L+a) =
      cellCost d l c D L + (a : ℝ)*min (d+l) c := by
  have hm : min (D+a) (L+a) = min D L+a := by omega
  have he : d+l-max 0 (d+l-c) = min (d+l) c := by
    by_cases h : d+l ≤ c
    · rw [max_eq_left (by linarith),min_eq_left h]
      ring
    · rw [max_eq_right (by linarith),min_eq_right (le_of_not_ge h)]
      ring
  unfold cellCost
  rw [hm]
  push_cast
  rw [← he]
  ring

/-- Every cell plan with q native duplications, h hidden duplications and t
stopped anonymous lineages is dominated by the canonical transition with
h=(r-k)+ and t=(k-r)+. The balance equation is exact lineage conservation. -/
theorem transitionCost_le (d l c : ℝ) (hd : 0 ≤ d) (hl : 0 ≤ l) (hc : 0 ≤ c)
    (q k r h t : ℕ) (hbal : k+h = t+r) :
    transitionCost d l c q k r ≤ cellCost d l c (q+h) t := by
  have hD : q+h = (q+(r-k))+min h t := by omega
  have hL : t = (k-r)+min h t := by omega
  have hprice : cellCost d l c (q+h) t =
      cellCost d l c (q+(r-k)) (k-r)+(min h t : ℕ)*min (d+l) c := by
    calc
      cellCost d l c (q+h) t =
          cellCost d l c ((q+(r-k))+min h t) ((k-r)+min h t) :=
        congrArg₂ (cellCost d l c) hD hL
      _ = _ := cellCost_add_both d l c (q+(r-k)) (k-r) (min h t)
  have hp := mul_nonneg (Nat.cast_nonneg (min h t) : (0 : ℝ) ≤ (min h t : ℕ))
    (le_min (add_nonneg hd hl) hc)
  change cellCost d l c (q+(r-k)) (k-r) ≤ _
  linarith

theorem transitionCost_formula (d l c : ℝ) (q k r : ℕ) :
    transitionCost d l c q k r =
      d*(q+(r-k) : ℕ)+l*(k-r : ℕ)-max 0 (d+l-c)*(min q (k-r) : ℕ) := by
  have hm : min (q+(r-k)) (k-r) = min q (k-r) := by omega
  simp only [transitionCost,cellCost,hm]

section MultisetPrice
variable {β : Type*} [DecidableEq β]

/-- The intersection counts the largest injective same-location matching. -/
theorem matchingPrice_le (d l c : ℝ) (D L M : Multiset β) (hD : M ≤ D) (hL : M ≤ L) :
    matchingPrice d l c D L ≤
      d*(D.card-M.card : ℕ)+l*(L.card-M.card : ℕ)+c*M.card := by
  have hdif : ((D.card-M.card : ℕ) : ℝ)+(M.card : ℝ) = D.card := by
    exact_mod_cast Nat.sub_add_cancel (Multiset.card_le_card hD)
  have hlif : ((L.card-M.card : ℕ) : ℝ)+(M.card : ℝ) = L.card := by
    exact_mod_cast Nat.sub_add_cancel (Multiset.card_le_card hL)
  have hdEq : ((D.card-M.card : ℕ) : ℝ) = (D.card : ℝ)-M.card := by linarith
  have hlEq : ((L.card-M.card : ℕ) : ℝ) = (L.card : ℝ)-M.card := by linarith
  rw [hdEq,hlEq]
  have hcm : (M.card : ℝ) ≤ (D ∩ L).card := by
    exact_mod_cast Multiset.card_le_card (Multiset.le_inter hD hL)
  have hc0 : (0 : ℝ) ≤ M.card := Nat.cast_nonneg _
  unfold matchingPrice
  by_cases h : 0 ≤ d+l-c
  · rw [max_eq_right h]
    have hm := mul_nonneg h (sub_nonneg.mpr hcm)
    nlinarith
  · rw [max_eq_left (le_of_not_ge h)]
    have hm := mul_nonneg (by linarith : 0 ≤ c-d-l) hc0
    nlinarith

theorem matchingPrice_attained (d l c : ℝ) (D L : Multiset β) :
    ∃ M : Multiset β, M ≤ D ∧ M ≤ L ∧
      d*(D.card-M.card : ℕ)+l*(L.card-M.card : ℕ)+c*M.card = matchingPrice d l c D L := by
  by_cases h : 0 ≤ d+l-c
  · refine ⟨D ∩ L,Multiset.inter_le_left,Multiset.inter_le_right,?_⟩
    have hdif : ((D.card-(D ∩ L).card : ℕ) : ℝ)+((D ∩ L).card : ℝ) = D.card := by
      exact_mod_cast Nat.sub_add_cancel (Multiset.card_le_card (Multiset.inter_le_left (s := D) (t := L)))
    have hlif : ((L.card-(D ∩ L).card : ℕ) : ℝ)+((D ∩ L).card : ℝ) = L.card := by
      exact_mod_cast Nat.sub_add_cancel (Multiset.card_le_card (Multiset.inter_le_right (s := D) (t := L)))
    have hdEq : ((D.card-(D ∩ L).card : ℕ) : ℝ) = (D.card : ℝ)-(D ∩ L).card := by linarith
    have hlEq : ((L.card-(D ∩ L).card : ℕ) : ℝ) = (L.card : ℝ)-(D ∩ L).card := by linarith
    rw [hdEq,hlEq]
    unfold matchingPrice
    rw [max_eq_right h]
    ring
  · refine ⟨0,zero_le _,zero_le _,?_⟩
    simp [matchingPrice,max_eq_left (le_of_not_ge h)]

/-- Cross-species disjointness makes same-location matching independent. -/
theorem inter_add_of_cross_disjoint (D E L M : Multiset β)
    (hDM : Disjoint D M) (hEL : Disjoint E L) :
    (D+E) ∩ (L+M) = (D ∩ L)+(E ∩ M) := by
  apply Multiset.ext'
  intro a
  have h1 : D.count a = 0 ∨ M.count a = 0 := by
    by_cases h : a ∈ D
    · exact Or.inr (Multiset.count_eq_zero_of_notMem (Multiset.disjoint_left.mp hDM h))
    · exact Or.inl (Multiset.count_eq_zero_of_notMem h)
  have h2 : E.count a = 0 ∨ L.count a = 0 := by
    by_cases h : a ∈ E
    · exact Or.inr (Multiset.count_eq_zero_of_notMem (Multiset.disjoint_left.mp hEL h))
    · exact Or.inl (Multiset.count_eq_zero_of_notMem h)
  simp only [Multiset.count_inter,Multiset.count_add]
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> simp [h1,h2]

theorem matchingPrice_add (d l c : ℝ) (D E L M : Multiset β)
    (hDM : Disjoint D M) (hEL : Disjoint E L) :
    matchingPrice d l c (D+E) (L+M) =
      matchingPrice d l c D L+matchingPrice d l c E M := by
  simp only [matchingPrice,inter_add_of_cross_disjoint D E L M hDM hEL,Multiset.card_add,Nat.cast_add]
  ring

@[simp] theorem matchingPrice_replicate (d l c : ℝ) (x : β) (D L : ℕ) :
    matchingPrice d l c (Multiset.replicate D x) (Multiset.replicate L x) = cellCost d l c D L := by
  simp [matchingPrice,cellCost,Multiset.count_replicate]

end MultisetPrice

end General
end WeightedConversion
