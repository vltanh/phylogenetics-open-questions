module

public import MulticopyScoring.TreeDefs
public import MulticopyScoring.Adjacent
public import MulticopyScoring.Exterior

@[expose] public section

noncomputable section
open Finset MulticopyScoringDraft

namespace MulticopyScoring

variable {S : Type*} [DecidableEq S]

theorem visit_criterion (s : S) (t : Family S) : 0 < visits s t ↔ s ∈ names t := by
  induction t with
  | leaf x => by_cases h : x = s <;> simp [h, visits, names, Ne.symm]
  | node flag l r hl hr => simp [visits, names, hl, hr]

/-- `lem:crossing` A correction at every shared child species cancels all extra occurrences. -/
theorem correction_count (s : S) (t : Family S) :
    negative s t = visits s t - 1 := by
  induction t with
  | leaf x => by_cases h : x = s <;> simp [visits, negative, h]
  | node flag l r hl hr =>
      simp only [negative, visits, hl, hr, correction, mem_inter, ← visit_criterion]
      split <;> omega

/-- `lem:crossing` Subtree correction totals agree with interior adjacent pairs. -/
theorem adjacent_count {Copy : Type*} [DecidableEq Copy]
    (leading middle trailing : List Copy) (unique : (leading ++ middle ++ trailing).Nodup)
    (s : S) (t : Family S) (hm : middle.length = visits s t) :
    ((adjacent (leading ++ middle ++ trailing)).filter
      (fun pair => decide (pair.1 ∈ middle ∧ pair.2 ∈ middle))).length = negative s t := by
  rw [interior_adjacent_occurrences _ _ _ unique, hm, correction_count]

/-- `lem:crossing` The correction count equals the leaf excess over distinct species. -/
theorem sparse_events (t : Family S) : corrections t + (names t).card = tips t := by
  induction t with
  | leaf s => simp [corrections, names, tips]
  | node flag l r hl hr =>
      rw [corrections, correction, tips, names]
      have := card_union_add_card_inter (names l) (names r)
      omega

/-- `thm:inside` A signed additive pass sums exactly once per distinct species. -/
theorem signed_identity {A : Type*} [AddCommGroup A] (f : S → A) (t : Family S) :
    signedSum f t = ∑ s ∈ names t, f s := by
  induction t with
  | leaf s => simp [signedSum, names]
  | node flag l r hl hr =>
      rw [signedSum, names, correction, hl, hr, sub_eq_iff_eq_add]
      exact sum_union_inter.symm

/-- `thm:inside` The signed color pass yields every descendant intersection. -/
theorem inside_exact (c : Paint S) (t : Family S) : inside c t = ColorCount (names t) c := by
  funext i
  simp [inside, signed_identity, sum_boole, ColorCount]

/-- `prop:tags` The constant signed pass certifies all speciation tags. -/
theorem valid_iff_checked (t : Family S) : checkTags t ↔ valid t := by
  induction t with
  | leaf s => rfl
  | node flag l r hl hr =>
      simp only [checkTags, valid, hl, hr, signed_identity, names, sum_const, nsmul_eq_mul,
        mul_one, ← Nat.cast_add, Nat.cast_inj, tag_cardinality_test]

end MulticopyScoring
