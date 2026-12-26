import MultistateParsimony.Repair

namespace MultistateParsimony

universe u v w
open Finset
variable {α : Type u} [Fintype α] [DecidableEq α]

/-- Every oriented split has at most two preimages over an erasure witness. -/
theorem erasure_fiber_card_le_two (M : SplitSystem α) (w : α × Finset α) :
    (M.filter (fun A => A.erase w.1 = w.2)).card ≤ 2 := by
  have sub : M.filter (fun A => A.erase w.1 = w.2) ⊆
      {w.2,insert w.1 w.2} := by
    intro A hA
    have h := (mem_filter.mp hA).2
    rcases erase_fiber A w.1 with hA | hA
    · exact mem_insert.mpr (Or.inl (hA.trans h))
    · exact mem_insert.mpr (Or.inr (mem_singleton.mpr (hA.trans (congrArg (insert w.1) h))))
  have hh := card_le_card sub
  have hc : ({w.2,insert w.1 w.2} : Finset (Finset α)).card ≤ 2 := by
    exact card_le_two
  omega

/-- There are at least n−3 distinct erased witnesses above each missing split. -/
theorem witnesses_above (S U : SplitSystem α) (hS : PairwiseCompatible S)
    (hn : 5 ≤ Fintype.card α) {A : Finset α}
    (hA : A ∈ missing S U) (hi : Internal A) :
    Fintype.card α - 3 ≤
      ((witnesses S U).filter (fun w => A.erase w.1 = w.2)).card := by
  have hAU : A ∈ U := (mem_sdiff.mp hA).1
  have hAS : A ∉ S := (mem_sdiff.mp hA).2
  let good : Finset α := univ \ repairs S A
  have hgood : Fintype.card α - 3 ≤ good.card := by
    have hr := at_most_three_repairs S hS A hi hn
    dsimp [good]
    rw [card_sdiff, inter_univ, card_univ]
    omega
  have maps : ∀ x ∈ good,
      (x,A.erase x) ∈ (witnesses S U).filter (fun w => A.erase w.1 = w.2) := by
    intro x hx
    have hxr : toggle A x ∉ S := by
      have h := (mem_sdiff.mp hx).2
      simpa [repairs] using h
    apply mem_filter.mpr
    refine ⟨mem_sdiff.mpr ⟨?_,?_⟩,rfl⟩
    · exact (mem_deck_iff U x (A.erase x)).mpr ⟨A,hAU,rfl⟩
    · intro hh
      exact hxr ((repaired_iff hAS x).mp hh)
  have hc := Finset.card_le_card_of_injOn
    (s := good)
    (t := (witnesses S U).filter (fun w : α × Finset α => A.erase w.1 = w.2))
    (fun x => (x,A.erase x)) maps
    (by intro x hx y hy h; exact congrArg Prod.fst h)
  omega

/-- Uniform oriented split-deck bound. No tree, score, or reconstruction
hypothesis is assumed: compatibility and internality suffice. -/
theorem split_deck_lower_bound (S U : SplitSystem α)
    (hS : PairwiseCompatible S) (hn : 5 ≤ Fintype.card α)
    (hi : ∀ A ∈ missing S U, Internal A) :
    (missing S U).card * (Fintype.card α - 3) ≤ 2 * (witnesses S U).card := by
  have h := Finset.card_mul_le_card_mul
    (s := missing S U) (t := witnesses S U)
    (m := Fintype.card α - 3) (n := 2)
    (fun A w => A.erase w.1 = w.2)
    (fun A hA => by
      simpa only [Finset.bipartiteAbove] using witnesses_above S U hS hn hA (hi A hA))
    (fun w hw => by
      simpa only [Finset.bipartiteBelow] using erasure_fiber_card_le_two (missing S U) w)
  simpa [Nat.mul_comm] using h

/-- Equal-size decks have equally many witnesses in either direction. -/
theorem witness_card_symmetry (S U : SplitSystem α)
    (h : (deck S).card = (deck U).card) :
    (witnesses S U).card = (witnesses U S).card := by
  have a := Finset.card_sdiff_add_card_inter (deck U) (deck S)
  have b := Finset.card_sdiff_add_card_inter (deck S) (deck U)
  rw [Finset.inter_comm (deck U) (deck S)] at a
  dsimp [witnesses]
  omega

/-- For six or more taxa, source-only singleton witnesses outnumber all
competitor-only splits, even before the alphabet factor is used. -/
theorem witnesses_strictly_more (S U : SplitSystem α)
    (hS : PairwiseCompatible S) (hn : 6 ≤ Fintype.card α)
    (hi : ∀ A ∈ missing S U, Internal A)
    (hd : 0 < (missing S U).card)
    (hdeck : (deck S).card = (deck U).card) :
    (missing S U).card < (witnesses U S).card := by
  have h := split_deck_lower_bound S U hS (by omega) hi
  rw [witness_card_symmetry S U hdeck] at h
  have hfac : 3 ≤ Fintype.card α - 3 := by omega
  have hm := Nat.mul_le_mul_left (missing S U).card hfac
  omega

end MultistateParsimony
