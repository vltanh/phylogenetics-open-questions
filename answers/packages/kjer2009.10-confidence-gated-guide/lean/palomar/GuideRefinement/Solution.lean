module
public import GuideRefinement.Main
import all GuideRefinement.Main

open scoped BigOperators

public section

namespace GuideRefinement

theorem passes_lower_threshold {C : Type} (confidence : C → ℚ) {s t : ℚ}
    (hs : s ≤ t) (h : passes confidence t) : passes confidence s := by
  intro column
  exact le_trans hs (h column)

theorem exact_margin {B G : Type} [Fintype B] (M : Model B G) (u v : G) :
    (∀ scenario, margin M u v ≤ improvement M u v scenario) ∧
      ∃ scenario, improvement M u v scenario = margin M u v := by
  constructor
  · intro scenario
    apply add_le_add_right
    apply Finset.sum_le_sum
    intro b _
    let := M.finiteMask b
    exact Finset.min'_le _ _ (Finset.mem_image.mpr ⟨scenario b, Finset.mem_univ _, rfl⟩)
  · have attain (b : B) : ∃ w : M.Mask b,
        M.cost b u w - M.cost b v w = blockMargin M u v b := by
      let := M.finiteMask b
      let costs := Finset.univ.image (fun w : M.Mask b => M.cost b u w - M.cost b v w)
      have h : costs.Nonempty := by
        let w := Classical.choice (M.nonemptyMask b)
        exact ⟨_, Finset.mem_image.mpr ⟨w, Finset.mem_univ _, rfl⟩⟩
      obtain ⟨w, _, hw⟩ := Finset.mem_image.mp (Finset.min'_mem costs h)
      exact ⟨w, hw⟩
    choose scenario eq using attain
    exact ⟨scenario, congrArg (_ + ·) (Finset.sum_congr rfl (fun b _ => eq b))⟩

theorem positive_margin_iff {B G : Type} [Fintype B] (M : Model B G) (u v : G) :
    0 < margin M u v ↔ ∀ scenario, 0 < improvement M u v scenario := by
  obtain ⟨bound, witness⟩ := exact_margin M u v
  constructor
  · intro hp scenario
    exact lt_of_lt_of_le hp (bound scenario)
  · intro hp
    obtain ⟨scenario, eq⟩ := witness
    rw [← eq]
    exact hp scenario

theorem margins_compose {B G : Type} [Fintype B] (M : Model B G) (u v w : G) :
    margin M u v + margin M v w ≤ margin M u w := by
  obtain ⟨s, hs⟩ := (exact_margin M u w).2
  refine (add_le_add ((exact_margin M u v).1 s) ((exact_margin M v w).1 s)).trans ?_
  rw [← hs]
  simp only [improvement, Finset.sum_sub_distrib]
  omega

theorem frozen_epoch_bound {B G : Type} [Fintype B] [Fintype G]
    (M : Model B G) (moves : List G)
    (steps : moves.IsChain (fun a b => 0 < margin M a b)) :
    moves.length ≤ Fintype.card G := by
  let s := fun b => Classical.choice (M.nonemptyMask b)
  let score := fun g => M.core g + ∑ b, M.cost b g (s b)
  have descend : moves.IsChain (fun a b => score b < score a) := by
    apply steps.imp
    intro a b h
    have pos := ((positive_margin_iff M a b).mp h) s
    simp only [improvement, Finset.sum_sub_distrib] at pos
    unfold score
    omega
  have htrans : Trans (fun a b => score b < score a) (fun a b => score b < score a)
      (fun a b => score b < score a) := ⟨fun h k => lt_trans k h⟩
  have uniq : moves.Nodup := by
    change moves.Pairwise (· ≠ ·)
    apply descend.pairwise.imp
    intro a b h eq
    exact (ne_of_lt h) (congrArg score eq.symm)
  exact uniq.length_le_card

theorem all_epochs_bound {G : Type} [Fintype G] (b : ℕ)
    (epochs : Fin (b + 1) → List G) (sizes : ∀ i, (epochs i).length ≤ Fintype.card G) :
    (∑ i, ((epochs i).length - 1)) ≤ (b + 1) * (Fintype.card G - 1) := by
  calc
    _ ≤ ∑ _i : Fin (b + 1), (Fintype.card G - 1) :=
      Finset.sum_le_sum fun i _ => Nat.sub_le_sub_right (sizes i) 1
    _ = _ := by simp

/-- Corollary 2 for strictly growing sets of admitted blocks. Each epoch can
use its own masks and scoring functions on the respective frozen set. -/
theorem certified_run_bound {B G : Type} [Fintype B] [Fintype G] {k : ℕ}
    (admitted : Fin k → Finset B) (growth : StrictMono admitted)
    (M : ∀ i, Model ↥(admitted i) G) (epochs : Fin k → List G)
    (steps : ∀ i, (epochs i).IsChain (fun a c => 0 < margin (M i) a c)) :
    (∑ i, ((epochs i).length - 1)) ≤ (Fintype.card B + 1) * (Fintype.card G - 1) := by
  let rank : Fin k → Fin (Fintype.card B + 1) := fun i =>
    ⟨(admitted i).card, Nat.lt_succ_of_le (Finset.card_le_univ _)⟩
  have inc : StrictMono rank := fun _ _ h => Finset.card_lt_card (growth h)
  have count : k ≤ Fintype.card B + 1 := by
    simpa using Fintype.card_le_of_injective _ inc.injective
  calc
    _ ≤ ∑ _i : Fin k, (Fintype.card G - 1) :=
      Finset.sum_le_sum fun i _ =>
        Nat.sub_le_sub_right (frozen_epoch_bound (M i) (epochs i) (steps i)) 1
    _ = k * (Fintype.card G - 1) := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ count

end GuideRefinement
