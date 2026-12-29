module

public import BlobAmplification.Product
public import BlobAmplification.Validity

@[expose] public section

namespace BlobAmplification

variable {α : Type*} [DecidableEq α]

open Finset

variable {U : Finset α} {T : Table α} {B D : Finset (Finset α)}

theorem square_mono (U : Finset α) (T : Table α) (h : B ⊆ D) :
    square U T B ⊆ square U T D := by
  intro q hq
  apply square_iff.mpr
  rcases square_iff.mp hq with hk | ⟨hq,a,ha,b,hb,hab,ht,z,hz,haz,hbz⟩
  · exact Or.inl (h hk)
  exact Or.inr ⟨hq,a,ha,b,hb,hab,ht,z,hz,h haz,h hbz⟩

theorem round_mono (U : Finset α) (T : Table α) (h : B ⊆ D) :
    round U T B ⊆ round U T D := by
  intro q hq
  apply round_iff.mpr
  rcases round_iff.mp hq with hk | ⟨F,hf,h5,⟨a,ha,b,hb,hab,hA,hB,c,hc,hca,hcb,hw⟩,hq'⟩
  · exact Or.inl (h hk)
  exact Or.inr ⟨F,hf,h5,⟨a,ha,b,hb,hab,h hA,h hB,c,hc,hca,hcb,hw.imp_left
    (fun e => h e)⟩,hq'⟩

/-- `thm:square` A factor of two in product passes suffices for synchronous simulation. -/
theorem iter_compare (hT : Matching U T) (B : Finset (Finset α)) (m : ℕ) :
    (square U T)^[m] B ⊆ (round U T)^[m] B ∧
    (round U T)^[m] B ⊆ (square U T)^[2*m] B := by
  induction m with
  | zero => exact ⟨Subset.refl _,Subset.refl _⟩
  | succ m ih =>
    rw [Nat.mul_succ,Function.iterate_succ_apply',Function.iterate_succ_apply',
      Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact ⟨(square_to_round _ _ _).trans (round_mono _ _ ih.1),
      (round_mono _ _ ih.2).trans (round_to_squares hT _)⟩

/-- `lem:round` Simultaneous rounds stay between the seeds and the closure. -/
theorem round_sandwich (T : Table α) (hs : B ⊆ quartets U) (m : ℕ) :
    B ⊆ (round U T)^[m] B ∧ (round U T)^[m] B ⊆ closure U T B := by
  induction m with
  | zero => exact ⟨Subset.refl B,seeds_subset_closure hs⟩
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    refine ⟨ih.1.trans subset_union_left,?_⟩
    have h := round_mono U T ih.2
    rwa [(round_closed _ _ _).mpr (closure_closed U T B)] at h

theorem growth_or_done (T : Table α) (hs : B ⊆ quartets U) (m : ℕ) :
    (round U T)^[m] B = closure U T B ∨ B.card + m ≤ ((round U T)^[m] B).card := by
  induction m with
  | zero => exact Or.inr (by simp)
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    let D := (round U T)^[m] B
    have h := round_sandwich T hs m
    by_cases fix : round U T D = D
    · exact Or.inl (fix.trans (Subset.antisymm h.2
        (closure_least h.1 ((round_closed _ _ _).mp fix))))
    right
    have hn : (round U T)^[m] B ≠ closure U T B := by
      intro he
      apply fix
      unfold D
      rw [he]
      exact (round_closed _ _ _).mpr (closure_closed _ _ _)
    have hgt := card_lt_card (show D ⊂ round U T D from
      ⟨subset_union_left,fun hl => fix (Subset.antisymm hl subset_union_left)⟩)
    exact Nat.le_trans (Nat.succ_le_succ (ih.resolve_left hn)) hgt

/-- `lem:round` At most one round per new row suffices. -/
theorem finite_rounds (T : Table α) (hs : B ⊆ quartets U) :
    (round U T)^[(closure U T B).card - B.card] B = closure U T B := by
  rcases growth_or_done T hs ((closure U T B).card - B.card) with h | h
  · exact h
  exact eq_of_subset_of_card_le (round_sandwich T hs _).2 (by omega)

/-- `thm:square` Reaching closure in ordinary rounds bounds the required product rounds. -/
theorem square_rounds (hT : Matching U T) (hs : B ⊆ quartets U) (m : ℕ)
    (hm : (round U T)^[m] B = closure U T B) :
    (square U T)^[2*m] B = closure U T B := by
  apply Subset.antisymm ((iter_compare hT B _).1.trans (round_sandwich T hs _).2)
  exact hm ▸ (iter_compare hT B m).2
theorem round_produces (U : Finset α) (T : Table α) (B : Finset (Finset α)) :
    Produces U T B (round U T B) := by
  intro F hf h5 a ha b hb hab hA hB hw q hq
  exact round_iff.mpr (Or.inr ⟨F,hf,h5,⟨a,ha,b,hb,hab,hA,hB,hw⟩,hq⟩)

theorem round_le (U : Finset α) (T : Table α) (B : Finset (Finset α))
    {n m : ℕ} (h : n ≤ m) : (round U T)^[n] B ⊆ (round U T)^[m] B := by
  induction m,h using Nat.le_induction with
  | base => exact Subset.refl _
  | succ k _ ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans subset_union_left

/-- `cor:depth` A separated fan completes in at most three synchronous rounds. -/
theorem fan_depth {a b c : α} (hd : a ≠ b ∧ a ≠ c ∧ b ≠ c)
    (hA : ({a,b,c} : Finset α) ⊆ U)
    (hsep : ∀ x ∈ U \ ({a,b,c} : Finset α), ∀ y ∈ U \ ({a,b,c} : Finset α),
      x ≠ y → ({x,y} : Finset α) ∉ T {a,c,x,y}) :
    (round U T)^[3] (fanSeeds U {a,b,c}) = quartets U := by
  let B := fanSeeds U {a,b,c}
  have hv := fanSeeds_valid hA (card_triple_eq_three_iff.mpr hd)
  apply Subset.antisymm
  · exact (round_sandwich T hv 3).2.trans (fun _ hq => (mem_closure_iff.mp hq).1)
  intro q hq
  have hprod (m : ℕ) :
      Produces U T ((round U T)^[m] B) ((round U T)^[m+1] B) := by
    rw [Function.iterate_succ_apply']
    exact round_produces _ _ _
  have h := fan_levels (L := fun m => (round U T)^[m] B)
    hd hA hprod (Subset.refl _) (fun x hx y hy hne => Or.inr (hsep x hx y hy hne)) q hq
  have hle := card_le_card (show q \ ({a,b,c} : Finset α) ⊆ q from sdiff_subset)
  have hc := (mem_powersetCard.mp hq).2
  exact round_le U T B (by omega) h

/-- `cor:depth` The ordered caterpillar meets that depth bound. -/
theorem caterpillar_depth (n : ℕ) (hn : 4 ≤ n) :
    (round (range n) orderedCherries)^[3]
      (fanSeeds (range n) (endpointAnchors n)) = quartets (range n) :=
  fan_depth (T := orderedCherries)
    (show (0 : ℕ) ≠ 1 ∧ (0 : ℕ) ≠ n - 1 ∧ (1 : ℕ) ≠ n - 1 by omega)
    (endpointAnchors_subset hn) (endpoint_separation n hn)

/-- `cor:depth` The product implementation completes the caterpillar fan in at most six passes. -/
theorem caterpillar_square_depth (n : ℕ) (hn : 4 ≤ n) :
    (square (range n) orderedCherries)^[6]
      (fanSeeds (range n) (endpointAnchors n)) = quartets (range n) := by
  have h := caterpillar_fan_full n hn
  have hv := fanSeeds_valid (endpointAnchors_subset hn) (endpointAnchors_card hn)
  exact (square_rounds (matching_ordered (range n)) hv 3
    ((caterpillar_depth n hn).trans h.symm)).trans h

end BlobAmplification
