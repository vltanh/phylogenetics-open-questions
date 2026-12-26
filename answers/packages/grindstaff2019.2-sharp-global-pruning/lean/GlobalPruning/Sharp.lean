import GlobalPruning.Retained

namespace GlobalPruning
open scoped BigOperators
variable {α : Type*} [Fintype α] [DecidableEq α]

@[simp] theorem active_indicator (S : Finset (Finset α)) : active (indicator S) = S := by
  ext s
  simp [active, indicator]

 theorem indicator_isTree {S : Finset (Finset α)} (hS : Laminar S) (he : ∅ ∉ S) :
    IsTree (indicator S) := by
  refine ⟨?_, ?_, ?_⟩
  · intro s
    simp only [indicator, PiLp.toLp_apply]
    split_ifs <;> norm_num
  · simp [indicator, he]
  · simpa only [active_indicator] using hS

 theorem norm_indicator (S : Finset (Finset α)) :
    ‖indicator S‖ = Real.sqrt S.card := by
  simp [EuclideanSpace.norm_eq, indicator, Finset.sum_ite_mem]

 theorem prune_indicator_single {S : Finset (Finset α)} (L t : Finset α)
    (ht : t.Nonempty) (hSL : ∀ s ∈ S, s ∩ L = t) :
    prune L (indicator S) =
      WithLp.toLp 2 (fun u => if u = t then (S.card : ℝ) else 0) := by
  ext u
  rw [prune_on_support L (indicator S) S (by intro s hs; simp [indicator, hs])]
  by_cases hu : u = t
  · subst u
    have hF : fiber S L t = S := by
      ext s
      simp only [fiber, Finset.mem_filter]
      exact ⟨And.left, fun hs => ⟨hs, hSL s hs⟩⟩
    simp only [ht, if_true, hF, PiLp.toLp_apply]
    have hsum : (∑ s ∈ S, indicator S s) = (S.card : ℝ) := by
      calc
        _ = ∑ _s ∈ S, (1 : ℝ) := Finset.sum_congr rfl (by intro s hs; simp [indicator, hs])
        _ = _ := by simp
    simpa using hsum
  · have hF : fiber S L u = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro s hs
      obtain ⟨hsS, hsu⟩ := Finset.mem_filter.mp hs
      exact hu (hsu.symm.trans (hSL s hsS))
    simp [hF, hu]

 theorem ladder_laminar (m : ℕ) : Laminar (ladder m) := by
  intro a ha b hb
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hb
  rcases le_total (i.castSucc : Fin (m + 2)) j.castSucc with h | h
  · left
    intro k hk
    exact Finset.mem_Iic.mpr ((Finset.mem_Iic.mp hk).trans h)
  · right; left
    intro k hk
    exact Finset.mem_Iic.mpr ((Finset.mem_Iic.mp hk).trans h)

 theorem ladder_not_empty_member (m : ℕ) : ∅ ∉ ladder m := by
  intro h
  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h
  have hm : i.castSucc ∈ Finset.Iic (i.castSucc : Fin (m + 2)) := by simp
  rw [hi] at hm
  simp at hm

 theorem ladder_card (m : ℕ) : (ladder m).card = m + 1 := by
  unfold ladder
  rw [Finset.card_image_of_injective]
  · simp
  · intro i j h
    have hc := congrArg Finset.card h
    simp only [Fin.card_Iic, Fin.val_castSucc] at hc
    apply Fin.ext
    omega

 theorem ladder_restriction (m : ℕ) :
    ∀ s ∈ ladder m, s ∩ ladderRetained m = {0} := by
  intro s hs
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hs
  ext a
  simp only [Finset.mem_inter, Finset.mem_Iic, ladderRetained,
    Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hle, rfl | hlast⟩
    · rfl
    · subst a
      have hval : m + 1 ≤ i.val := by exact hle
      have hi := i.isLt
      omega
  · rintro rfl
    exact ⟨by simp, Or.inl rfl⟩

 theorem ladder_missing (m : ℕ) : missing (ladderRetained m) = m := by
  have hn : (0 : Fin (m + 2)) ≠ Fin.last (m + 1) := by
    intro h
    have hv := congrArg Fin.val h
    simp only [Fin.val_zero, Fin.val_last] at hv
    omega
  simp [missing, Finset.card_sdiff, ladderRetained, hn]

/-- A concrete equality example exists for every number m of deleted taxa. -/
 theorem sharp_family (m : ℕ) :
    let L := ladderRetained m
    let x := indicator (ladder m)
    IsTree x ∧ missing L = m ∧
      bhv x 0 = Real.sqrt (m + 1) ∧
      bhv (prune L x) 0 = m + 1 := by
  dsimp
  have hx := indicator_isTree (ladder_laminar m) (ladder_not_empty_member m)
  refine ⟨hx, ladder_missing m, ?_, ?_⟩
  · rw [bhv_sameOrthant hx zero_isTree (sameOrthant_zero hx), dist_zero_right,
      norm_indicator, ladder_card]
    norm_cast
  · rw [bhv_sameOrthant (prune_isTree _ hx) zero_isTree
      (sameOrthant_zero (prune_isTree _ hx)), dist_zero_right]
    rw [prune_indicator_single _ {0} (Finset.singleton_nonempty _) (ladder_restriction m)]
    simp [EuclideanSpace.norm_eq, ladder_card, Real.sqrt_sq_eq_abs] <;> positivity

/-- Every universal Lipschitz factor must be at least sqrt(m+1). -/
 theorem sharp_factor (m : ℕ) (C : ℝ)
    (hC : ∀ (x y : Weight (Fin (m + 2))), IsTree x → IsTree y →
      bhv (prune (ladderRetained m) x) (prune (ladderRetained m) y) ≤ C * bhv x y) :
    Real.sqrt (m + 1) ≤ C := by
  obtain ⟨hx, _, hdist, hpruned⟩ := sharp_family m
  have h := hC (indicator (ladder m)) 0 hx zero_isTree
  rw [prune_zero, hdist, hpruned] at h
  have hs : 0 < Real.sqrt (m + 1 : ℝ) := by positivity
  have hs2 := Real.sq_sqrt (show (0 : ℝ) ≤ m + 1 by positivity)
  nlinarith

/-- On 64 taxa, deleting 61 gives exact expansion sqrt(62), which exceeds 6. -/
 theorem sixty_four_taxon_witness :
    IsTree (indicator (ladder 61)) ∧
      bhv (prune (ladderRetained 61) (indicator (ladder 61))) 0 >
        6 * bhv (indicator (ladder 61)) 0 := by
  obtain ⟨hx, _, hdist, hp⟩ := sharp_family 61
  refine ⟨hx, ?_⟩
  rw [hdist, hp]
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 62 by norm_num)
  have hn := Real.sqrt_nonneg (62 : ℝ)
  norm_num
  nlinarith [sq_nonneg (Real.sqrt 62 - 8)]

end GlobalPruning
