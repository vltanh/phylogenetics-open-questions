module

public import RankedForests.Renaming

@[expose] public section
namespace RankedForests
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000

theorem swap_injective (i : Fin 4) (s t : Ranking)
    (hs : s ∈ rankings 5) (ht : t ∈ rankings 5) (h : swapLabels i s = swapLabels i t) :
    s = t := by
  rw [← (swap_rankings i s hs).2, h, (swap_rankings i t ht).2]

theorem relabel_mem (w : List (Fin 4)) (s : Ranking) (hs : s ∈ rankings 5) :
    relabel w s ∈ rankings 5 := by
  induction w generalizing s with
  | nil => exact hs
  | cons i w ih => exact ih _ (swap_rankings i s hs).1

theorem relabel_injective (w : List (Fin 4)) (s t : Ranking)
    (hs : s ∈ rankings 5) (ht : t ∈ rankings 5) (h : relabel w s = relabel w t) :
    s = t := by
  induction w generalizing s t with
  | nil => exact h
  | cons i w ih =>
    exact swap_injective i s t hs ht
      (ih _ _ (swap_rankings i s hs).1 (swap_rankings i t ht).1 h)

theorem relabel_polynomial (w : List (Fin 4)) (s g : Ranking)
    (hs : s ∈ rankings 5) (hg : g ∈ rankings 5) :
    rankedPolynomial 5 (relabel w s) (relabel w g) = rankedPolynomial 5 s g := by
  induction w generalizing s g with
  | nil => rfl
  | cons i w ih =>
    exact (ih _ _ (swap_rankings i s hs).1 (swap_rankings i g hg).1).trans
      (exchange_polynomial i s g hs hg)

theorem relabel_wicked (w : List (Fin 4)) (s t : Ranking) (x y : ℕ → ℝ)
    (hs : s ∈ rankings 5) (ht : t ∈ rankings 5) :
    WickedPair 5 (relabel w s) (relabel w t) x y ↔ WickedPair 5 s t x y := by
  have he : relabel w s ≠ relabel w t ↔ s ≠ t := by
    exact ⟨fun h e => h (congrArg (relabel w) e), fun h e => h (relabel_injective w s t hs ht e)⟩
  simp only [WickedPair, probability, he, relabel_mem w s hs, relabel_mem w t ht, hs, ht,
    relabel_polynomial w s s hs hs, relabel_polynomial w s t hs ht,
    relabel_polynomial w t t ht ht, relabel_polynomial w t s ht hs]

private def paths : List (Ranking × List (Fin 4)) :=
  (rankings 5).zip [
  [1, 2, 3, 0, 1, 2, 0, 1, 0],
  [1, 2, 3, 0, 1, 2, 0, 1],
  [1, 2, 3, 0, 1, 2, 0, 1],
  [1, 2, 3, 0, 1, 2, 1],
  [1, 2, 3, 0, 1, 2, 1, 0],
  [1, 2, 3, 0, 1, 2, 1],
  [1, 2, 3, 0, 1, 2, 0],
  [1, 2, 3, 0, 1, 2],
  [1, 2, 3, 0, 1, 2],
  [1, 2, 3, 0, 1, 2],
  [1, 2, 3, 0, 1, 2, 1, 0],
  [1, 2, 3, 0, 1, 2, 1, 0],
  [1, 2, 3, 0, 1, 2, 0],
  [1, 2, 3, 0, 1, 2, 0],
  [1, 2, 3, 0, 1, 2, 1],
  [1, 2, 3, 0, 1, 2],
  [1, 2, 3, 0, 1, 2],
  [1, 2, 3, 0, 1, 2, 0, 1],
  [2, 3, 0, 1, 2, 1],
  [2, 3, 0, 1, 2, 1, 0],
  [2, 3, 0, 1, 2, 1],
  [2, 3, 0, 1, 2, 0],
  [2, 3, 0, 1, 2],
  [2, 3, 0, 1, 2],
  [2, 3, 0, 1, 2, 0, 1, 0],
  [2, 3, 0, 1, 2, 0, 1],
  [2, 3, 0, 1, 2, 0, 1],
  [2, 3, 0, 1, 2],
  [2, 3, 0, 1, 2, 1, 0],
  [2, 3, 0, 1, 2, 1, 0],
  [2, 3, 0, 1, 2, 0],
  [2, 3, 0, 1, 2, 0],
  [2, 3, 0, 1, 2, 1],
  [2, 3, 0, 1, 2],
  [2, 3, 0, 1, 2, 0, 1],
  [2, 3, 0, 1, 2],
  [3, 0, 1, 2, 0],
  [3, 0, 1, 2],
  [3, 0, 1, 2],
  [3, 0, 1, 2, 0, 1],
  [3, 0, 1, 2, 0, 1, 0],
  [3, 0, 1, 2, 0, 1],
  [3, 0, 1, 2, 1, 0],
  [3, 0, 1, 2],
  [3, 0, 1, 2, 1, 0],
  [3, 0, 1, 2, 0],
  [3, 0, 1, 2, 1],
  [3, 0, 1, 2, 0],
  [3, 0, 1, 2, 1],
  [3, 0, 1, 2, 1, 0],
  [3, 0, 1, 2, 1],
  [3, 0, 1, 2],
  [3, 0, 1, 2, 0, 1],
  [3, 0, 1, 2],
  [0, 1, 2, 0, 1, 0],
  [0, 1, 2, 0, 1],
  [0, 1, 2, 0, 1],
  [0, 1, 2, 1, 0],
  [0, 1, 2],
  [0, 1, 2, 1, 0],
  [0, 1, 2, 0],
  [0, 1, 2, 1],
  [0, 1, 2, 0],
  [0, 1, 2, 1, 0],
  [0, 1, 2, 1],
  [0, 1, 2, 1],
  [0, 1, 2],
  [0, 1, 2, 0, 1],
  [0, 1, 2],
  [0, 1, 2, 0],
  [0, 1, 2],
  [0, 1, 2],
  [2, 3, 1, 2, 1],
  [2, 3, 1, 2, 1, 0],
  [2, 3, 1, 2, 1],
  [2, 3, 1, 2, 0],
  [2, 3, 1, 2],
  [2, 3, 1, 2],
  [2, 3, 1, 2, 0, 1, 0],
  [2, 3, 1, 2, 0, 1],
  [2, 3, 1, 2, 0, 1],
  [2, 3, 1, 2],
  [2, 3, 1, 2, 1, 0],
  [2, 3, 1, 2, 1, 0],
  [2, 3, 1, 2, 0],
  [2, 3, 1, 2, 0],
  [2, 3, 1, 2, 1],
  [2, 3, 1, 2],
  [2, 3, 1, 2, 0, 1],
  [2, 3, 1, 2],
  [3, 1, 2, 0],
  [3, 1, 2],
  [3, 1, 2],
  [3, 1, 2, 0, 1],
  [3, 1, 2, 0, 1, 0],
  [3, 1, 2, 0, 1],
  [3, 1, 2, 1, 0],
  [3, 1, 2],
  [3, 1, 2, 1, 0],
  [3, 1, 2, 0],
  [3, 1, 2, 1],
  [3, 1, 2, 0],
  [3, 1, 2, 1],
  [3, 1, 2, 1, 0],
  [3, 1, 2, 1],
  [3, 1, 2],
  [3, 1, 2, 0, 1],
  [3, 1, 2],
  [1, 2, 0, 1, 0],
  [1, 2, 0, 1],
  [1, 2, 0, 1],
  [1, 2, 1, 0],
  [1, 2],
  [1, 2, 1, 0],
  [1, 2, 0],
  [1, 2, 1],
  [1, 2, 0],
  [1, 2, 1, 0],
  [1, 2, 1],
  [1, 2, 1],
  [1, 2],
  [1, 2, 0, 1],
  [1, 2],
  [1, 2, 0],
  [1, 2],
  [1, 2],
  [3, 2, 0],
  [3, 2],
  [3, 2],
  [3, 2, 0, 1],
  [3, 2, 0, 1, 0],
  [3, 2, 0, 1],
  [3, 2, 1, 0],
  [3, 2],
  [3, 2, 1, 0],
  [3, 2, 0],
  [3, 2, 1],
  [3, 2, 0],
  [3, 2, 1],
  [3, 2, 1, 0],
  [3, 2, 1],
  [3, 2],
  [3, 2, 0, 1],
  [3, 2],
  [2, 0, 1, 0],
  [2, 0, 1],
  [2, 0, 1],
  [2, 1, 0],
  [2],
  [2, 1, 0],
  [2, 0],
  [2, 1],
  [2, 0],
  [2, 1, 0],
  [2, 1],
  [2, 1],
  [2],
  [2, 0, 1],
  [2],
  [2, 0],
  [2],
  [2],
  [0, 1, 0],
  [0, 1],
  [0, 1],
  [1, 0],
  [],
  [1, 0],
  [0],
  [1],
  [0],
  [1, 0],
  [1],
  [1],
  [],
  [0, 1],
  [],
  [0],
  [],
  []
]

private theorem paths_checked :
    paths.map Prod.fst = rankings 5 ∧ ∀ p ∈ paths, relabel p.2 p.1 ∈ canonical := by
  decide +kernel

theorem normalize_rank (s : Ranking) (hs : s ∈ rankings 5) :
    ∃ w : List (Fin 4), relabel w s ∈ canonical := by
  rw [← paths_checked.1, List.mem_map] at hs
  obtain ⟨p, hp, rfl⟩ := hs
  exact ⟨p.2, paths_checked.2 p hp⟩

end RankedForests
