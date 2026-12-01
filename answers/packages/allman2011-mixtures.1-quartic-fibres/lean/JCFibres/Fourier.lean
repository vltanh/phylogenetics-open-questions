import JCFibres.Defs

namespace JCFibres

theorem fourier_table (v : Params) (g1 g2 g3 g4 : Fin 4) :
    fourierMix v g1 g2 g3 g4 = fourierFromObs (observe v) g1 g2 g3 g4 := by
  fin_cases g1 <;> fin_cases g2 <;> fin_cases g3 <;> fin_cases g4 <;>
    norm_num [fourierMix, fourierTree, fourierFromObs, xor4, edgeFactor,
      cherryIndex, observe, cherry] <;> ring

theorem observable_complete (v w : Params) :
    observe v = observe w ↔
      ∀ g1 g2 g3 g4, fourierMix v g1 g2 g3 g4 = fourierMix w g1 g2 g3 g4 := by
  constructor
  · intro h g1 g2 g3 g4
    rw [fourier_table, fourier_table, h]
  · intro h
    have H (g1 g2 g3 g4 : Fin 4) := h g1 g2 g3 g4
    apply Obs.ext
    · funext i j
      fin_cases i <;> fin_cases j
      · simpa [fourierMix, fourierTree, xor4, edgeFactor, observe, cherry,
          mul_assoc, mul_left_comm, mul_comm] using H 1 0 1 0
      · simpa [fourierMix, fourierTree, xor4, edgeFactor, observe, cherry,
          mul_assoc, mul_left_comm, mul_comm] using H 1 0 0 1
      · simpa [fourierMix, fourierTree, xor4, edgeFactor, observe, cherry,
          mul_assoc, mul_left_comm, mul_comm] using H 1 0 2 3
      · simpa [fourierMix, fourierTree, xor4, edgeFactor, observe, cherry,
          mul_assoc, mul_left_comm, mul_comm] using H 0 1 1 0
      · simpa [fourierMix, fourierTree, xor4, edgeFactor, observe, cherry,
          mul_assoc, mul_left_comm, mul_comm] using H 0 1 0 1
      · simpa [fourierMix, fourierTree, xor4, edgeFactor, observe, cherry,
          mul_assoc, mul_left_comm, mul_comm] using H 0 1 2 3
      · simpa [fourierMix, fourierTree, xor4, edgeFactor, observe, cherry,
          mul_assoc, mul_left_comm, mul_comm] using H 1 2 3 0
      · simpa [fourierMix, fourierTree, xor4, edgeFactor, observe, cherry,
          mul_assoc, mul_left_comm, mul_comm] using H 1 2 0 3
      · simpa [fourierMix, fourierTree, xor4, edgeFactor, observe, cherry,
          mul_assoc, mul_left_comm, mul_comm] using H 1 2 1 2
    · simpa [fourierMix, fourierTree, xor4, edgeFactor, observe, cherry,
        mul_assoc, mul_left_comm, mul_comm] using H 1 1 0 0
    · simpa [fourierMix, fourierTree, xor4, edgeFactor, observe, cherry,
        mul_assoc, mul_left_comm, mul_comm] using H 0 0 1 1
    · simpa [fourierMix, fourierTree, xor4, edgeFactor, observe, cherry,
        mul_assoc, mul_left_comm, mul_comm] using H 1 1 1 1

theorem observe_swap (v : Params) : observe (swap v) = observe v := by
  apply Obs.ext
  · funext i j
    simp only [observe, swap]
    ring
  · simp only [observe, swap]
    ring
  · simp only [observe, swap]
    ring
  · simp only [observe, swap]
    ring

theorem swap_swap (v : Params) : swap (swap v) = v := by
  cases v
  simp [swap]

theorem biological_nonzero {v : Params} (h : Biological v) : Nonzero v := by
  refine ⟨ne_of_gt h.1, ne_of_gt (sub_pos.mpr h.2.1), ?_⟩
  intro a ha
  exact ne_of_gt (h.2.2 a ha).1

theorem interior_biological {v : Params} (h : Interior v) : Biological v := by
  exact ⟨h.1, h.2.1, fun a ha => ⟨(h.2.2 a ha).1, le_of_lt (h.2.2 a ha).2⟩⟩

theorem biological_swap {v : Params} (h : Biological v) : Biological (swap v) := by
  rcases h with ⟨hp, hp1, he⟩
  refine ⟨by dsimp [swap]; linarith, by dsimp [swap]; linarith, ?_⟩
  intro a ha
  apply he a
  simpa [edgeList, swap, or_comm, or_left_comm, or_assoc] using ha

theorem interior_swap {v : Params} (h : Interior v) : Interior (swap v) := by
  rcases h with ⟨hp, hp1, he⟩
  refine ⟨by dsimp [swap]; linarith, by dsimp [swap]; linarith, ?_⟩
  intro a ha
  apply he a
  simpa [edgeList, swap, or_comm, or_left_comm, or_assoc] using ha

theorem nonzero_swap {v : Params} (h : Nonzero v) : Nonzero (swap v) := by
  rcases h with ⟨hp, hp1, he⟩
  refine ⟨hp1, by simpa [swap] using hp, ?_⟩
  intro a ha
  apply he a
  simpa [edgeList, swap, or_comm, or_left_comm, or_assoc] using ha

end JCFibres
