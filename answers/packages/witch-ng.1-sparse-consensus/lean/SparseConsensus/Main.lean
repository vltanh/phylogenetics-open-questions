module
public import SparseConsensus.Ties

public section
open scoped Classical

namespace SparseConsensus

/-- The endpoint-membership diagonal guard is the literal numeric dense guard. -/
theorem diagonal_guard (E : Finset Point) (w : Point → ℚ)
    (hpos : PositiveCoordinates E) (I J : ℕ) :
    (I + 1, J + 1) ∈ Maximizers E w (I + 1) (J + 1) ↔
      (I + 1, J + 1) ∈ E ∧
        denseScore E w I J + w (I + 1, J + 1) =
          denseScore E w (I + 1) (J + 1) := by
  simp only [Maximizers, Set.mem_ofPred_eq, corner_endpoint,
    sparse_dense_value E w hpos, add_comm]

/-- The endpoint-existence up guard is the literal numeric dense guard. -/
theorem up_guard (E : Finset Point) (w : Point → ℚ)
    (hpos : PositiveCoordinates E) (I J : ℕ)
    (hv : 0 < denseScore E w (I + 1) (J + 1)) :
    (∃ p, Eligible (Maximizers E w (I + 1) (J + 1)) I (J + 1) p) ↔
      denseScore E w I (J + 1) = denseScore E w (I + 1) (J + 1) := by
  rw [← sparse_dense_value E w hpos (I + 1) (J + 1)] at hv
  rw [← sparse_dense_value E w hpos I (J + 1),
      ← sparse_dense_value E w hpos (I + 1) (J + 1)]
  constructor
  · rintro ⟨p, hp⟩
    apply le_antisymm (rectangle_mono (Nat.le_succ _) le_rfl)
    have hle := endpoint_le_rectangle (w := w) hp.1.1 hp.2
    simpa [hp.1.2] using hle
  · intro heq
    rcases maxList_attains (boxLabels E (endpointScore E w) I (J + 1)) with hz | ⟨v, hvv, he⟩
    · have hzero : rectangleScore E w I (J + 1) = 0 := hz
      linarith
    · rcases mem_boxLabels.mp hvv with ⟨p, hp, hb, hval⟩
      exact ⟨p, ⟨hp, hval.trans (he.trans heq)⟩, hb⟩

theorem sparse_trace_unique {E : Finset Point} {w : Point → ℚ}
    {I J : ℕ} {l r : List Point}
    (hl : SparseTrace E w I J l) (hr : SparseTrace E w I J r) : l = r := by
  induction hl generalizing r with
  | empty hz =>
      cases hr with
      | empty => rfl
      | step hv => linarith
  | @step I J p tail hv hp ht ih =>
      cases hr with
      | empty hz => linarith
      | @step _ _ q rest _ hq hrest =>
          have heq := preferred_unique hp hq
          subst q
          exact congrArg (List.cons p) (ih hrest)

theorem sparse_trace_exists (E : Finset Point) (w : Point → ℚ)
    (hpos : PositiveCoordinates E) (I J : ℕ) :
    ∃ l, SparseTrace E w I J l := by
  have aux : ∀ I J, ∃ l, SparseTrace E w I J l := by
    intro I
    induction I using Nat.strong_induction_on with
    | ind I ih =>
      intro J
      by_cases hz : rectangleScore E w I J = 0
      · exact ⟨[], SparseTrace.empty hz⟩
      · have hv : 0 < rectangleScore E w I J := by
          exact lt_of_le_of_ne (rectangle_nonneg E w I J) (Ne.symm hz)
        rcases maxList_attains (boxLabels E (endpointScore E w) I J) with hh | ⟨v, hvm, he⟩
        · exact False.elim (hz hh)
        · rcases mem_boxLabels.mp hvm with ⟨p, hp, hb, hval⟩
          have heleg : Eligible (Maximizers E w I J) I J p :=
            ⟨⟨hp, hval.trans he⟩, hb⟩
          have hmaxpos : ∀ q ∈ Maximizers E w I J, 0 < q.1 ∧ 0 < q.2 :=
            fun q hq => hpos q hq.1
          rcases dense_first_exists (Maximizers E w I J) hmaxpos I J ⟨p, heleg⟩ with ⟨q, hq⟩
          have hpreferred := dense_first_preferred hq
          have hqpos := (hpos q hpreferred.1.1.1).1
          have hqbound := hpreferred.1.2.1
          have hsmaller : q.1 - 1 < I := by omega
          rcases ih (q.1 - 1) hsmaller (q.2 - 1) with ⟨tail, ht⟩
          exact ⟨q :: tail, SparseTrace.step hv hpreferred ht⟩
  exact aux I J

/-- The returned pair list is a feasible alignment and attains the optimum. -/
theorem sparse_trace_optimal {E : Finset Point} {w : Point → ℚ}
    (hpos : PositiveCoordinates E) {I J : ℕ} {l : List Point}
    (h : SparseTrace E w I J l) :
    Admissible E I J l ∧ chainWeight w l = rectangleScore E w I J := by
  induction h with
  | empty hz =>
      exact ⟨⟨IsChain.nil, by simp⟩, by simpa [chainWeight] using hz.symm⟩
  | @step I J p tail hv hp ht ih =>
      have hmem : p ∈ E := hp.1.1.1
      have hval : endpointScore E w p = rectangleScore E w I J := hp.1.1.2
      have hbox : InBox I J p := hp.1.2
      have hpositive := hpos p hmem
      have hi : p.1 - 1 + 1 = p.1 := by omega
      have hj : p.2 - 1 + 1 = p.2 := by omega
      have hend : endpointScore E w p =
          w p + rectangleScore E w (p.1 - 1) (p.2 - 1) := by
        simpa only [hi, hj, Prod.mk.eta] using
          corner_endpoint E w (p.1 - 1) (p.2 - 1)
      constructor
      · constructor
        · cases tail with
          | nil => exact IsChain.singleton hmem
          | cons q rest =>
              have hqb := ih.1.2 q (by simp)
              unfold InBox at hqb
              have hb : Before q p := ⟨by omega, by omega⟩
              exact IsChain.extend hmem hb ih.1.1
        · intro q hq
          rcases List.mem_cons.mp hq with rfl | hqt
          · exact hbox
          · have hqb := ih.1.2 q hqt
            exact ⟨by have := hbox.1; have := hqb.1; omega,
              by have := hbox.2; have := hqb.2; omega⟩
      · have hsum : chainWeight w (p :: tail) = w p + chainWeight w tail := by
          simp [chainWeight]
        rw [hsum, ih.2, ← hend, hval]

/-- One Bellman label per distinct supported cell is enough for every optimum. -/
theorem consensus_correct (E : Finset Point) (w : Point → ℚ)
    (hpos : PositiveCoordinates E) (I J : ℕ) :
    IsGreatest {v : ℚ | ∃ l, Admissible E I J l ∧ chainWeight w l = v}
      (denseScore E w I J) := by
  rw [← sparse_dense_value E w hpos I J]
  exact rectangle_optimal E w I J

end SparseConsensus
