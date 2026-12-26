import BandLoss.Paths

namespace BandLoss

private def runNode (x b q : ℕ) (m : Op) : Node :=
  ⟨x + q, b, q, if q = 0 then m else .pair⟩

/-- A literal run of r paired A's, with arbitrary preceding mode. -/
private theorem pair_run (R x b r : ℕ) (m : Op) (hr : r ≤ R)
    (keep : Node → Prop) (hk : ∀ q, q ≤ r → keep (runNode x b q m)) :
    Walk R keep (runNode x b 0 m) (runNode x b r m) (r : ℤ) := by
  revert hr hk
  induction r with
  | zero =>
      intro hr hk
      simpa using Walk.nil (runNode x b 0 m) (hk 0 (by omega))
  | succ r ih =>
      intro hr hk
      have hr' : r ≤ R := by omega
      have hq : r ≠ R := by omega
      have hrun := ih hr' (fun q h => hk q (by omega))
      have hn : advance R (runNode x b r m) .pair = runNode x b (r + 1) m := by
        simp [advance, nextBlock, nextPhase, runNode, hq, Nat.add_assoc]
      have hc : weight R (runNode x b r m) .pair = 1 := by
        simp [weight, runNode, hq]
      have he : Walk R keep (runNode x b r m) (runNode x b (r + 1) m) 1 := by
        rw [← hn, ← hc]
        apply Walk.single
        · exact hk r (by omega)
        · rw [hn]
          exact hk (r + 1) (by omega)
      simpa using hrun.trans he

theorem diag_blockNode (R b q : ℕ) (m : Op) :
    diag R (blockNode R b q m) = (b : ℤ) := by
  simp [diag, y, blockNode, Nat.add_mul] <;> ring

theorem blockNode_strip {R k w b q : ℕ} (hb : b < k) (hq : q ≤ R) (hw : b ≤ w)
    (m : Op) : Strip R k 0 w (blockNode R b q m) := by
  have hx : R * b + q ≤ R * k := by
    calc
      R * b + q ≤ R * (b + 1) := by nlinarith
      _ ≤ R * k := Nat.mul_le_mul_left R (by omega)
  have hy : (R + 1) * b + q ≤ (R + 1) * k := by
    calc
      (R + 1) * b + q ≤ (R + 1) * (b + 1) := by nlinarith
      _ ≤ (R + 1) * k := Nat.mul_le_mul_left (R + 1) (by omega)
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨hq, hx, hy⟩
  · rw [diag_blockNode]
    omega
  · rw [diag_blockNode]
    omega

/-- The witness aligns t+1 A-blocks and skips precisely the t intervening C's. -/
theorem witness_walk {R k w t : ℕ} (hR : 2 ≤ R) (ht : t < k) (hw : t ≤ w) :
    Walk R (Strip R k 0 w) origin (endNode R t) ((R : ℤ) + (t : ℤ)) := by
  revert ht hw
  induction t with
  | zero =>
      intro ht hw
      have hp := pair_run R 0 0 R .pair (le_refl R) (Strip R k 0 w)
        (fun q hq => by
          simpa [runNode, blockNode] using
            blockNode_strip (R := R) (k := k) (w := w) (b := 0)
              (by omega) hq (by omega) (if q = 0 then Op.pair else Op.pair))
      simpa [runNode, endNode, blockNode, origin] using hp
  | succ t ih =>
      intro ht hw
      have hprev := ih (by omega : t < k) (by omega : t ≤ w)
      let s : Node := blockNode R (t + 1) 0 .ins
      have hs : advance R (endNode R t) .ins = s := by
        simp [advance, nextBlock, nextPhase, endNode, blockNode, s, Nat.mul_add]
      have hc : weight R (endNode R t) .ins = 1 - (R : ℤ) := by
        simp [weight, endNode, blockNode]
      have hsg : Strip R k 0 w s := by
        exact blockNode_strip ht (by omega) hw .ins
      have hgap : Walk R (Strip R k 0 w) (endNode R t) s (1 - (R : ℤ)) := by
        rw [← hs, ← hc]
        apply Walk.single
        · exact hprev.last
        · rw [hs]
          exact hsg
      have hp := pair_run R (R * (t + 1)) (t + 1) R .ins (le_refl R)
        (Strip R k 0 w) (fun q hq => by
          simpa [runNode, blockNode] using
            blockNode_strip ht hq hw (if q = 0 then Op.ins else Op.pair))
      have hp' : Walk R (Strip R k 0 w) s (endNode R (t + 1)) (R : ℤ) := by
        simpa [runNode, s, endNode, blockNode, show R ≠ 0 by omega] using hp
      have hh := (hprev.trans hgap).trans hp'
      convert hh using 1 <;> push_cast <;> ring

theorem band_attains {R k w : ℕ} (hR : 2 ≤ R) (hk : 1 ≤ k) :
    bestBand R k w ∈ BandScores R k w := by
  let t := min w (k - 1)
  have ht : t < k := by
    have h := min_le_right w (k - 1)
    dsimp [t]
    omega
  have hw : t ≤ w := min_le_left _ _
  refine ⟨0, origin, endNode R t, rfl, ?_⟩
  exact witness_walk hR ht hw

theorem full_attains {R k : ℕ} (hR : 2 ≤ R) (hk : 1 ≤ k) :
    bestFull R k ∈ Scores R k := by
  have h := bandScores_subset R k (k - 1) (band_attains (w := k - 1) hR hk)
  convert h using 1 <;> simp [bestBand, bestFull] <;> omega

end BandLoss
