import BalancedHistory.Upper

namespace BalancedHistory

theorem patchDepth_bound (q t c d : ℕ) (hqd : q ≤ d + c)
    (F : ForestHeap c t (q + 1)) (u : Node (perfect (t + c))) :
    patchDepth q t c F u ≤ d + depth (perfect (t + c)) u := by
  induction c generalizing d with
  | zero =>
      simp only [patchDepth]
      omega
  | succ c ih =>
      rcases u with _ | (u | u)
      · exact Nat.zero_le _
      · have hh := ih (d + 1) (by omega) F.1 u
        change patchDepth q t c F.1 u ≤ d + (depth (perfect (t + c)) u + 1)
        omega
      · have hh := ih (d + 1) (by omega) F.2 u
        change patchDepth q t c F.2 u ≤ d + (depth (perfect (t + c)) u + 1)
        omega

theorem patchDepth_mono (q t c : ℕ) (F : ForestHeap c t (q + 1))
    (u v : Node (perfect (t + c))) (huv : Above (perfect (t + c)) u v) :
    patchDepth q t c F u ≤ patchDepth q t c F v := by
  induction c with
  | zero =>
      have hh := heapLabel_antitone (perfect t) F u v huv
      simp only [patchDepth]
      omega
  | succ c ih =>
      rcases u with _ | (u | u)
      · exact Nat.zero_le _
      · rcases v with _ | (v | v)
        · exact False.elim huv
        · exact ih F.1 u v huv
        · exact False.elim huv
      · rcases v with _ | (v | v)
        · exact False.elim huv
        · exact False.elim huv
        · exact ih F.2 u v huv

theorem patchDepth_injective (q t c : ℕ) : Function.Injective (patchDepth q t c) := by
  induction c with
  | zero =>
      intro F G hFG
      apply heapLabel_injective (perfect t) (q + 1)
      funext u
      have hh := congrFun hFG u
      have hf := heapLabel_lt (perfect t) F u
      have hg := heapLabel_lt (perfect t) G u
      simp only [patchDepth] at hh
      change heapLabel (perfect t) F u = heapLabel (perfect t) G u
      omega
  | succ c ih =>
      intro F G hFG
      apply Prod.ext
      · apply ih
        funext u
        exact congrFun hFG (some (.inl u))
      · apply ih
        funext u
        exact congrFun hFG (some (.inr u))

def forestHistory (c t : ℕ) (F : ForestHeap c t (c + 1)) : History (perfect (t + c)) :=
  historyOfDepth (perfect (t + c)) (patchDepth c t c F)
    (fun u => by simpa using patchDepth_bound c t c 0 (by omega) F u)
    (patchDepth_mono c t c F)

theorem forestHistory_injective (c t : ℕ) : Function.Injective (forestHistory c t) := by
  intro F G hFG
  apply patchDepth_injective c t c
  funext u
  have he := congrArg (fun H : History (perfect (t + c)) =>
    depth (perfect (t + c)) (H.val u)) hFG
  simpa only [forestHistory, depth_historyOfDepth] using he

/-- Independent core labelings are embedded as literal ancestry maps on
the full perfect tree, with the upper events fixed to the root edge. -/
theorem forest_history_embedding (c t : ℕ) :
    Nonempty (ForestHeap c t (c + 1) ↪ History (perfect (t + c))) :=
  ⟨⟨forestHistory c t, forestHistory_injective c t⟩⟩

theorem card_forestHeap (c t K : ℕ) :
    Fintype.card (ForestHeap c t K) = heapCount (perfect t) K ^ (2 ^ c) := by
  induction c with
  | zero => simp [ForestHeap, heapCount]
  | succ c ih =>
      change Fintype.card (ForestHeap c t K × ForestHeap c t K) = _
      rw [Fintype.card_prod, ih]
      simp [pow_succ, pow_mul, pow_two]

theorem forest_heap_le_history (c t : ℕ) :
    heapCount (perfect t) (c + 1) ^ (2 ^ c) ≤ historyCount (perfect (t + c)) := by
  obtain ⟨e⟩ := forest_history_embedding c t
  simpa only [card_forestHeap, historyCount] using Fintype.card_le_of_injective e e.injective

end BalancedHistory
