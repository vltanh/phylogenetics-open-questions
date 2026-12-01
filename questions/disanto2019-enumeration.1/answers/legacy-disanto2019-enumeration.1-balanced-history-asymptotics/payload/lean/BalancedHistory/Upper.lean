import BalancedHistory.Heaps
import BalancedHistory.Depth

namespace BalancedHistory
open Finset

/-- Assemble the recursive heap from its concrete bounded labels. -/
def heapOfLabel : (t : Tree) → (K : ℕ) → (f : Node t → ℕ) →
    (∀ u, f u < K) →
    (∀ u v, Above t u v → f v ≤ f u) → Heap t K
  | .leaf, _, _, _, _ => PUnit.unit
  | .fork l r, K, f, hb, hm =>
      ⟨⟨f none, hb none⟩,
       heapOfLabel l (f none + 1) (fun u => f (some (.inl u)))
        (fun u => Nat.lt_succ_of_le (hm none (some (.inl u)) trivial))
        (fun u v huv => hm (some (.inl u)) (some (.inl v)) huv),
       heapOfLabel r (f none + 1) (fun u => f (some (.inr u)))
        (fun u => Nat.lt_succ_of_le (hm none (some (.inr u)) trivial))
        (fun u v huv => hm (some (.inr u)) (some (.inr v)) huv)⟩

theorem heapLabel_heapOfLabel (t : Tree) (K : ℕ) (f : Node t → ℕ)
    (hb : ∀ u, f u < K) (hm : ∀ u v, Above t u v → f v ≤ f u) (u : Node t) :
    heapLabel t (heapOfLabel t K f hb hm) u = f u := by
  induction t generalizing K with
  | leaf => exact PEmpty.elim u
  | fork l r ihl ihr =>
      rcases u with _ | (u | u)
      · rfl
      · exact ihl _ _ _ _ u
      · exact ihr _ _ _ _ u

def historyHeap (h : ℕ) (F : History (perfect h)) : Heap (perfect h) h :=
  heapOfLabel (perfect h) h (fun u => h - 1 - depth (perfect h) (F.val u))
    (fun u => by have hd := perfect_depth_lt h (F.val u); omega)
    (fun u v huv => by
      have hd := depth_le_of_above (perfect h) (F.val u) (F.val v) (F.property.2 u v huv)
      omega)

theorem historyHeap_injective (h : ℕ) : Function.Injective (historyHeap h) := by
  intro F G hFG
  apply Subtype.ext
  funext u
  have hl := congrArg (fun w => heapLabel (perfect h) w u) hFG
  simp only [historyHeap, heapLabel_heapOfLabel] at hl
  have hf := perfect_depth_lt h (F.val u)
  have hg := perfect_depth_lt h (G.val u)
  exact eq_of_above_of_depth_eq (perfect h) u (F.val u) (G.val u)
    (F.property.1 u) (G.property.1 u) (by omega)

theorem history_le_heap (h : ℕ) : historyCount (perfect h) ≤ heapCount (perfect h) h :=
  Fintype.card_le_of_injective (historyHeap h) (historyHeap_injective h)

theorem heapCount_mono (t : Tree) : Monotone (heapCount t) := by
  intro a b hab
  cases t with
  | leaf => simp [heapCount_leaf]
  | fork l r =>
      rw [heapCount_fork, heapCount_fork]
      exact sum_le_sum_of_subset_of_nonneg (range_mono hab)
        (fun _ _ _ => Nat.zero_le _)

theorem heap_fork_upper (t : Tree) (K : ℕ) :
    heapCount (.fork t t) K ≤ K * (heapCount t K) ^ 2 := by
  rw [heapCount_fork]
  calc
    _ ≤ ∑ _j ∈ range K, (heapCount t K) ^ 2 := by
      apply sum_le_sum
      intro j hj
      have hh := heapCount_mono t (show j + 1 ≤ K by have := mem_range.mp hj; omega)
      simpa [pow_two] using Nat.mul_le_mul hh hh
    _ = _ := by simp

/-- Cut off c levels and discard the constraints joining the bottom heaps.
This is an upper bound on all bounded heaps, hence also on histories. -/
theorem heap_cut_upper (c t K : ℕ) :
    heapCount (perfect (t + c)) K ≤
      K ^ nodes (perfect c) * (heapCount (perfect t) K) ^ leaves (perfect c) := by
  induction c with
  | zero => simp [perfect, nodes, leaves]
  | succ c ih =>
      have hs := heap_fork_upper (perfect (t + c)) K
      calc
        heapCount (perfect (t + (c + 1))) K ≤
            K * (heapCount (perfect (t + c)) K) ^ 2 := hs
        _ ≤ K * (K ^ nodes (perfect c) *
            (heapCount (perfect t) K) ^ leaves (perfect c)) ^ 2 :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ih 2)
        _ = _ := by
          simp only [perfect, nodes, leaves, pow_add, pow_one, pow_two]
          ring

theorem pow_step_lower (a p : ℕ) :
    a ^ (p + 1) + (p + 1) * a ^ p ≤ (a + 1) ^ (p + 1) := by
  have hid := geom_sum₂_mul_add (1 : ℕ) a (p + 1)
  have hs : (p + 1) * a ^ p ≤
      ∑ i ∈ range (p + 1), (1 + a) ^ i * a ^ (p + 1 - 1 - i) := by
    calc
      _ = ∑ _i ∈ range (p + 1), a ^ p := by simp
      _ ≤ _ := by
        apply sum_le_sum
        intro i hi
        have hip : i ≤ p := Nat.le_of_lt_succ (mem_range.mp hi)
        have he : i + (p - i) = p := by omega
        calc
          a ^ p = a ^ i * a ^ (p - i) := by rw [← pow_add, he]
          _ ≤ (1 + a) ^ i * a ^ (p - i) :=
            Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) i)
          _ = _ := by congr 2 <;> omega
  have hid' : (∑ i ∈ range (p + 1), (1 + a) ^ i * a ^ (p + 1 - 1 - i)) +
      a ^ (p + 1) = (a + 1) ^ (p + 1) := by simpa [add_comm] using hid
  rw [← hid']
  simpa [add_comm] using Nat.add_le_add_right hs (a ^ (p + 1))

theorem power_sum_upper (K s p : ℕ) :
    (p + 1) * ∑ j ∈ range K, (j + s) ^ p ≤ (K + s) ^ (p + 1) := by
  induction K with
  | zero => simp
  | succ K ih =>
      rw [sum_range_succ, mul_add]
      exact (Nat.add_le_add_right ih _).trans (by
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using pow_step_lower (K + s) p)

/-- A height-sensitive upper partner to the hook lower bound. -/
theorem perfect_hook_heap_upper (t K : ℕ) :
    hook (perfect t) * heapCount (perfect t) K ≤ (K + t) ^ nodes (perfect t) := by
  induction t generalizing K with
  | zero => simp [perfect, hook, nodes, heapCount_leaf]
  | succ t ih =>
      let m := nodes (perfect t)
      have hterm : ∀ j ∈ range K,
          (hook (perfect t) * heapCount (perfect t) (j + 1)) ^ 2 ≤
            (j + (t + 1)) ^ (m + m) := by
        intro j _
        have hj := Nat.pow_le_pow_left (ih (j + 1)) 2
        simpa [m, pow_two, pow_add, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hj
      have hsum : (∑ j ∈ range K,
          (hook (perfect t) * heapCount (perfect t) (j + 1)) ^ 2) =
          hook (perfect t) ^ 2 * ∑ j ∈ range K,
            heapCount (perfect t) (j + 1) * heapCount (perfect t) (j + 1) := by
        rw [mul_sum]
        apply sum_congr rfl
        intro j _
        ring
      calc
        hook (perfect (t + 1)) * heapCount (perfect (t + 1)) K =
            (m + m + 1) * ∑ j ∈ range K,
              (hook (perfect t) * heapCount (perfect t) (j + 1)) ^ 2 := by
          rw [hsum, perfect, heapCount_fork]
          simp only [hook, m, pow_two]
          ring
        _ ≤ (m + m + 1) * ∑ j ∈ range K, (j + (t + 1)) ^ (m + m) :=
          Nat.mul_le_mul_left _ (sum_le_sum hterm)
        _ ≤ (K + (t + 1)) ^ (m + m + 1) := power_sum_upper K (t + 1) (m + m)
        _ = _ := rfl

end BalancedHistory
