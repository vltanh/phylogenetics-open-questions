module

public import ContinuousLikelihood.Depth

@[expose] public noncomputable section

namespace ContinuousLikelihood

private theorem closePair_symm {n r : ℕ} {p : Law (Pattern n r)} {s : ℝ}
    {w : Fin n → ℝ} {i j : Fin n} (h : closePair p s w i j) :
    closePair p s w j i := by
  obtain ⟨x, y, hx, hy, hi, hj, hix, hjy, hmag⟩ := h
  refine ⟨y, x, hy, hx, hj, hi, hjy, hix, ?_⟩
  have ht : joint p j i = (joint p i j).transpose := by
    ext a b
    simp only [Matrix.transpose_apply, joint, and_comm]
  unfold mag at hmag ⊢
  rw [ht, Matrix.det_transpose, hmag, mul_comm]

private theorem linked_parent {n r : ℕ} {p : Law (Pattern n r)} {s l : ℝ}
    {A : Side n} {a w : Fin n → ℝ} (hl : 0 < l)
    (child : linked A (closePair p s a))
    (edge : ∀ i ∈ A, l * a i ≤ w i ∧ w i ≤ a i) :
    linked A (closePair p s w) := by
  intro D hmeet hcut
  obtain ⟨i, hi, j, hj, hiD, hjD, x, y, hx, hy, hai, haj, hix, hjy, hmag⟩ :=
    child D hmeet hcut
  obtain ⟨hli, hui⟩ := edge i hi
  obtain ⟨hlj, huj⟩ := edge j hj
  exact ⟨i, hi, j, hj, hiD, hjD, x, y, hx, hy, (mul_nonneg hl.le hai).trans hli,
    (mul_nonneg hl.le haj).trans hlj, hui.trans hix, huj.trans hjy, hmag⟩

private theorem linked_union {n : ℕ} {A B : Side n} {E : Link n}
    (left : linked A E) (right : linked B E) {i j : Fin n}
    (hi : i ∈ A) (hj : j ∈ B) (hij : E i j) (hji : E j i) :
    linked (A ∪ B) E := by
  intro D hmeet hcut
  by_cases cutA : (A ∩ D).Nonempty ∧ ¬ A ⊆ D
  · obtain ⟨x, hx, y, hy, hxy⟩ := left D cutA.1 cutA.2
    exact ⟨x, Or.inl hx, y, Or.inl hy, hxy⟩
  by_cases cutB : (B ∩ D).Nonempty ∧ ¬ B ⊆ D
  · obtain ⟨x, hx, y, hy, hxy⟩ := right D cutB.1 cutB.2
    exact ⟨x, Or.inr hx, y, Or.inr hy, hxy⟩
  have allA (h : (A ∩ D).Nonempty) : A ⊆ D := not_not.mp fun hn => cutA ⟨h, hn⟩
  have allB (h : (B ∩ D).Nonempty) : B ⊆ D := not_not.mp fun hn => cutB ⟨h, hn⟩
  obtain ⟨z, hz, hzD⟩ := hmeet
  rcases hz with hz | hz
  · have hAD := allA ⟨z, hz, hzD⟩
    refine ⟨i, Or.inl hi, j, Or.inr hj, hAD hi, ?_, hij⟩
    exact fun hjD => hcut (Set.union_subset hAD (allB ⟨j, hj, hjD⟩))
  · have hBD := allB ⟨z, hz, hzD⟩
    refine ⟨j, Or.inr hj, i, Or.inl hi, hBD hj, ?_, hji⟩
    exact fun hiD => hcut (Set.union_subset (allA ⟨i, hi, hiD⟩) hBD)

/-- Sibling representatives connect a whole side by links with short arms.  Paper `lem:arms`. -/
theorem clade_links {n r : ℕ} (p : Law (Pattern n r)) (v l : ℝ)
    (A : Side n) (w : Fin n → ℝ) (hc : Clade p v l A w)
    (hv : 0 < v) (hl : 0 < l) (h1 : l ≤ 1) (d : ℕ) (hd : n < 2 ^ (d + 1)) :
    linked A (closePair p (v * l ^ (d + 1)) w) := by
  induction hc with
  | leaf i w _ =>
    intro D hmeet hcut
    obtain ⟨x, hxi, hxD⟩ := hmeet
    have heq := Set.mem_singleton_iff.mp hxi
    exact (hcut (Set.singleton_subset_iff.mpr (heq ▸ hxD))).elim
  | @join A B a b w left right _ edgeA edgeB fork ihA ihB =>
    have choose (C : Side n) (c : Fin n → ℝ) (child : Clade p v l C c)
        (edge : ∀ i ∈ C, l * c i ≤ w i ∧ w i ≤ c i) :
        ∃ i ∈ C, v * l ^ (d + 1) ≤ w i := by
      have size : C.ncard ≤ n := by simpa [Nat.card_eq_fintype_card] using C.ncard_le_card
      obtain ⟨i, hi, hci⟩ := representative p v l C c child hv hl h1 d (size.trans_lt hd)
      refine ⟨i, hi, ?_⟩
      calc
        _ = l * (v * l ^ d) := by rw [pow_succ]; ring
        _ ≤ l * c i := mul_le_mul_of_nonneg_left hci hl.le
        _ ≤ w i := (edge i hi).1
    obtain ⟨i, hi, hwi⟩ := choose A a left edgeA
    obtain ⟨j, hj, hwj⟩ := choose B b right edgeB
    have hs := mul_nonneg hv.le (pow_nonneg hl.le (d + 1))
    have hij : closePair p (v * l ^ (d + 1)) w i j :=
      ⟨w i, w j, hwi, hwj, hs.trans hwi, hs.trans hwj, le_rfl, le_rfl, fork i hi j hj⟩
    exact linked_union (linked_parent hl ihA edgeA) (linked_parent hl ihB edgeB)
      hi hj hij (closePair_symm hij)

end ContinuousLikelihood
