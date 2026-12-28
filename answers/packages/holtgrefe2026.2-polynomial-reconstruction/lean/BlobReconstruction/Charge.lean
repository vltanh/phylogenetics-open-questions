module

public import BlobReconstruction.Inputs

@[expose] public noncomputable section

open BlobReconstruction Finset

namespace BlobReconstructionProof
theorem atom_count (n e : ℕ) (parts : List (ℕ × ℕ))
    (size : n = (parts.map mass).sum + 2) (tree : e + 1 = parts.length + n)
    (valid : ∀ b ∈ parts, 3 ≤ b.1 ∧ b.2 ≤ 3) :
    e + (parts.map fun b => 1 + (b.1 + 3*b.2 - 3)).sum ≤ 12 * n := by
  have aux (ps : List (ℕ × ℕ)) (ok : ∀ b ∈ ps, 3 ≤ b.1 ∧ b.2 ≤ 3) :
      ps.length ≤ (ps.map mass).sum ∧
      (ps.map fun b => 1 + (b.1 + 3*b.2 - 3)).sum ≤ (ps.map mass).sum + 9 * ps.length := by
    induction ps with
    | nil => simp
    | cons a l ih =>
      obtain ⟨hp, hr⟩ := ok a (List.mem_cons_self ..)
      obtain ⟨hl,hc⟩ := ih (fun b hb => ok b (List.mem_cons_of_mem _ hb))
      simp only [List.length_cons, List.map_cons, List.sum_cons]
      change _ ≤ a.1 - 2 + _ ∧ _ ≤ a.1 - 2 + _ + _
      omega
  obtain ⟨hl, hc⟩ := aux parts valid
  omega

theorem edge_count (leaves inner edges rank : ℕ)
    (degrees : 2 * edges = leaves + 3 * inner)
    (cycles : edges + 1 = leaves + inner + rank) :
    edges = 2 * leaves + 3 * rank - 3 ∧ edges - leaves = leaves + 3 * rank - 3 := by
  omega
theorem update_cost (k : ℕ) (parts : List (ℕ × ℕ)) (rounds bill : ℕ)
    (run : Updates k parts rounds bill) :
    bill ≤ 3 * (parts.map (reserve k)).sum + 3 * (k + 1) * rounds := by
  induction run with
  | finish => simp
  | reorder before after _ _ order _ ih =>
    rw [(order.map (reserve k)).sum_eq]
    exact ih
  | extend old rest new m n positive join same bound _ ih =>
    rw [List.map_cons, List.sum_cons] at ih
    rw [List.map_append, List.sum_append, Nat.mul_succ]
    split
    · rename_i heq
      subst old
      simp only [List.map_singleton, List.sum_singleton] at join ⊢
      have diff : reserve k new =
          reserve k (new.1 - 1, new.2) + (k - new.2) := by
        change mass new * _ = mass _ * _ + _
        rw [join, add_mul, one_mul]
      omega
    · rename_i hne
      have promote := same.resolve_left hne
      have oldres :
          (old.map mass).sum * (k - new.2 + 1) ≤ (old.map (reserve k)).sum := by
        clear join same hne ih
        induction old with
        | nil => simp
        | cons a l ih =>
          simp only [List.map_cons, List.sum_cons, add_mul]
          have hr := promote a (List.mem_cons_self ..)
          have hu : k - new.2 + 1 ≤ k - a.2 := by omega
          exact Nat.add_le_add (Nat.mul_le_mul_left (mass a) hu)
            (ih fun b hb => promote b (List.mem_cons_of_mem _ hb))
      have rem : reserve k new + mass new ≤ (old.map (reserve k)).sum + k + 1 := by
        change mass new * _ + _ ≤ _
        rw [join, add_mul, one_mul]
        rw [mul_add, mul_one] at oldres
        omega
      unfold mass at rem
      omega

end BlobReconstructionProof
