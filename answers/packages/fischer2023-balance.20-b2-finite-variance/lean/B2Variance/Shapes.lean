module

public import B2Variance.FiniteSums

@[expose] public section

namespace B2Variance

theorem mem_shapes_nodes (n : ℕ) (t : Tree) (h : t ∈ shapes n) : nodes t = n := by
  induction n using Nat.strong_induction_on generalizing t with
  | ind n ih =>
    cases n with
    | zero =>
      simp only [shapes, List.mem_singleton] at h
      subst t
      rfl
    | succ n =>
      rw [shapes] at h
      rcases List.mem_flatMap.mp h with ⟨i, _, hi⟩
      rcases List.mem_map.mp hi with ⟨⟨a, b⟩, hab, rfl⟩
      rcases List.mem_product.mp hab with ⟨ha, hb⟩
      have hia := ih i.val i.isLt a ha
      have hib := ih (n - i.val) (by omega) b hb
      simp only [nodes, hia, hib]
      omega

theorem self_mem_shapes (t : Tree) : t ∈ shapes (nodes t) := by
  induction t with
  | leaf => simp [nodes, shapes]
  | fork a b ha hb =>
    simp only [nodes]
    rw [shapes]
    apply List.mem_flatMap.mpr
    refine ⟨⟨nodes a, by omega⟩, by simp, ?_⟩
    apply List.mem_map.mpr
    refine ⟨(a, b), ?_, rfl⟩
    apply List.mem_product.mpr
    simpa using And.intro ha hb

theorem mem_shapes (n : ℕ) (t : Tree) : t ∈ shapes n ↔ nodes t = n := by
  constructor
  · exact mem_shapes_nodes n t
  · intro h; rw [← h]; exact self_mem_shapes t

theorem shapes_nodup (n : ℕ) : (shapes n).Nodup := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simp [shapes]
    | succ n =>
      rw [shapes]
      apply List.nodup_flatMap.mpr
      constructor
      · intro i _
        apply List.Nodup.map
        · intro p q h
          cases p with
          | mk a b => cases q with
            | mk c d => cases h; rfl
        · exact (ih i.val i.isLt).product (ih (n - i.val) (by omega))
      · apply (List.nodup_finRange (n + 1)).imp
        intro i j hij
        apply List.disjoint_left.mpr
        intro t hi hj
        rcases List.mem_map.mp hi with ⟨⟨a, b⟩, hab, ht⟩
        rcases List.mem_map.mp hj with ⟨⟨c, d⟩, hcd, hu⟩
        have hac : a = c := by
          have he : Tree.fork a b = Tree.fork c d := ht.trans hu.symm
          cases he
          rfl
        have hai := mem_shapes_nodes i.val a (List.mem_product.mp hab).1
        have hcj := mem_shapes_nodes j.val c (List.mem_product.mp hcd).1
        apply hij
        apply Fin.ext
        simpa only [hac, hcj] using hai.symm

theorem treeTotal_fork (n : ℕ) (f : Tree → ℚ) :
    treeTotal (n + 1) f = ∑ i : Fin (n + 1),
      total (shapes i.val) (fun a =>
        total (shapes (n - i.val)) (fun b => f (.fork a b))) := by
  simp only [treeTotal, shapes, total_flatMap, total_map, total_product, total_finRange]

theorem count_eq_catalan (n : ℕ) : treeTotal n (fun _ => 1) = (catalan n : ℚ) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => norm_num [treeTotal, shapes, total]
    | succ n =>
      rw [treeTotal_fork, catalan_succ]
      push_cast
      apply Finset.sum_congr rfl
      intro i _
      have hi := ih i.val i.isLt
      have hj := ih (n - i.val) (by omega)
      simp only [total_const, mul_one, treeTotal] at hi hj ⊢
      rw [hi, hj]

theorem shapes_length (n : ℕ) : (shapes n).length = catalan n := by
  have h := count_eq_catalan n
  simpa only [treeTotal, total_const, mul_one, Nat.cast_inj] using h

theorem catalan_ne_zero (n : ℕ) : (catalan n : ℚ) ≠ 0 := by
  have h := succ_mul_catalan_eq_centralBinom n
  have hn : catalan n ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at h
    exact Nat.centralBinom_ne_zero n h.symm
  exact_mod_cast hn

theorem catalan_ratio (n : ℕ) :
    (catalan (n + 1) : ℚ) = 2 * (2 * n + 1 : ℚ) * (catalan n : ℚ) / (n + 2) := by
  have h₁ := succ_mul_catalan_eq_centralBinom n
  have h₂ := succ_mul_catalan_eq_centralBinom (n + 1)
  have h₃ := Nat.succ_mul_centralBinom_succ n
  rw [← h₁, ← h₂] at h₃
  have hn : (n + 2) * catalan (n + 1) = 2 * (2 * n + 1) * catalan n := by
    apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < n + 1)
    nlinarith [h₃]
  have hq : (n + 2 : ℚ) * (catalan (n + 1) : ℚ) =
      2 * (2 * n + 1 : ℚ) * (catalan n : ℚ) := by exact_mod_cast hn
  have hden : (n + 2 : ℚ) ≠ 0 := by positivity
  apply (eq_div_iff hden).mpr
  simpa only [mul_comm] using hq

/-- Root split probabilities of the uniform plane law are the PDA Catalan kernel. -/
theorem uniform_root_split (n : ℕ) (f : Tree → ℚ) :
    uniform (n + 1) f = ∑ i : Fin (n + 1),
      ((catalan i.val : ℚ) * catalan (n - i.val) / catalan (n + 1)) *
        uniform i.val (fun a => uniform (n - i.val) (fun b => f (.fork a b))) := by
  unfold uniform
  rw [treeTotal_fork, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  simp only [treeTotal, total_div]
  have h₁ := catalan_ne_zero i.val
  have h₂ := catalan_ne_zero (n - i.val)
  have h₃ := catalan_ne_zero (n + 1)
  field_simp

end B2Variance
