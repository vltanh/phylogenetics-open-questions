import YoungMixtures.Affine

noncomputable section
open scoped BigOperators Classical

namespace YoungMixtures

section InvariantAlgebra
variable {B K : Type} [Fintype B] [CommSemiring K]

theorem matrixInvariant_transpose (G : Subgroup (Equiv.Perm B))
    (M : Matrix B B K) (hM : MatrixInvariant G M) : MatrixInvariant G M.transpose := by
  intro g hg a b
  exact hM g hg b a

theorem matrixInvariant_mul (G : Subgroup (Equiv.Perm B))
    (M N : Matrix B B K) (hM : MatrixInvariant G M) (hN : MatrixInvariant G N) :
    MatrixInvariant G (M * N) := by
  intro g hg a b
  simp only [Matrix.mul_apply]
  calc
    _ = ∑ s, M (g a) (g s) * N (g s) (g b) := (Equiv.sum_comp g _).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro s hs
      rw [hM g hg a s,hN g hg s b]

end InvariantAlgebra

namespace Tree

/-- Properness rules out zero-leaf subtrees. -/
theorem proper_leaves_pos (T : Tree) (hT : T.Proper) : 0 < Fintype.card T.Leaves := by
  have h := T.proper_edge_bound hT
  omega

private theorem card_leaf : Fintype.card Tree.leaf.Leaves = 1 := by
  let e : Tree.leaf.Leaves ≃ Unit := Equiv.refl Unit
  exact (Fintype.card_congr e).trans Fintype.card_unique

private theorem card_node {J : Type} (fin : Fintype J) (children : J → Tree) :
    Fintype.card (Tree.node J fin children).Leaves =
      @Finset.sum J ℕ _ (@Finset.univ J fin) (fun j => Fintype.card (children j).Leaves) := by
  letI := fin
  let e : (Tree.node J fin children).Leaves ≃ Sigma (fun j => (children j).Leaves) :=
    Equiv.refl _
  exact (Fintype.card_congr e).trans Fintype.card_sigma


theorem node_child_card_bound {J : Type} [Fintype J] (children : J → Tree)
    (hchildren : ∀ j, (children j).Proper) (j : J) :
    Fintype.card (children j).Leaves + Fintype.card J ≤
      Fintype.card (Tree.node J inferInstance children).Leaves + 1 := by
  have hh : ∑ i ∈ (Finset.univ.erase j), (1 : ℕ) ≤
      ∑ i ∈ (Finset.univ.erase j), Fintype.card (children i).Leaves :=
    Finset.sum_le_sum (fun i hi => Nat.succ_le_of_lt ((children i).proper_leaves_pos (hchildren i)))
  have hj := Finset.sum_erase_add (Finset.univ : Finset J)
    (fun i => Fintype.card (children i).Leaves) (Finset.mem_univ j)
  simp only [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ j),
    Finset.card_univ, smul_eq_mul, mul_one] at hh
  rw [card_node]
  omega

theorem proper_one_leaf (T : Tree) (hT : T.Proper) (hcard : Fintype.card T.Leaves = 1) :
    T = .leaf := by
  cases T with
  | leaf => rfl
  | node J fin children =>
      letI := fin
      letI := hT.1
      have hJ : 2 ≤ Fintype.card J := Fintype.one_lt_card_iff_nontrivial.mpr inferInstance
      let j : J := Classical.choice inferInstance
      have h := node_child_card_bound children hT.2 j
      have hp := (children j).proper_leaves_pos (hT.2 j)
      rw [card_node] at h hcard
      omega

section Semiring
variable {B K : Type} [Fintype B] [CommSemiring K]

theorem conditional_one_leaf (T : Tree) (hT : T.Proper)
    (hcard : Fintype.card T.Leaves = 1) (θ : T.Params B K)
    (b : B) (x : T.Leaves → B) (l : T.Leaves) :
    T.conditional θ b x = if b = x l then 1 else 0 := by
  have h := T.proper_one_leaf hT hcard
  subst T
  cases l
  rfl

theorem singleton_child_message (T : Tree) (hT : T.Proper)
    (hcard : Fintype.card T.Leaves = 1) (θ : T.Params B K)
    (M : Matrix B B K) (b : B) (x : T.Leaves → B) (l : T.Leaves) :
    (∑ s, M b s * T.conditional θ s x) = M b (x l) := by
  simp_rw [conditional_one_leaf T hT hcard θ _ x l]
  simp [mul_ite]

/-- When all children are single leaves, the literal conditional sum is a star product. -/
theorem singleton_children_conditional {J : Type} [Fintype J] (children : J → Tree)
    (hchildren : ∀ j, (children j).Proper)
    (hone : ∀ j, Fintype.card (children j).Leaves = 1)
    (θ : (Tree.node J inferInstance children).Params B K) (b : B)
    (x : (Tree.node J inferInstance children).Leaves → B) :
    (Tree.node J inferInstance children).conditional θ b x =
      ∏ l : (Tree.node J inferInstance children).Leaves, (θ l.1).1 b (x l) := by
  change (∏ j, ∑ s, (θ j).1 b s * (children j).conditional (θ j).2 s
    (fun l => x ⟨j,l⟩)) = ∏ l : Sigma (fun j => (children j).Leaves), _
  rw [Fintype.prod_sigma]
  apply Finset.prod_congr rfl
  intro j hj
  letI : Nonempty (children j).Leaves := Fintype.card_pos_iff.mp
    ((children j).proper_leaves_pos (hchildren j))
  letI : Subsingleton (children j).Leaves :=
    Fintype.card_le_one_iff_subsingleton.mp (le_of_eq (hone j))
  let l : (children j).Leaves := Classical.choice inferInstance
  rw [singleton_child_message _ (hchildren j) (hone j) _ _ _ _ l,
    Fintype.prod_subsingleton _ l]

theorem conditional_two_or_fewer (G : Subgroup (Equiv.Perm B))
    (T : Tree) (hT : T.Proper) (hcard : Fintype.card T.Leaves ≤ 2)
    (θ : T.Params B K) (hθ : T.InvariantParams G θ) :
    ∃ A : T.Leaves → Matrix B B K,
      (∀ l, MatrixInvariant G (A l)) ∧
      ∀ b x, T.conditional θ b x = ∏ l, A l b (x l) := by
  cases T with
  | leaf =>
      refine ⟨fun _ b s => if b = s then 1 else 0,?_,?_⟩
      · intro l g hg b s; simp
      · intro b x
        letI : Subsingleton Tree.leaf.Leaves :=
          Fintype.card_le_one_iff_subsingleton.mp (le_of_eq card_leaf)
        rw [Fintype.prod_subsingleton _ (show Tree.leaf.Leaves from ())]
        rfl
  | node J fin children =>
      letI := fin
      letI := hT.1
      have hJ : 2 ≤ Fintype.card J := Fintype.one_lt_card_iff_nontrivial.mpr inferInstance
      have hone : ∀ j, Fintype.card (children j).Leaves = 1 := by
        intro j
        have h := node_child_card_bound children hT.2 j
        have hp := (children j).proper_leaves_pos (hT.2 j)
        rw [card_node] at h hcard
        omega
      refine ⟨fun l => (θ l.1).1,fun l => (hθ l.1).1,?_⟩
      intro b x
      exact singleton_children_conditional children hT.2 hone θ b x

/-- A binary root with one singleton branch and one two-leaf branch reroots
literally by the equivariant matrix product CᵀD. -/
theorem binary_root_star (G : Subgroup (Equiv.Perm B))
    {J : Type} [Fintype J] (children : J → Tree)
    (a b : J) (hab : a ≠ b) (hcover : ∀ j, j = a ∨ j = b)
    (hchildren : ∀ j, (children j).Proper)
    (ha : Fintype.card (children a).Leaves = 1)
    (hb : Fintype.card (children b).Leaves ≤ 2)
    (θ : (Tree.node J inferInstance children).Params B K)
    (hθ : (Tree.node J inferInstance children).InvariantParams G θ) (c : K) :
    ∃ A : (Tree.node J inferInstance children).Leaves → Matrix B B K,
      (∀ l, MatrixInvariant G (A l)) ∧
      ∀ x, (Tree.node J inferInstance children).distribution (Equiv.refl _) (fun _ => c) θ x =
        ∑ s, c * ∏ l, A l s (x l) := by
  obtain ⟨N,hN,hNval⟩ := conditional_two_or_fewer G (children b) (hchildren b) hb
    (θ b).2 (hθ b).2
  let Q : Matrix B B K := (θ b).1.transpose * (θ a).1
  have hQ : MatrixInvariant G Q := matrixInvariant_mul G _ _
    (matrixInvariant_transpose G _ (hθ b).1) (hθ a).1
  let A : (Tree.node J inferInstance children).Leaves → Matrix B B K := fun l =>
    if h : l.1 = b then N (h ▸ l.2) else Q
  refine ⟨A,?_,?_⟩
  · intro l
    dsimp [A]
    split_ifs with h
    · exact hN _
    · exact hQ
  · intro x
    letI : Nonempty (children a).Leaves := Fintype.card_pos_iff.mp
      ((children a).proper_leaves_pos (hchildren a))
    letI : Subsingleton (children a).Leaves :=
      Fintype.card_le_one_iff_subsingleton.mp (le_of_eq ha)
    let l₀ : (children a).Leaves := Classical.choice inferInstance
    have hprod (s : B) : (∏ l, A l s (x l)) =
        Q s (x ⟨a,l₀⟩) * ∏ l : (children b).Leaves, N l s (x ⟨b,l⟩) := by
      change (∏ l : Sigma (fun j => (children j).Leaves), _) = _
      rw [Fintype.prod_sigma, Fintype.prod_eq_mul a b hab]
      · simp only [A, dif_neg hab, dif_pos rfl]
        rw [Fintype.prod_subsingleton _ l₀]
      · intro j hj
        rcases hcover j with rfl | rfl
        · exact (hj.1 rfl).elim
        · exact (hj.2 rfl).elim
    have hcond (r : B) : (Tree.node J inferInstance children).conditional θ r x =
        (θ a).1 r (x ⟨a,l₀⟩) *
          ∑ s, (θ b).1 r s * ∏ l : (children b).Leaves, N l s (x ⟨b,l⟩) := by
      change (∏ j, ∑ s, (θ j).1 r s *
        (children j).conditional (θ j).2 s (fun l => x ⟨j,l⟩)) = _
      rw [Fintype.prod_eq_mul a b hab]
      · rw [singleton_child_message _ (hchildren a) ha _ _ _ _ l₀]
        simp_rw [hNval]
      · intro j hj
        rcases hcover j with rfl | rfl
        · exact (hj.1 rfl).elim
        · exact (hj.2 rfl).elim
    change (∑ r, c * (Tree.node J inferInstance children).conditional θ r x) = _
    simp_rw [hcond,hprod]
    simp only [Q,Matrix.mul_apply,Matrix.transpose_apply]
    simp_rw [Finset.mul_sum,Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro s hs
    conv_rhs => rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r hr
    ring

/-- Every proper three-leaf tree, with constant root, is an actual orbital star. -/
theorem three_leaf_star (G : Subgroup (Equiv.Perm B)) (T : Tree)
    (hT : T.Proper) (hcard : Fintype.card T.Leaves = 3)
    (θ : T.Params B K) (hθ : T.InvariantParams G θ) (c : K) :
    ∃ A : T.Leaves → Matrix B B K,
      (∀ l, MatrixInvariant G (A l)) ∧
      ∀ x, T.distribution (Equiv.refl _) (fun _ => c) θ x = ∑ s, c * ∏ l, A l s (x l) := by
  cases T with
  | leaf => rw [card_leaf] at hcard; omega
  | node J fin children =>
      letI := fin
      letI := hT.1
      have hJ : 2 ≤ Fintype.card J := Fintype.one_lt_card_iff_nontrivial.mpr inferInstance
      by_cases hthree : 3 ≤ Fintype.card J
      · have hone : ∀ j, Fintype.card (children j).Leaves = 1 := by
          intro j
          have h := node_child_card_bound children hT.2 j
          have hp := (children j).proper_leaves_pos (hT.2 j)
          rw [card_node] at h hcard
          omega
        refine ⟨fun l => (θ l.1).1,fun l => (hθ l.1).1,?_⟩
        intro x
        change (∑ s, c * (Tree.node J fin children).conditional θ s x) = _
        apply Finset.sum_congr rfl
        intro s hs
        exact congrArg (fun v => c * v) (singleton_children_conditional children hT.2 hone θ s x)
      · have hj2 : (Finset.univ : Finset J).card = 2 := by
          simp only [Finset.card_univ]; omega
        obtain ⟨a,b,hab,huniv⟩ := Finset.card_eq_two.mp hj2
        have hcover : ∀ j, j = a ∨ j = b := by
          intro j
          have hj := Finset.mem_univ j
          rw [huniv] at hj
          simpa only [Finset.mem_insert,Finset.mem_singleton] using hj
        have ha0 := (children a).proper_leaves_pos (hT.2 a)
        have hb0 := (children b).proper_leaves_pos (hT.2 b)
        have habsum : Fintype.card (children a).Leaves + Fintype.card (children b).Leaves = 3 := by
          rw [card_node] at hcard
          simpa only [huniv,Finset.sum_insert,Finset.sum_singleton,Finset.mem_singleton,
            hab,not_false_eq_true] using hcard
        by_cases ha : Fintype.card (children a).Leaves = 1
        · exact binary_root_star G children a b hab hcover hT.2 ha (by omega) θ hθ c
        · exact binary_root_star G children b a hab.symm
            (fun j => (hcover j).symm) hT.2 (by omega) (by omega) θ hθ c

end Semiring
end Tree
end YoungMixtures
