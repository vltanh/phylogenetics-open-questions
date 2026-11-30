import TraceCut.Optimum

namespace TraceCut

theorem immediate_component_graph_empty {n : ℕ} (i : Fin n)
    (c d : Component) : ¬ ComponentArc ImmediatelyBefore i c d := by
  have hi := i.isLt
  cases c <;> cases d <;>
    simp [ComponentArc, extendedComponent, ImmediatelyBefore, row, position] <;> omega

theorem full_order_left_to_anchors {n : ℕ} (i : Fin n) :
    ComponentArc Before i .left .anchors := by
  refine ⟨.left i, by simp [extendedComponent], .anchorLeft,
    by simp [extendedComponent], ?_⟩
  have hi := i.isLt
  simp [Before, row, position]

theorem full_order_anchors_to_left {n : ℕ} (i : Fin n) :
    ComponentArc Before i .anchors .left := by
  refine ⟨.anchorRight, by simp [extendedComponent], .right i,
    by simp [extendedComponent], ?_⟩
  simp [Before, row, position]

theorem cut_left {n : ℕ} (p : Fin n → ℕ) (a b : ℕ) (i : Fin n) :
    frontCut p a b i .left = p i := by
  classical
  have eq_and_le (j : Fin n) : (j = i ∧ i ≤ j) ↔ j = i := by
    constructor
    · exact And.left
    · rintro rfl
      exact ⟨rfl, le_rfl⟩
  simp [frontCut, Cuts, frontColumn, eq_and_le]

theorem cut_right {n : ℕ} (p : Fin n → ℕ) (a b : ℕ) (i : Fin n) :
    frontCut p a b i .right = b := by
  classical
  simp [frontCut, Cuts, frontColumn]

theorem cut_bridge {n : ℕ} (p : Fin n → ℕ) (a b : ℕ) (i : Fin n) :
    frontCut p a b i .bridge = a + b := by
  classical
  simp [frontCut, Cuts, frontColumn]

theorem cut_rightBridge {n : ℕ} (p : Fin n → ℕ) (a b : ℕ) (i : Fin n) :
    frontCut p a b i .rightBridge = a := by
  classical
  simp [frontCut, Cuts, frontColumn]

theorem minimum_column_unique {n : ℕ} (p : Fin n → ℕ) (a b : ℕ)
    (i : Fin n) (ha : p i < a) (hb : p i < b) (c : FrontChoice) :
    MinimumColumn p a b i c ↔ c = .left := by
  constructor
  · intro h
    have hc := h .left
    cases c
    · rfl
    · rw [cut_right, cut_left] at hc
      omega
    · rw [cut_bridge, cut_left] at hc
      omega
    · rw [cut_rightBridge, cut_left] at hc
      omega
  · intro h
    subst c
    intro d
    cases d <;> simp only [cut_left, cut_right, cut_bridge, cut_rightBridge] <;> omega

theorem choose_column_is_minimum {n : ℕ} (p : Fin n → ℕ) (a b : ℕ) (i : Fin n) :
    MinimumColumn p a b i (chooseColumn (p i) a b) := by
  unfold chooseColumn
  split_ifs with h h'
  · intro d
    rcases h with ⟨ha, hb⟩
    cases d <;> simp only [cut_left, cut_right, cut_bridge, cut_rightBridge] <;> omega
  · intro d
    cases d <;> simp only [cut_left, cut_right, cut_bridge, cut_rightBridge] <;> omega
  · intro d
    cases d <;> simp only [cut_left, cut_right, cut_bridge, cut_rightBridge] <;> omega

theorem choose_left_of_small (p a b : ℕ) (ha : p < a) (hb : p < b) :
    chooseColumn p a b = .left := by
  simp [chooseColumn, Nat.le_of_lt ha, Nat.le_of_lt hb]

theorem anchor_minimum_unique (a b : ℕ) (ha : 0 < a) (hb : 0 < b)
    (c : AnchorChoice) : MinimumAnchor a b c ↔ c = .all := by
  constructor
  · intro h
    have hc := h .all
    cases c <;> simp [anchorCut, anchorColumn, Cuts] at hc ⊢ <;> omega
  · intro h
    subst c
    intro d
    simp [anchorCut, anchorColumn, Cuts]

/-- A recursive policy execution, not just an arithmetic score calculation. -/
theorem burn_prefix_all_left (a b : ℕ) (ps : List ℕ)
    (h : ∀ p ∈ ps, p < a ∧ p < b) :
    burnPrefix a b ps = List.replicate ps.length FrontChoice.left := by
  induction ps with
  | nil => simp [burnPrefix]
  | cons p ps ih =>
      have hp := h p (by simp)
      have ht : ∀ q ∈ ps, q < a ∧ q < b := by
        intro q hq
        exact h q (by simp [hq])
      simp [burnPrefix, choose_left_of_small p a b hp.1 hp.2, ih ht,
        List.replicate_succ]

theorem reversed_weights_small {n : ℕ} (p : Fin n → ℕ) (a b : ℕ)
    (h : SmallGoods p a b) : SmallGoods (fun i => p i.rev) b a := by
  intro i
  exact ⟨(h i.rev).2, (h i.rev).1⟩

/-- A per-frontier certificate for the stated policy: literal immediate source
components, the full-order alternative, unique cut decisions and the output score.
The paper spells out the concatenation of these steps and the two spacer steps.
-/
theorem greedy_certificate {n : ℕ} (p : Fin n → ℕ) (a b : ℕ)
    (h : SmallGoods p a b) :
    (∀ (i : Fin n) c d, ¬ ComponentArc ImmediatelyBefore i c d) ∧
    (∀ i : Fin n, ComponentArc Before i .left .anchors ∧ ComponentArc Before i .anchors .left) ∧
    (∀ (i : Fin n) c, MinimumColumn p a b i c ↔ c = .left) ∧
    score p a b (greedyAlignment n) = a + b := by
  refine ⟨?_, ?_, ?_, greedy_score p a b⟩
  · exact immediate_component_graph_empty
  · intro i
    exact ⟨full_order_left_to_anchors i, full_order_anchors_to_left i⟩
  · intro i c
    exact minimum_column_unique p a b i (h i).1 (h i).2 c

theorem unit_goods_small (n : ℕ) : SmallGoods (fun _ : Fin n => 1) 2 2 := by
  intro i
  change 1 < 2 ∧ 1 < 2
  decide

end TraceCut
