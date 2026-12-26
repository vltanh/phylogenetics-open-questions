module

public import MergeFrontier.Model

namespace MergeFrontier

public section

open Finset

theorem signature_recovers_vertex_region {Vertex Port : Type*} [DecidableEq Port]
    (direction : Vertex → Vertex → Port)
    (signature : List (Vertex × Finset Port))
    (a b : Set Vertex)
    (aMatches : ∀ v, v ∈ a ↔ Inside direction signature v)
    (bMatches : ∀ v, v ∈ b ↔ Inside direction signature v) :
    a = b := by
  ext v
  exact (aMatches v).trans (bMatches v).symm

theorem boundary_at_root {Vertex Edge : Type*} [DecidableEq Edge]
    (incident : Vertex → Edge → Prop) (root : Vertex)
    (component : Finset Edge) (present : ∃ e ∈ component, incident root e) :
    Boundary incident root component root := by
  exact ⟨present, Or.inl rfl⟩

theorem boundary_from_adjacent_exterior {Vertex Edge : Type*} [DecidableEq Edge]
    (incident : Vertex → Edge → Prop) (root : Vertex)
    (component : Finset Edge) (v : Vertex) (inside outside : Edge)
    (present : inside ∈ component) (absent : outside ∉ component)
    (i : incident v inside) (o : incident v outside) :
    Boundary incident root component v := by
  exact ⟨⟨inside, present, i⟩, Or.inr ⟨outside, absent, o⟩⟩

theorem binary_height_capacity (tree : Shape) :
    tree.leaves ≤ 2 ^ tree.height := by
  induction tree with
  | leaf => simp [Shape.leaves, Shape.height]
  | merge left right left_bound right_bound =>
    have left_power : 2 ^ left.height ≤ 2 ^ max left.height right.height :=
      Nat.pow_le_pow_right (by decide) (le_max_left _ _)
    have right_power : 2 ^ right.height ≤ 2 ^ max left.height right.height :=
      Nat.pow_le_pow_right (by decide) (le_max_right _ _)
    simp only [Shape.leaves, Shape.height, pow_succ]
    omega

theorem target_under_height_iff {Component : Type*} [DecidableEq Component]
    (edge segments : Component → Bool) (joins : Component → Finset (Component × Component))
    (component : Component) (h k : ℕ) :
    optimum edge segments joins h component ≤ (k : WithTop ℕ) ↔
      ∃ plan : Plan Component, plan.root = component ∧ Legal edge joins plan ∧
        plan.height ≤ h ∧ plan.expensive segments ≤ k := by
  induction h generalizing component k with
  | zero =>
    constructor
    · intro bound
      by_cases single : edge component = true
      · exact ⟨.edge component, rfl, single, le_rfl, Nat.zero_le _⟩
      · simp [optimum, single] at bound
    · rintro ⟨plan, rfl, legal, height, _⟩
      cases plan with
      | edge c =>
        have single : edge c = true := legal
        simp [optimum, Plan.root, single]
      | join c left right =>
        simp [Plan.height] at height
  | succ h ih =>
    constructor
    · intro bound
      by_cases single : edge component = true
      · exact ⟨.edge component, rfl, single, Nat.zero_le _, Nat.zero_le _⟩
      · simp only [optimum, single] at bound
        let cost := fun pair : Component × Component =>
          optimum edge segments joins h pair.1 + optimum edge segments joins h pair.2 +
            (mergePrice segments pair.1 pair.2 : WithTop ℕ)
        change (joins component).inf cost ≤ _ at bound
        have joins_nonempty : (joins component).Nonempty := by
          contrapose! bound
          rw [bound, Finset.inf_empty]
          simp
        obtain ⟨⟨left, right⟩, hjoin, attained⟩ :=
          Finset.exists_mem_eq_inf _ joins_nonempty cost
        have hsum := attained ▸ bound
        change optimum edge segments joins h left + optimum edge segments joins h right +
          (mergePrice segments left right : WithTop ℕ) ≤ (k : WithTop ℕ) at hsum
        have left_finite : optimum edge segments joins h left ≠ ⊤ := by
          intro bad
          simp [bad] at hsum
        have right_finite : optimum edge segments joins h right ≠ ⊤ := by
          intro bad
          simp [bad] at hsum
        obtain ⟨ml, hl⟩ := WithTop.ne_top_iff_exists.mp left_finite
        obtain ⟨mr, hr⟩ := WithTop.ne_top_iff_exists.mp right_finite
        obtain ⟨lplan, lroot, lleg, lheight, lcost⟩ := (ih left ml).mp hl.ge
        obtain ⟨rplan, rroot, rleg, rheight, rcost⟩ := (ih right mr).mp hr.ge
        have total : ml + mr + mergePrice segments left right ≤ k := by
          rw [← hl, ← hr] at hsum
          change ((ml + mr + mergePrice segments left right : ℕ) : WithTop ℕ) ≤
            (k : WithTop ℕ) at hsum
          exact WithTop.coe_le_coe.mp hsum
        refine ⟨.join component lplan rplan, rfl, ?_, ?_, ?_⟩
        · exact ⟨by simpa only [lroot, rroot] using hjoin, lleg, rleg⟩
        · exact Nat.succ_le_succ (max_le lheight rheight)
        · simp only [Plan.expensive, lroot, rroot]
          omega
    · rintro ⟨plan, rfl, legal, height, work⟩
      cases plan with
      | edge c =>
        have single : edge c = true := legal
        simp [optimum, single, Plan.root]
      | join c left right =>
        obtain ⟨hjoin, lleg, rleg⟩ := legal
        change max left.height right.height + 1 ≤ h + 1 at height
        have lheight : left.height ≤ h := by omega
        have rheight : right.height ≤ h := by omega
        change optimum edge segments joins (h + 1) c ≤ (k : WithTop ℕ)
        by_cases single : edge c = true
        · simp [optimum, single]
        · simp only [optimum, single]
          refine (Finset.inf_le hjoin).trans ?_
          have hl := (ih left.root (left.expensive segments)).mpr
            ⟨left, rfl, lleg, lheight, le_rfl⟩
          have hr := (ih right.root (right.expensive segments)).mpr
            ⟨right, rfl, rleg, rheight, le_rfl⟩
          refine (add_le_add_left (add_le_add hl hr)
            (mergePrice segments left.root right.root : WithTop ℕ)).trans ?_
          exact_mod_cast work

theorem optimum_monotone_in_height {Component : Type*} [DecidableEq Component]
    (edge segments : Component → Bool) (joins : Component → Finset (Component × Component))
    (component : Component) (h h' : ℕ) (slack : h ≤ h') :
    optimum edge segments joins h' component ≤ optimum edge segments joins h component := by
  have step (depth : ℕ) : ∀ c, optimum edge segments joins (depth + 1) c ≤
      optimum edge segments joins depth c := by
    induction depth with
    | zero =>
      intro c
      by_cases ordinary : edge c = true <;> simp [optimum, ordinary]
    | succ depth ih =>
      intro c
      by_cases ordinary : edge c = true
      · simp [optimum, ordinary]
      · simp only [optimum, ordinary]
        apply Finset.inf_mono_fun
        intro pair _
        exact add_le_add_left (add_le_add (ih pair.1) (ih pair.2)) _
  exact antitone_nat_of_succ_le
    (f := fun depth => optimum edge segments joins depth component)
    (fun depth => step depth component) slack

theorem cherry_join_has_path_free_side {Edge : Type*} [DecidableEq Edge]
    (a b sharedPath : Finset Edge) (lastEdge : Edge)
    (separate : Disjoint a b)
    (aGoesThroughLast : (a ∩ sharedPath).Nonempty → lastEdge ∈ a)
    (bGoesThroughLast : (b ∩ sharedPath).Nonempty → lastEdge ∈ b) :
    a ∩ sharedPath = ∅ ∨ b ∩ sharedPath = ∅ := by
  by_cases empty : a ∩ sharedPath = ∅
  · exact Or.inl empty
  · right
    by_contra other
    exact (Finset.disjoint_left.mp separate)
      (aGoesThroughLast (Finset.ne_empty_iff_nonempty.mp empty))
      (bGoesThroughLast (Finset.ne_empty_iff_nonempty.mp other))

theorem projected_path_bound (L H branching expensive : ℕ)
    (positive : 1 ≤ L) (suppressed : branching + 1 ≤ H)
    (counted : L - 1 ≤ branching + expensive) :
    L - H ≤ expensive := by
  omega

private theorem shape_within_height (L h : ℕ) (positive : 1 ≤ L)
    (capacity : L ≤ 2 ^ h) : ∃ tree : Shape, tree.leaves = L ∧ tree.height ≤ h := by
  induction h generalizing L with
  | zero =>
    exact ⟨.leaf, by simp [Shape.leaves] at *; omega, by simp [Shape.height]⟩
  | succ h ih =>
    by_cases small : L ≤ 2 ^ h
    · obtain ⟨tree, leaves, height⟩ := ih L positive small
      exact ⟨tree, leaves, by omega⟩
    · have pow_positive : 0 < (2 : ℕ) ^ h := by positivity
      have total : L ≤ 2 ^ h * 2 := by simpa only [pow_succ] using capacity
      have right_positive : 1 ≤ L - 2 ^ h := by omega
      have right_capacity : L - 2 ^ h ≤ 2 ^ h := by omega
      obtain ⟨left, left_leaves, left_height⟩ := ih (2 ^ h) pow_positive le_rfl
      obtain ⟨right, right_leaves, right_height⟩ :=
        ih (L - 2 ^ h) right_positive right_capacity
      refine ⟨.merge left right, ?_, ?_⟩
      · simp only [Shape.leaves, left_leaves, right_leaves]
        omega
      · exact Nat.succ_le_succ (max_le left_height right_height)

theorem rightmost_at_full_depth (L h : ℕ) (minimum : h + 1 ≤ L)
    (capacity : L ≤ 2 ^ h) :
    ∃ tree : Shape, tree.leaves = L ∧ tree.height = h ∧ tree.lastDepth = h := by
  induction h generalizing L with
  | zero =>
    refine ⟨.leaf, ?_, rfl, rfl⟩
    simp only [Shape.leaves]
    simp only [pow_zero] at capacity
    omega
  | succ h ih =>
    let right_count := min (L - 1) (2 ^ h)
    have enough_right : h + 1 ≤ right_count := by
      have hpow : h < 2 ^ h := Nat.lt_two_pow_self
      exact le_min (by omega) (by omega)
    have right_capacity : right_count ≤ 2 ^ h := min_le_right _ _
    have leaves_left : 1 ≤ L - right_count := by
      have hleft : right_count ≤ L - 1 := min_le_left _ _
      omega
    have left_capacity : L - right_count ≤ 2 ^ h := by
      have total : L ≤ 2 ^ h * 2 := by simpa only [pow_succ] using capacity
      dsimp [right_count]
      by_cases smaller : L - 1 ≤ 2 ^ h
      · rw [min_eq_left smaller]
        have pow_positive : 0 < (2 : ℕ) ^ h := by positivity
        omega
      · rw [min_eq_right (by omega)]
        omega
    obtain ⟨left, hleft, left_height⟩ :=
      shape_within_height (L - right_count) h leaves_left left_capacity
    obtain ⟨right, hright, right_height, right_depth⟩ := ih right_count enough_right right_capacity
    refine ⟨.merge left right, ?_, ?_, ?_⟩
    · simp only [Shape.leaves, hleft, hright]
      omega
    · simp [Shape.height, right_height, max_eq_right left_height]
    · simp [Shape.lastDepth, right_depth]

theorem caterpillar_budget_capacity (L H : ℕ)
    (positive : 1 ≤ L) (cap : 1 ≤ H) (fits : 2 * L ≤ 2 ^ H) :
    let h := min (H - 1) (L - 1)
    h + 1 ≤ L ∧ L ≤ 2 ^ h := by
  dsimp
  constructor
  · have := Nat.min_le_right (H - 1) (L - 1)
    omega
  · by_cases shorter : H - 1 ≤ L - 1
    · rw [min_eq_left shorter]
      have hsucc : H = (H - 1) + 1 := by omega
      have hpow : 2 ^ H = 2 ^ (H - 1) * 2 :=
        (congrArg (fun m : ℕ => (2 : ℕ) ^ m) hsucc).trans (pow_succ _ _)
      rw [hpow] at fits
      omega
    · rw [min_eq_right (by omega)]
      have : L - 1 < 2 ^ (L - 1) := Nat.lt_two_pow_self
      omega

theorem caterpillar_attaining_count (L H : ℕ) (positive : 1 ≤ L) (cap : 1 ≤ H) :
    L - 1 - min (H - 1) (L - 1) = L - H := by
  by_cases shorter : H - 1 ≤ L - 1
  · rw [min_eq_left shorter]
    omega
  · rw [min_eq_right (by omega)]
    omega

end

end MergeFrontier
