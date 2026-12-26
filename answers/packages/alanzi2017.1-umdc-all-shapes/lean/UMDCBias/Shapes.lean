import UMDCBias.Defs

/-! Pendant-clade quotients of arbitrary finite binary shapes. -/
namespace UMDCBias

theorem shape_tips_pos (s : Shape) : 0 < s.tips := by
  induction s with
  | leaf u => simp [Tree.tips]
  | node l r ihl ihr =>
      change 0 < l.tips + r.tips
      omega

/-- A binary shape of height at most k has at most 2^k tips. -/
theorem shape_tips_le_power (s : Shape) (k : ℕ) (h : s.height ≤ k) :
    s.tips ≤ 2 ^ k := by
  induction k generalizing s with
  | zero =>
      cases s with
      | leaf u => simp [Tree.tips]
      | node l r =>
          change 1 + max l.height r.height ≤ 0 at h
          omega
  | succ k ih =>
      cases s with
      | leaf u =>
          have hp : (0 : ℕ) < 2 ^ (k + 1) := pow_pos (by decide) _
          change 1 ≤ 2 ^ (k + 1)
          omega
      | node l r =>
          change 1 + max l.height r.height ≤ k + 1 at h
          have hm : max l.height r.height ≤ k := by omega
          have hl : l.height ≤ k := le_trans (le_max_left _ _) hm
          have hr : r.height ≤ k := le_trans (le_max_right _ _) hm
          change l.tips + r.tips ≤ 2 ^ (k + 1)
          calc
            l.tips + r.tips ≤ 2 ^ k + 2 ^ k := add_le_add (ih l hl) (ih r hr)
            _ = 2 ^ (k + 1) := by rw [pow_succ]; omega

/-- Follow a path of length k and collapse each side branch to a macro leaf. -/
theorem prunes_caterpillar_of_height (s : Shape) (k : ℕ) (h : k ≤ s.height) :
    Prunes s (caterpillar k) := by
  induction k generalizing s with
  | zero =>
      exact Prunes.collapse s
  | succ k ih =>
      cases s with
      | leaf u =>
          change k + 1 ≤ 0 at h
          omega
      | node l r =>
          change k + 1 ≤ 1 + max l.height r.height at h
          have hm : k ≤ max l.height r.height := by omega
          rcases le_max_iff.mp hm with hl | hr
          · change Prunes (.node l r) (.node (caterpillar k) (.leaf ()))
            exact Prunes.node (ih l hl) (Prunes.collapse r)
          · change Prunes (.node l r) (.node (caterpillar k) (.leaf ()))
            exact Prunes.swap (Prunes.node (Prunes.collapse l) (ih r hr))

theorem shape_height_one_of_two_tips (s : Shape) (h : 2 ≤ s.tips) :
    1 ≤ s.height := by
  cases s with
  | leaf u =>
      change 2 ≤ 1 at h
      omega
  | node l r =>
      change 1 ≤ 1 + max l.height r.height
      omega

theorem shape_height_two_of_three_tips (s : Shape) (h : 3 ≤ s.tips) :
    2 ≤ s.height := by
  by_contra hn
  have hh : s.height ≤ 1 := by omega
  have ht := shape_tips_le_power s 1 hh
  norm_num at ht
  omega

theorem prunes_two_tip_core (s : Shape) (h : 2 ≤ s.tips) :
    Prunes s (caterpillar 1) :=
  prunes_caterpillar_of_height s 1 (shape_height_one_of_two_tips s h)

theorem prunes_three_tip_core (s : Shape) (h : 3 ≤ s.tips) :
    Prunes s (caterpillar 2) :=
  prunes_caterpillar_of_height s 2 (shape_height_two_of_three_tips s h)

/-- Collapsing pendant subtrees never increases the number of tips. -/
theorem prunes_tips_le {s t : Shape} (h : Prunes s t) : t.tips ≤ s.tips := by
  induction h with
  | collapse s =>
      change 1 ≤ s.tips
      have hp := shape_tips_pos s
      omega
  | node hl hr ihl ihr =>
      simpa only [Tree.tips] using add_le_add ihl ihr
  | swap h ih =>
      simpa only [Tree.tips, Nat.add_comm] using ih

/-- Collapsing pendant subtrees never increases height. -/
theorem prunes_height_le {s t : Shape} (h : Prunes s t) : t.height ≤ s.height := by
  induction h with
  | collapse s =>
      change 0 ≤ s.height
      exact Nat.zero_le _
  | node hl hr ihl ihr =>
      simpa only [Tree.height] using add_le_add_right (max_le_max ihl ihr) 1
  | swap h ih =>
      simpa only [Tree.height, Nat.max_comm] using ih

/-- The product of the two root-side sizes; zero for a one-tip shape. -/
def shapeRootProduct : Shape → ℕ
  | .leaf _ => 0
  | .node l r => l.tips * r.tips

theorem prunes_root_product_le {s t : Shape} (h : Prunes s t) :
    shapeRootProduct t ≤ shapeRootProduct s := by
  induction h with
  | collapse s =>
      exact Nat.zero_le _
  | node hl hr ihl ihr =>
      exact Nat.mul_le_mul (prunes_tips_le hl) (prunes_tips_le hr)
  | swap h ih =>
      simpa only [shapeRootProduct, Nat.mul_comm] using ih

/-- Every rooted binary shape with at least six tips has a five-block
    caterpillar or balanced pendant-clade quotient.  No enumeration of the
    input shapes or upper bound on their number of tips is used. -/
theorem all_shapes_at_least_six_have_bad_core (s : Shape) (hn : 6 ≤ s.tips) :
    Prunes s (caterpillar 4) ∨ Prunes s balancedFive := by
  by_cases hdeep : 4 ≤ s.height
  · exact Or.inl (prunes_caterpillar_of_height s 4 hdeep)
  · cases s with
    | leaf u =>
        change 6 ≤ 1 at hn
        omega
    | node l r =>
        change 6 ≤ l.tips + r.tips at hn
        change ¬4 ≤ 1 + max l.height r.height at hdeep
        have hm : max l.height r.height ≤ 2 := by omega
        have hlh : l.height ≤ 2 := le_trans (le_max_left _ _) hm
        have hrh : r.height ≤ 2 := le_trans (le_max_right _ _) hm
        have hlt : l.tips ≤ 4 := by
          have ht := shape_tips_le_power l 2 hlh
          norm_num at ht
          exact ht
        have hrt : r.tips ≤ 4 := by
          have ht := shape_tips_le_power r 2 hrh
          norm_num at ht
          exact ht
        have hl2 : 2 ≤ l.tips := by omega
        have hr2 : 2 ≤ r.tips := by omega
        apply Or.inr
        change Prunes (.node l r) (.node (caterpillar 2) (caterpillar 1))
        by_cases hl3 : 3 ≤ l.tips
        · exact Prunes.node (prunes_three_tip_core l hl3) (prunes_two_tip_core r hr2)
        · have hr3 : 3 ≤ r.tips := by omega
          exact Prunes.swap
            (Prunes.node (prunes_two_tip_core l hl2) (prunes_three_tip_core r hr3))

/-- The all-shape threshold six is sharp for this quotient statement:
    the five-tip pseudocaterpillar has neither of the two bad cores. -/
theorem six_tip_core_threshold_sharp :
    ¬Prunes (coreP (.leaf ()) (.leaf ()) (.leaf ()) (.leaf ()) (.leaf ()))
      (caterpillar 4) ∧
    ¬Prunes (coreP (.leaf ()) (.leaf ()) (.leaf ()) (.leaf ()) (.leaf ()))
      balancedFive := by
  constructor
  · intro h
    have hh := prunes_height_le h
    norm_num [coreP, caterpillar, Tree.height] at hh
  · intro h
    have hp := prunes_root_product_le h
    norm_num [shapeRootProduct, coreP, balancedFive, Tree.tips] at hp

end UMDCBias
