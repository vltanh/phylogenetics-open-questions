module

public import TourDefect.Defs
import Mathlib.Tactic

@[expose] public section
namespace TourDefect

private theorem block_sym (x y : Label) : blockDistance x y = blockDistance y x := by
  unfold blockDistance
  by_cases e : x = y <;> by_cases g : group x = group y <;>
    simp [e, Ne.symm, g, Bool.or_comm]

private theorem block_nonneg (x y : Label) : 0 ≤ blockDistance x y := by
  unfold blockDistance; split_ifs <;> norm_num

private theorem block_triangle (x y z : Label) : blockDistance x z ≤ blockDistance x y + blockDistance y z := by
  by_cases h : x = y
  · simp [h, blockDistance]
  by_cases k : y = z
  · simp [k, blockDistance]
  by_cases l : x = z
  · simp only [l, blockDistance, ite_true]; positivity
  by_cases h1 : group x = group y <;> by_cases h2 : group y = group z <;>
    simp [blockDistance, h, k, l, h1, h2] <;> split_ifs <;> norm_num

/-- Proposition 6(a). The block examples are metrics of four-point slack at most one. -/
theorem block_metric (x y z : Label) :
    0 ≤ blockDistance x y ∧ (blockDistance x y = 0 ↔ x = y) ∧
    blockDistance x y = blockDistance y x ∧
    blockDistance x z ≤ blockDistance x y + blockDistance y z ∧
    RootDefectLE blockDistance x 1 := by
  refine ⟨block_nonneg x y, ?_, block_sym x y, block_triangle x y z, ?_⟩
  · unfold blockDistance; split_ifs <;> simp_all
  · intro i j k ix jx kx ij ik jk
    simp only [blockDistance, ite_eq_right ik, ite_eq_right ix.symm, ite_eq_right jx.symm,
      ite_eq_right kx.symm, ite_eq_right ij, ite_eq_right jk]
    by_contra! failure
    grind (branches := 2000)

private theorem mem_group {m : ℕ} {s : Label} {bad : Bool} (hm : s ∈ blockOrder m bad) :
    ∃ i j, s = some (i,j) ∧ i < m := by
  induction m with
  | zero => simp [blockOrder] at hm
  | succ m ih =>
    simp only [blockOrder, List.mem_append] at hm
    rcases hm with hb | ht
    · cases bad <;> simp [block] at hb <;> grind
    · obtain ⟨i,j,rfl,h⟩ := ih ht
      exact ⟨_,_,rfl,by omega⟩

private theorem old_distance {m : ℕ} {s : Label} {bad : Bool} (hm : s ∈ blockOrder m bad) (j : Slot) :
    blockDistance (some (m,j)) s = 3 ∧ blockDistance none s = 3 := by
  obtain ⟨i,j',rfl,h⟩ := mem_group hm
  have ne : m ≠ i := by omega
  simp [blockDistance, group, ne]

private theorem extend_constant {p : List Label} {s : Label} (gr : Yushmanov blockDistance none p)
    (eq : ∀ q ∈ p, blockDistance s q - blockDistance none q = 0) :
    Yushmanov blockDistance none (s :: p) := by
  cases p with
  | nil => trivial
  | cons a as =>
    exact ⟨fun z hz => by rw [eq _ (by simp), eq _ hz], gr⟩

private theorem bad_greedy (m : ℕ) : Yushmanov blockDistance none (blockOrder m true) := by
  induction m with
  | zero => trivial
  | succ m ih =>
    have tail := extend_constant (s := some (m,.right)) ih (fun z hz => by
      obtain ⟨h1,h2⟩ := old_distance hz .right; rw [h1, h2]; ring)
    refine ⟨?_, ?_, tail⟩
    · intro s hs
      change s ∈ some (m,.left) :: some (m,.right) :: blockOrder m true at hs
      rcases List.mem_cons.mp hs with rfl | hs
      · exact le_rfl
      rcases List.mem_cons.mp hs with rfl | hs
      · norm_num [blockDistance, group, isCenter]
      · obtain ⟨h1,h2⟩ := old_distance hs .center
        rw [h1,h2]; norm_num [blockDistance,group,isCenter]
    · intro s hs
      change s ∈ some (m,.right) :: blockOrder m true at hs
      rcases List.mem_cons.mp hs with rfl | hs
      · exact le_rfl
      · obtain ⟨h1,h2⟩ := old_distance hs .left
        rw [h1,h2]; norm_num [blockDistance,group,isCenter]

private theorem outside {m : ℕ} {v : Label} (ext : v = none ∨ ∃ i j, v = some (i,j) ∧ m < i)
    (k : Slot) : blockDistance v (some (m,k)) = 3 := by
  rcases ext with rfl | ⟨i,j,rfl,lt⟩
  · simp [blockDistance,group]
  · have ne : i ≠ m := by omega
    simp [blockDistance,group,ne]

private theorem block_difference (m : ℕ) (v : Label)
    (ext : v = none ∨ ∃ i j, v = some (i,j) ∧ m ≤ i) :
    pathCost blockDistance (v :: (blockOrder m true ++ [none])) -
    pathCost blockDistance (v :: (blockOrder m false ++ [none])) = m := by
  induction m generalizing v with
  | zero => simp [blockOrder]
  | succ m ih =>
    have prev := ih (some (m,.right)) (.inr ⟨_,_,rfl,le_rfl⟩)
    have e1 := outside ext Slot.center
    have e2 := outside ext Slot.left
    simp only [blockOrder, block, Bool.false_eq_true, ite_false, ite_true, List.cons_append,
      List.nil_append, pathCost] at *
    rw [e1,e2]
    have hcl : blockDistance (some (m,.center)) (some (m,.left)) = 1 := by norm_num [blockDistance,group,isCenter]
    have hlr : blockDistance (some (m,.left)) (some (m,.right)) = 2 := by norm_num [blockDistance,group,isCenter]
    have hcr : blockDistance (some (m,.center)) (some (m,.right)) = 1 := by norm_num [blockDistance,group,isCenter]
    rw [hcl, hlr, block_sym (some (m,.left)) (some (m,.center)), hcl, hcr]
    push_cast
    linarith

/-- Proposition 6(b). With 3m non-root labels, an admissible run exceeds a
tour on the same labels by m, on the fixed unit-slack metric. -/
theorem linear_gap (m : ℕ) :
    (blockOrder m true).length = 3*m ∧ (blockOrder m true).Nodup ∧
    none ∉ blockOrder m true ∧ (blockOrder m true).Perm (blockOrder m false) ∧
    Yushmanov blockDistance none (blockOrder m true) ∧
    tour blockDistance none (blockOrder m true) - tour blockDistance none (blockOrder m false) = m := by
  have len : (blockOrder m true).length = 3*m := by
    induction m with
    | zero => rfl
    | succ m ih => simp [blockOrder,block,ih]; omega
  have un : (blockOrder m true).Nodup := by
    clear len
    induction m with
    | zero => simp [blockOrder]
    | succ m ih =>
      have out (s : Slot) : some (m,s) ∉ blockOrder m true := by
        intro hm
        obtain ⟨i,j,h,hlt⟩ := mem_group hm
        simp at h; omega
      simp [blockOrder, block, out,ih]
  have pm : (blockOrder m true).Perm (blockOrder m false) := by
    clear len un
    induction m with
    | zero => rfl
    | succ m ih => exact (List.Perm.swap ..).append ih
  refine ⟨len,un,?_,pm,bad_greedy m,?_⟩
  · intro h; obtain ⟨_,_,e,_⟩ := mem_group h; cases e
  · cases m with
    | zero => simp [blockOrder,tour]
    | succ m => exact block_difference (m+1) none (.inl rfl)

/-- Proposition 6(c). The least global four-point slack of the block metric is one. -/
theorem block_slack_iff (eps : ℝ) : (∀ r, RootDefectLE blockDistance r eps) ↔ 1 ≤ eps := by
  constructor
  · intro h
    have witness := h none (some (0,.left)) (some (0,.center)) (some (0,.right))
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    norm_num [blockDistance,group,isCenter] at witness
    linarith
  · intro h r i j k ir jr kr ij ik jk
    have bound := (block_metric r i j).2.2.2.2 i j k ir jr kr ij ik jk
    linarith

end TourDefect
