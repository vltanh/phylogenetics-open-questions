import BinaryViterbi.Dynamic

namespace BinaryViterbi

open Tree

@[simp] theorem attached_fork_zero (a b : Tree) (q : ℝ) :
    (attached (.fork a b) q).1 = best a q + best b q := rfl

@[simp] theorem attached_fork_one (a b : Tree) (q : ℝ) :
    (attached (.fork a b) q).2 = 3 - q + (attached a q).1 + (attached b q).1 := rfl

@[simp] theorem best_fork (a b : Tree) (q : ℝ) :
    best (.fork a b) q =
      max (best a q + best b q) (3 - q + (attached a q).1 + (attached b q).1) := rfl

theorem hinge_bounds {m : ℕ} (hm : 1 ≤ m) {q : ℝ} (hq : 0 ≤ q) (hqu : q ≤ 1) :
    0 ≤ hinge m q ∧ hinge m q ≤ 1 - q := by
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  constructor
  · exact le_max_left _ _
  · apply max_le
    · linarith
    · nlinarith

theorem hinge_zero {m : ℕ} {q : ℝ} (h : 1 ≤ (m : ℝ) * q) : hinge m q = 0 := by
  exact max_eq_left (by linarith)

theorem hinge_sub_two {m : ℕ} {q : ℝ} (hq : 0 ≤ q) :
    max 0 (hinge m q - 2 * q) = hinge (m + 2) q := by
  unfold hinge
  push_cast
  by_cases h : 1 - (m : ℝ) * q ≤ 0
  · rw [max_eq_left h, max_eq_left (by linarith), max_eq_left (by nlinarith)]
  · have h' : 0 ≤ 1 - (m : ℝ) * q := le_of_lt (lt_of_not_ge h)
    rw [max_eq_right h']
    congr 1
    ring

theorem even_nodes (j : ℕ) : (evenGadget j).nodes = 6 * j + 1 := by
  induction j with
  | zero => rfl
  | succ j ih => simp only [evenGadget, Tree.nodes, ih]; omega

theorem odd_nodes (j : ℕ) : (oddGadget j).nodes = 12 * j + 3 := by
  simp only [oddGadget, Tree.nodes, even_nodes]
  omega

theorem gadget_nodes (J j : ℕ) : (gadget J j).nodes = 6 * j + 12 * J + 5 := by
  simp only [gadget, Tree.nodes, even_nodes, odd_nodes]
  omega

/-- Each linear-size gadget contributes one hinge at `q=1/(2j+1)`. -/
theorem even_values (j : ℕ) {q : ℝ} (hq : 0 ≤ q) (hqu : q ≤ 1) :
    (attached (evenGadget j) q).1 = (2 * j : ℝ) * (3 - q) ∧
    best (evenGadget j) q = (2 * j : ℝ) * (3 - q) + hinge (2 * j + 1) q := by
  have hleaf : best .leaf q = 1 - q := by
    change max 0 (1 - q) = 1 - q
    exact max_eq_right (by linarith)
  have hleaf0 : (attached .leaf q).1 = 0 := rfl
  induction j with
  | zero => simp [evenGadget, attached, best, hinge]
  | succ j ih =>
      have hb := hinge_bounds (m := 2 * j + 1) (by omega) hq hqu
      have hleft : best (.fork (evenGadget j) .leaf) q =
          (2 * (j : ℝ) + 1) * (3 - q) := by
        rw [best_fork, ih.1, ih.2, hleaf, hleaf0]
        rw [max_eq_right (by nlinarith [hb.2])]
        ring
      have hright : best (.fork .leaf .leaf) q = 3 - q := by
        rw [best_fork, hleaf, hleaf0]
        rw [max_eq_right (by linarith)]
        ring
      have hu : (attached (evenGadget (j + 1)) q).1 =
          (2 * (j + 1) : ℝ) * (3 - q) := by
        simp only [evenGadget, attached_fork_zero, hleft, hright]
        push_cast
        ring
      have hs : (attached (evenGadget (j + 1)) q).2 =
          (2 * (j + 1) : ℝ) * (3 - q) + hinge (2 * j + 1) q - 2 * q := by
        simp only [evenGadget, attached_fork_one, attached_fork_zero, ih.2, hleaf]
        push_cast
        ring
      refine ⟨?_, ?_⟩
      · simpa only [Nat.cast_add, Nat.cast_one] using hu
      change max (attached (evenGadget (j + 1)) q).1
          (attached (evenGadget (j + 1)) q).2 = _
      rw [hu, hs]
      calc
        max ((2 * (j + 1) : ℝ) * (3 - q))
            ((2 * (j + 1) : ℝ) * (3 - q) + hinge (2 * j + 1) q - 2 * q) =
            max ((2 * (j + 1) : ℝ) * (3 - q) + 0)
              ((2 * (j + 1) : ℝ) * (3 - q) + (hinge (2 * j + 1) q - 2 * q)) := by
                congr 1 <;> ring
        _ = (2 * (j + 1) : ℝ) * (3 - q) + hinge (2 * j + 1 + 2) q := by
              rw [max_shift, hinge_sub_two hq]
        _ = _ := by simp only [Nat.cast_add, Nat.cast_one]; congr 2 <;> omega

theorem odd_values (j : ℕ) {q : ℝ} (hq : 0 ≤ q) (hqu : q ≤ 1) :
    (attached (oddGadget j) q).1 =
      (4 * j : ℝ) * (3 - q) + 2 * hinge (2 * j + 1) q ∧
    best (oddGadget j) q = (4 * (j : ℝ) + 1) * (3 - q) := by
  have he := even_values j hq hqu
  have hb := hinge_bounds (m := 2 * j + 1) (by omega) hq hqu
  constructor
  · simp only [oddGadget, attached_fork_zero, he.2]
    ring
  · simp only [oddGadget, best_fork, he.1, he.2]
    rw [max_eq_right (by nlinarith [hb.2])]
    ring

/-- The forcing tree has exactly one full root-weight of advantage once saturated. -/
theorem saturated_odd (J : ℕ) {q : ℝ} (hq : 0 ≤ q) (hqu : q ≤ 1)
    (hJ : 1 ≤ (2 * J + 1 : ℝ) * q) :
    (attached (oddGadget J) q).1 = (4 * J : ℝ) * (3 - q) ∧
    best (oddGadget J) q = (4 * (J : ℝ) + 1) * (3 - q) := by
  have ho := odd_values J hq hqu
  have hh : hinge (2 * J + 1) q = 0 := hinge_zero (by simpa using hJ)
  simpa [hh] using ho

/-- The gadget root is optimally zero, independently of the external parent's state. -/
theorem gadget_values (J j : ℕ) {q : ℝ} (hq : 0 ≤ q) (hqu : q ≤ 1)
    (hJ : 1 ≤ (2 * J + 1 : ℝ) * q) :
    (attached (gadget J j) q).1 =
      (2 * (j : ℝ) + 4 * J + 1) * (3 - q) + hinge (2 * j + 1) q ∧
    (attached (gadget J j) q).2 = (2 * (j : ℝ) + 4 * J + 1) * (3 - q) ∧
    best (gadget J j) q =
      (2 * (j : ℝ) + 4 * J + 1) * (3 - q) + hinge (2 * j + 1) q := by
  have he := even_values j hq hqu
  have ho := saturated_odd J hq hqu hJ
  have hu : (attached (gadget J j) q).1 =
      (2 * (j : ℝ) + 4 * J + 1) * (3 - q) + hinge (2 * j + 1) q := by
    simp only [gadget, attached_fork_zero, he.2, ho.2]
    ring
  have hs : (attached (gadget J j) q).2 =
      (2 * (j : ℝ) + 4 * J + 1) * (3 - q) := by
    simp only [gadget, attached_fork_one, he.1, ho.1]
    ring
  refine ⟨hu, hs, ?_⟩
  change max (attached (gadget J j) q).1 (attached (gadget J j) q).2 = _
  rw [hu, hs, max_eq_left]
  linarith [(hinge_bounds (m := 2 * j + 1) (by omega) hq hqu).1]

end BinaryViterbi
