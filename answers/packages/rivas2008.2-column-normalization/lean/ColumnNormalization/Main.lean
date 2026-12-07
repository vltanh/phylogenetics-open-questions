module

public import ColumnNormalization.Deletion
public import ColumnNormalization.Branching
public import ColumnNormalization.LetterMarginal

@[expose] public noncomputable section
open scoped BigOperators Classical

namespace ColumnNormalization

theorem two_tip_valid (x y : ℝ) (hx : 0 ≤ x ∧ x < 1) (hy : 0 ≤ y ∧ y < 1) :
    TreeValid (twoTipTree x y) := by
  simpa [twoTipTree, TreeValid, scalarBranch, BranchValid] using And.intro hx hy

theorem two_tip_masses (x y : ℝ) :
    ancestralMass (twoTipTree x y) = (1 - x) * (1 - y) ∧
    insertionMass (twoTipTree x y) = x + y ∧ totalDefect (twoTipTree x y) = x * y := by
  simp [twoTipTree, scalarBranch, ancestralMass, insertionMass, totalDefect]

theorem two_tip_quarter_mass :
    HasSum (wordLaw (terminalMass (1 / 2) (twoTipTree (1 / 4) (1 / 4)))
      (treeColumnWeight (1 / 2) (fun _ : Unit => 1) (twoTipTree (1 / 4) (1 / 4))))
      (9 / 7) := by
  have ht := two_tip_valid (1 / 4) (1 / 4) (by norm_num) (by norm_num)
  have hh := tree_ordered_mass (twoTipTree (1 / 4) (1 / 4)) ht (1 / 2)
    (by norm_num) (fun _ : Unit => 1) (fun _ => by norm_num) (by simp)
    (by norm_num [twoTipTree, scalarBranch, ancestralMass, insertionMass])
  convert hh using 1
  norm_num [twoTipTree, scalarBranch, ancestralMass, insertionMass, totalDefect]

theorem two_tip_half_diverges :
    ¬Summable (wordLaw (terminalMass (1 / 2) (twoTipTree (1 / 2) (1 / 2)))
      (treeColumnWeight (1 / 2) (fun _ : Unit => 1) (twoTipTree (1 / 2) (1 / 2)))) := by
  apply tree_ordered_diverges _
    (two_tip_valid (1 / 2) (1 / 2) (by norm_num) (by norm_num)) _
    (by norm_num) _ (by simp)
  norm_num [twoTipTree, scalarBranch, ancestralMass, insertionMass]

end ColumnNormalization
