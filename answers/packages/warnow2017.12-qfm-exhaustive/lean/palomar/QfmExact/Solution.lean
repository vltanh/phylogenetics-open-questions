module

public import QfmExact.Main

public section

namespace QfmExactChallenge

open QfmExact

theorem pass_screen_iff (i : Input) (A : Side) (feasible : Feasible i A) :
    Screen i (i.score A) A ∅ i.taxa.card ↔ ∀ moves, Pass i A moves →
      ∃ C, IsPrefixCut A moves C ∧ i.score A < i.score C := by
  exact QfmExact.pass_screen_iff i A feasible

theorem checked_improvement (tree : Tree) (mass : ℕ → ℕ) (checked : Checked tree mass)
    (start : Side) (moves : List ℕ) (nonedge : start ∉ tree.splits)
    (p : Pass (Input.ofTree tree mass) start moves) :
    ∃ cut, IsPrefixCut start moves cut ∧
      (Input.ofTree tree mass).score start < (Input.ofTree tree mass).score cut := by
  exact QfmExact.checked_improvement tree mass checked start moves nonedge p

theorem restriction_has_product_multiplicities (tree : Tree) (mass : ℕ → ℕ)
    (side : Side) (outside : ℕ) (edge : side ∈ tree.splits)
    (feasible : Feasible (Input.ofTree tree mass) side) (fresh : outside ∈ tree.taxa \ side) :
    ∃ child : Tree, child.taxa = insert outside side ∧
      child.splits = (tree.splits.image (fun split => split ∩ insert outside side)).filter
        (fun split => split.Nonempty ∧ split ≠ insert outside side) ∧
      ∀ q, ((Input.ofTree tree mass).restrict side outside).multiplicity q =
        (Input.ofTree child (childMass tree.taxa side mass outside)).multiplicity q := by
  exact QfmExact.restriction_has_product_multiplicities tree mass side outside edge feasible fresh

theorem glue_restrictions (tree : Tree) (side : Side) (p q : ℕ) (edge : side ∈ tree.splits)
    (hp : p ∈ tree.taxa \ side) (hq : q ∈ side) :
    let restrictTo (X : Side) := (tree.splits.image (fun split => split ∩ X)).filter
      (fun split => split.Nonempty ∧ split ≠ X)
    lift side (tree.taxa \ side) p (restrictTo (insert p side)) ∪
      lift (tree.taxa \ side) side q (restrictTo (insert q (tree.taxa \ side))) = tree.splits := by
  exact QfmExact.glue_restrictions tree side p q edge hp hq

theorem local_recovery (tree : Tree) (mass : ℕ → ℕ) (binary : 3 ≤ tree.taxa.card)
    (positive : PositiveMass tree.taxa mass)
    (tests : ∀ t : Tree, ∀ m : ℕ → ℕ, PositiveMass t.taxa m →
      TotalMass t.taxa m = TotalMass tree.taxa mass → t.taxa.card ≤ tree.taxa.card →
      5 ≤ t.taxa.card → Checked t m) :
    Runs (Input.ofTree tree mass) tree.splits ∧
      ∀ out, Runs (Input.ofTree tree mass) out → out = tree.splits := by
  exact QfmExact.local_recovery tree mass binary positive tests

theorem screened_recovery (bound : ℕ) (screen : ScreenBound bound)
    (tree : Tree) (mass : ℕ → ℕ) (binary : 3 ≤ tree.taxa.card)
    (positive : PositiveMass tree.taxa mass) (small : TotalMass tree.taxa mass ≤ bound) :
    Runs (Input.ofTree tree mass) tree.splits ∧
      ∀ out, Runs (Input.ofTree tree mass) out → out = tree.splits := by
  exact QfmExact.screened_recovery bound screen tree mass binary positive small

theorem necessary_screen (tree : Tree) (mass : ℕ → ℕ) (size : 5 ≤ tree.taxa.card)
    (positive : PositiveMass tree.taxa mass)
    (correct : ∀ out, Runs (Input.ofTree tree mass) out → out = tree.splits) :
    Checked tree mass := by
  exact QfmExact.necessary_screen tree mass size positive correct

theorem screen_characterizes_recovery (bound : ℕ) :
    ScreenBound bound ↔ ∀ tree : Tree, ∀ mass : ℕ → ℕ,
      3 ≤ tree.taxa.card → PositiveMass tree.taxa mass → TotalMass tree.taxa mass ≤ bound →
      Runs (Input.ofTree tree mass) tree.splits ∧
        ∀ out, Runs (Input.ofTree tree mass) out → out = tree.splits := by
  exact QfmExact.screen_characterizes_recovery bound

theorem five_gain (tree : Tree) (mass : ℕ → ℕ) (size : tree.taxa.card = 5)
    (positive : PositiveMass tree.taxa mass) (start : Side)
    (feasible : Feasible (Input.ofTree tree mass) start) (nonedge : start ∉ tree.splits) :
    ∃ x, Eligible (Input.ofTree tree mass) start ∅ x ∧
      (Input.ofTree tree mass).score start < (Input.ofTree tree mass).score (flip start x) := by
  exact QfmExact.five_gain tree mass size positive start feasible nonedge

theorem five_recovery (tree : Tree) (mass : ℕ → ℕ) (binary : 3 ≤ tree.taxa.card)
    (small : tree.taxa.card ≤ 5) (positive : PositiveMass tree.taxa mass) :
    Runs (Input.ofTree tree mass) tree.splits ∧
      ∀ out, Runs (Input.ofTree tree mass) out → out = tree.splits := by
  exact QfmExact.five_recovery tree mass binary small positive

theorem six_screen (tree : Tree) (size : tree.taxa.card = 6) :
    Checked tree (fun _ => 1) := by
  exact QfmExact.six_screen tree size

theorem six_bound : ScreenBound 6 := by
  exact QfmExact.six_bound

theorem six_recovery (tree : Tree) (mass : ℕ → ℕ) (binary : 3 ≤ tree.taxa.card)
    (positive : PositiveMass tree.taxa mass) (bound : TotalMass tree.taxa mass ≤ 6) :
    Runs (Input.ofTree tree mass) tree.splits ∧
      ∀ out, Runs (Input.ofTree tree mass) out → out = tree.splits := by
  exact QfmExact.six_recovery tree mass binary positive bound

theorem caterpillar_pass_escapes :
    let input := Input.ofTree caterpillar (fun _ => 1)
    let start : Side := {0, 1, 4, 5}
    start ∉ caterpillar.splits ∧ input.score start = -2 ∧
    (∀ taxon, Eligible input start ∅ taxon →
      input.score (flip start taxon) = -3) ∧
    (∀ moves, Pass input start moves →
      (∃ cut, IsPrefixCut start moves cut ∧ input.score cut = 9) ∧
      ∀ cut, IsPrefixCut start moves cut → input.score cut ≤ 9 ∧
        (input.score cut = 9 → cut ∈ caterpillar.splits ∧ cut.card = 3)) := by
  exact QfmExact.caterpillar_pass_escapes

theorem tree_supports (tree : Tree) (mass : ℕ → ℕ) :
    ProductSupports (Input.ofTree tree mass) mass := by
  exact QfmExact.tree_supports tree mass

theorem arbitrary_supports (input : Input) (m : ℕ → ℕ)
    (side : Side) (outside : ℕ) (sub : side ⊆ input.taxa) (fresh : outside ∉ side)
    (prod : ProductSupports input m) :
    ProductSupports (input.restrict side outside) (childMass input.taxa side m outside) := by
  exact QfmExact.arbitrary_supports input m side outside sub fresh prod

theorem last_cut_obstruction (i : Input) (m : ℕ → ℕ) (path : Descends i m)
    (large : 4 ≤ i.taxa.card) (weighted : ∃ x ∈ i.taxa, m x ≠ 1) :
    LastCutTest i m := by
  exact QfmExact.last_cut_obstruction i m path large weighted

theorem pruned_recovery (tree : Tree) (binary : 3 ≤ tree.taxa.card)
    (tests : ∀ t : Tree, ∀ m : ℕ → ℕ, PositiveMass t.taxa m →
      TotalMass t.taxa m = tree.taxa.card → 6 ≤ t.taxa.card →
      ((∀ x ∈ t.taxa, m x = 1) ∨ LastCutTest (Input.ofTree t m) m) → Checked t m) :
    Runs (Input.ofTree tree (fun _ => 1)) tree.splits ∧
      ∀ out, Runs (Input.ofTree tree (fun _ => 1)) out → out = tree.splits := by
  exact QfmExact.pruned_recovery tree binary tests

end QfmExactChallenge
