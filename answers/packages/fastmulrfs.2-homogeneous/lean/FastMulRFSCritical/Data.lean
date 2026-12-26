module
public import FastMulRFSCritical.Trees

@[expose] public section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace FastMulRFSCritical

def initialForest : List (GeneTree Taxon) := [.leaf 0,.leaf 1,.leaf 2,.leaf 3,.leaf 4,.leaf 5]

def branch0 : List (GeneTree Taxon) := mergerTrees 4 (mergePair initialForest 0 1)
def branch1 : List (GeneTree Taxon) := mergerTrees 4 (mergePair initialForest 0 2)
def branch2 : List (GeneTree Taxon) := mergerTrees 4 (mergePair initialForest 0 3)
def branch3 : List (GeneTree Taxon) := mergerTrees 4 (mergePair initialForest 0 4)
def branch4 : List (GeneTree Taxon) := mergerTrees 4 (mergePair initialForest 0 5)
def branch5 : List (GeneTree Taxon) := mergerTrees 4 (mergePair initialForest 1 2)
def branch6 : List (GeneTree Taxon) := mergerTrees 4 (mergePair initialForest 1 3)
def branch7 : List (GeneTree Taxon) := mergerTrees 4 (mergePair initialForest 1 4)
def branch8 : List (GeneTree Taxon) := mergerTrees 4 (mergePair initialForest 1 5)
def branch9 : List (GeneTree Taxon) := mergerTrees 4 (mergePair initialForest 2 3)
def branch10 : List (GeneTree Taxon) := mergerTrees 4 (mergePair initialForest 2 4)
def branch11 : List (GeneTree Taxon) := mergerTrees 4 (mergePair initialForest 2 5)
def branch12 : List (GeneTree Taxon) := mergerTrees 4 (mergePair initialForest 3 4)
def branch13 : List (GeneTree Taxon) := mergerTrees 4 (mergePair initialForest 3 5)
def branch14 : List (GeneTree Taxon) := mergerTrees 4 (mergePair initialForest 4 5)

theorem mergerTrees_six_step (k : Nat) (xs : List (GeneTree Taxon)) (h : xs.length = 6) :
    mergerTrees (k+1) xs = mergerTrees k (mergePair xs 0 1) ++ mergerTrees k (mergePair xs 0 2) ++ mergerTrees k (mergePair xs 0 3) ++ mergerTrees k (mergePair xs 0 4) ++ mergerTrees k (mergePair xs 0 5) ++ mergerTrees k (mergePair xs 1 2) ++ mergerTrees k (mergePair xs 1 3) ++ mergerTrees k (mergePair xs 1 4) ++ mergerTrees k (mergePair xs 1 5) ++ mergerTrees k (mergePair xs 2 3) ++ mergerTrees k (mergePair xs 2 4) ++ mergerTrees k (mergePair xs 2 5) ++ mergerTrees k (mergePair xs 3 4) ++ mergerTrees k (mergePair xs 3 5) ++ mergerTrees k (mergePair xs 4 5) := by
  rw [mergerTrees, h]
  norm_num [List.range_succ, List.flatMap_cons, List.flatMap_nil,
    List.filter_cons, List.filter_nil, List.append_assoc]


theorem yule_branches : yuleSix = branch0 ++ branch1 ++ branch2 ++ branch3 ++ branch4 ++ branch5 ++ branch6 ++ branch7 ++ branch8 ++ branch9 ++ branch10 ++ branch11 ++ branch12 ++ branch13 ++ branch14 := by
  simpa only [yuleSix, initialForest, branch0, branch1, branch2, branch3, branch4, branch5, branch6, branch7, branch8, branch9, branch10, branch11, branch12, branch13, branch14] using
    mergerTrees_six_step 4 initialForest (by rfl)


def branchCount (trees : List (GeneTree Taxon)) (s : Split) (flag : Bool) : Nat :=
  (trees.filter (fun t => s ∈ (if flag then GeneTree.fork (.leaf 6) t else t).splits)).length

def branchRivalCount (trees : List (GeneTree Taxon)) : Nat :=
  (trees.filter (fun t => (GeneTree.fork (.leaf 6) t).splits = rivalSplits)).length

theorem branchCount_append (s : Split) (flag : Bool) (l0 l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 l14 : List (GeneTree Taxon)) :
    branchCount (l0 ++ l1 ++ l2 ++ l3 ++ l4 ++ l5 ++ l6 ++ l7 ++ l8 ++ l9 ++ l10 ++ l11 ++ l12 ++ l13 ++ l14) s flag =
      branchCount l0 s flag + branchCount l1 s flag + branchCount l2 s flag + branchCount l3 s flag + branchCount l4 s flag + branchCount l5 s flag + branchCount l6 s flag + branchCount l7 s flag + branchCount l8 s flag + branchCount l9 s flag + branchCount l10 s flag + branchCount l11 s flag + branchCount l12 s flag + branchCount l13 s flag + branchCount l14 s flag := by
  simp only [branchCount, List.filter_append, List.length_append, Nat.add_assoc]

theorem branchRivalCount_append (l0 l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 l14 : List (GeneTree Taxon)) :
    branchRivalCount (l0 ++ l1 ++ l2 ++ l3 ++ l4 ++ l5 ++ l6 ++ l7 ++ l8 ++ l9 ++ l10 ++ l11 ++ l12 ++ l13 ++ l14) =
      branchRivalCount l0 + branchRivalCount l1 + branchRivalCount l2 + branchRivalCount l3 + branchRivalCount l4 + branchRivalCount l5 + branchRivalCount l6 + branchRivalCount l7 + branchRivalCount l8 + branchRivalCount l9 + branchRivalCount l10 + branchRivalCount l11 + branchRivalCount l12 + branchRivalCount l13 + branchRivalCount l14 := by
  simp only [branchRivalCount, List.filter_append, List.length_append, Nat.add_assoc]

theorem sixCount_as_branchCount (s : Split) (flag : Bool) :
    sixCount s flag = branchCount yuleSix s flag := by rfl

theorem rivalCount_as_branchCount : rivalCount = branchRivalCount yuleSix := by rfl

theorem sixCount_branches (s : Split) (flag : Bool) :
    sixCount s flag = branchCount branch0 s flag + branchCount branch1 s flag + branchCount branch2 s flag + branchCount branch3 s flag + branchCount branch4 s flag + branchCount branch5 s flag + branchCount branch6 s flag + branchCount branch7 s flag + branchCount branch8 s flag + branchCount branch9 s flag + branchCount branch10 s flag + branchCount branch11 s flag + branchCount branch12 s flag + branchCount branch13 s flag + branchCount branch14 s flag := by
  rw [sixCount_as_branchCount]
  calc
    branchCount yuleSix s flag = branchCount (branch0 ++ branch1 ++ branch2 ++ branch3 ++ branch4 ++ branch5 ++ branch6 ++ branch7 ++ branch8 ++ branch9 ++ branch10 ++ branch11 ++ branch12 ++ branch13 ++ branch14) s flag :=
      congrArg (fun xs => branchCount xs s flag) yule_branches
    _ = _ := branchCount_append s flag branch0 branch1 branch2 branch3 branch4 branch5 branch6 branch7 branch8 branch9 branch10 branch11 branch12 branch13 branch14

theorem rivalCount_branches :
    rivalCount = branchRivalCount branch0 + branchRivalCount branch1 + branchRivalCount branch2 + branchRivalCount branch3 + branchRivalCount branch4 + branchRivalCount branch5 + branchRivalCount branch6 + branchRivalCount branch7 + branchRivalCount branch8 + branchRivalCount branch9 + branchRivalCount branch10 + branchRivalCount branch11 + branchRivalCount branch12 + branchRivalCount branch13 + branchRivalCount branch14 := by
  rw [rivalCount_as_branchCount]
  calc
    branchRivalCount yuleSix = branchRivalCount (branch0 ++ branch1 ++ branch2 ++ branch3 ++ branch4 ++ branch5 ++ branch6 ++ branch7 ++ branch8 ++ branch9 ++ branch10 ++ branch11 ++ branch12 ++ branch13 ++ branch14) :=
      congrArg branchRivalCount yule_branches
    _ = _ := branchRivalCount_append branch0 branch1 branch2 branch3 branch4 branch5 branch6 branch7 branch8 branch9 branch10 branch11 branch12 branch13 branch14

def branchTrueCount (trees : List (GeneTree Taxon)) : Nat :=
  (trees.filter (fun t => (GeneTree.fork (.leaf 6) t).splits = trueSplits)).length

theorem branchTrueCount_append (l0 l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 l14 : List (GeneTree Taxon)) :
    branchTrueCount (l0 ++ l1 ++ l2 ++ l3 ++ l4 ++ l5 ++ l6 ++ l7 ++ l8 ++ l9 ++ l10 ++ l11 ++ l12 ++ l13 ++ l14) =
      branchTrueCount l0 + branchTrueCount l1 + branchTrueCount l2 + branchTrueCount l3 + branchTrueCount l4 + branchTrueCount l5 + branchTrueCount l6 + branchTrueCount l7 + branchTrueCount l8 + branchTrueCount l9 + branchTrueCount l10 + branchTrueCount l11 + branchTrueCount l12 + branchTrueCount l13 + branchTrueCount l14 := by
  simp only [branchTrueCount, List.filter_append, List.length_append, Nat.add_assoc]

theorem trueCount_as_branchCount : trueCount = branchTrueCount yuleSix := by rfl

theorem trueCount_branches :
    trueCount = branchTrueCount branch0 + branchTrueCount branch1 + branchTrueCount branch2 + branchTrueCount branch3 + branchTrueCount branch4 + branchTrueCount branch5 + branchTrueCount branch6 + branchTrueCount branch7 + branchTrueCount branch8 + branchTrueCount branch9 + branchTrueCount branch10 + branchTrueCount branch11 + branchTrueCount branch12 + branchTrueCount branch13 + branchTrueCount branch14 := by
  rw [trueCount_as_branchCount]
  calc
    branchTrueCount yuleSix = branchTrueCount (branch0 ++ branch1 ++ branch2 ++ branch3 ++ branch4 ++ branch5 ++ branch6 ++ branch7 ++ branch8 ++ branch9 ++ branch10 ++ branch11 ++ branch12 ++ branch13 ++ branch14) :=
      congrArg branchTrueCount yule_branches
    _ = _ := branchTrueCount_append branch0 branch1 branch2 branch3 branch4 branch5 branch6 branch7 branch8 branch9 branch10 branch11 branch12 branch13 branch14

end FastMulRFSCritical
