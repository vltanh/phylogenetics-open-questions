import ReticulateTargets
open ReticulateTargets Network

/-- Stacked reticulations. Deleting the side leaf can leave an unreducible one-leaf target. -/
def stack : Network := ⟨0,{(0,1),(0,2),(1,2),(1,3),(2,4),(3,4),(3,5),(4,6)}⟩

example : stack.Binary := by apply forward_binary <;> decide +kernel

#guard !stack.test .all false false stack.game.card
#guard stack.test .orchard false false 1
#guard stack.test .treeChild true false 2
#guard !stack.test .treeChild true false 1
#guard !stack.test .orchard true true stack.game.card
#guard F.test .all false false 1
#guard !C.test .treeChild true true 1
#guard C.test .all false true 1
#guard !D.test .all false false 2
#guard D.test .all false false 3
#guard D.test .treeChild true false 3
#guard !D.test .orchard false true D.game.card
