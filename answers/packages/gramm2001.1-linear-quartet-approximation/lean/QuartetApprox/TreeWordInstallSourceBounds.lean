module
public import QuartetApprox.TreeWordInstallLists
@[expose] public section
namespace QuartetApprox.TreeWordInstall.Fixed

theorem value_bound (anchors : List Nat) (trees : List (Tree Nat)) (L : Nat) (t : Tree Nat) (k : Nat)
    (valid : ∀ x∈labels t,x<anchors.length) (covered : k+nodes t≤trees.length)
    (anchorBounds : ∀ y∈anchors,y≤L) (localBounds : ∀ u∈trees,(outputCode u).length≤L) :
    (outputCode (evaluate (anchorAt anchors) (localAt trees) t k)).length≤outBound L t := by
  apply evaluate_length
  · intro x hx
    rw [anchorAt_eq anchors x (valid x hx)]
    exact anchorBounds _ (List.getElem_mem (valid x hx))
  · intro j hlo hhi
    have hj : j<trees.length := by omega
    rw [localAt_eq trees j hj]
    exact localBounds _ (List.getElem_mem hj)

theorem original_bounds (anchors : List Nat) (trees : List (Tree Nat)) (L : Nat)
    (size : (encodeWords [encodeWords (anchors.map TreeWordRelabel.unary),encodeWords (trees.map outputCode)]).length≤L) :
    (∀ y∈anchors,y≤L) ∧ (∀ u∈trees,(outputCode u).length≤L) := by
  have ha := member_length [encodeWords (anchors.map TreeWordRelabel.unary),encodeWords (trees.map outputCode)]
    (encodeWords (anchors.map TreeWordRelabel.unary)) (by simp) L size
  have ht := member_length [encodeWords (anchors.map TreeWordRelabel.unary),encodeWords (trees.map outputCode)]
    (encodeWords (trees.map outputCode)) (by simp) L size
  constructor
  · intro y hy
    have h := member_length (anchors.map TreeWordRelabel.unary) (TreeWordRelabel.unary y) (List.mem_map.mpr ⟨y,hy,rfl⟩) L ha
    simpa only [TreeWordRelabel.unary,List.length_replicate] using h
  · intro u hu
    exact member_length (trees.map outputCode) (outputCode u) (List.mem_map.mpr ⟨u,hu,rfl⟩) L ht

end QuartetApprox.TreeWordInstall.Fixed
