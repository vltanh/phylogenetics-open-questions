module
public import QuartetApprox.TreeWordInstallLists
public import QuartetApprox.TreeWordInstallProgram
@[expose] public section
namespace QuartetApprox.TreeWordInstall.FixedProgram
open WordProgram MinCut.Word Fixed

set_option maxHeartbeats 3000000 in
theorem leaf_runs (anchors : List Nat) (trees : List (Tree Nat)) (x k L S : Nat)
    (file : RegisterFile 15) (size : WordBound S file)
    (anchorInput : file 1=encodeWords (anchors.map TreeWordRelabel.unary))
    (localInput : file 2=encodeWords (trees.map outputCode))
    (validX : x<anchors.length) (validK : k<trees.length)
    (anchorBounds : ∀ y∈anchors,y≤L) (localBounds : ∀ u∈trees,(outputCode u).length≤L)
    (room : (file 14).length+reserve L (.tip x)≤S) :
    (leaf x k).Runs (1000*(S+1)^2) file (fun out =>
      out 4=outputCode (evaluate (anchorAt anchors) (localAt trees) (.tip x) k) ∧ WordBound S out ∧ Node.Saved file out) := by
  have hx : anchorAt anchors x≤L := by
    rw [anchorAt_eq anchors x validX]
    exact anchorBounds _ (List.getElem_mem validX)
  have hn : (outputCode (localAt trees k)).length≤L := by
    rw [localAt_eq trees k validK]
    exact localBounds _ (List.getElem_mem validK)
  have lowerBound : (outputCode (.tip (anchorAt anchors x))).length≤S := by
    have h := input_le_reserve L (.tip x)
    simp only [outputCode,List.length_cons,List.length_append,List.length_replicate,List.length_nil]
    omega
  have resultBound : (outputCode (plug (.tip (anchorAt anchors x)) (localAt trees k))).length≤S := by
    have hp := plug_length (.tip (anchorAt anchors x)) (localAt trees k)
    have hs := out_le_reserve L (.tip x)
    simp only [outputCode,List.length_cons,List.length_append,List.length_replicate,List.length_nil] at hp
    simp only [outBound] at hs
    nlinarith
  have run : (leaf x k).Runs (45*(S+1)+(15*(S+1)+100*(S+1)^2+1)+1) file (fun out =>
      out 4=outputCode (evaluate (anchorAt anchors) (localAt trees) (.tip x) k) ∧ WordBound S out ∧ Node.Saved file out) := by
    apply runs_sequence (Fetch.program 0 x) _ (45*(S+1)) (15*(S+1)+100*(S+1)^2+1)
    apply (fetch_runs anchors TreeWordRelabel.unary x validX 0 file S size anchorInput).post
    intro first hf
    have fetched : first 3=List.replicate (anchorAt anchors x) true := by
      simpa only [TreeWordRelabel.unary,anchorAt_eq anchors x validX] using hf.1
    have firstSaved : Node.Saved file first := by
      intro j hj
      exact hf.2.2 j (by rcases hj with rfl|rfl|rfl|rfl <;> decide)
    apply runs_sequence BuildLeaf.program (Node.program k) (15*(S+1)) (100*(S+1)^2)
    apply (BuildLeaf.runs_program (anchorAt anchors x) first S hf.2.1 fetched lowerBound).post
    intro middle hm
    have midSaved : Node.Saved first middle := by
      intro j hj
      exact hm.2.2.2 j (by rcases hj with rfl|rfl|rfl|rfl <;> decide)
        (by rcases hj with rfl|rfl|rfl|rfl <;> decide)
    have input : middle 2=encodeWords (trees.map outputCode) :=
      ((firstSaved.trans midSaved) 2 (Or.inr (Or.inr (Or.inl rfl)))).trans localInput
    apply (node_runs trees k validK (.tip (anchorAt anchors x)) middle S hm.2.2.1 input hm.1 resultBound).post
    intro out ho
    exact ⟨ho.1,ho.2.1,(firstSaved.trans midSaved).trans ho.2.2⟩
  exact run.mono (by nlinarith)

end QuartetApprox.TreeWordInstall.FixedProgram
