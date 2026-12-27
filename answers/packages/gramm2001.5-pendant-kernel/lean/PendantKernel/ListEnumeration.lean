module
public import PendantKernel.TreeBasics
@[expose] public section
namespace PendantKernel

/-- A complete list enumerator; no duplicate-removal comparisons are needed. -/
def treeList (labels : List Nat) (n : Nat) : List Tree :=
  match n with
  | 0 => labels.map Tree.tip
  | n+1 => ((List.finRange (n+1)).flatMap (fun i =>
      (treeList labels i.val).flatMap (fun A =>
        (treeList labels (n-i.val)).map (fun B => Tree.fork A B)))).filter
          (fun T => decide ((leaves T).Nodup))
termination_by n
decreasing_by all_goals omega

theorem treeList_complete (labels : List Nat) (T : Tree) (nd : (leaves T).Nodup)
    (sub : ∀ x ∈ leaves T, x ∈ labels) : T ∈ treeList labels ((leaves T).length-1) := by
  induction T with
  | tip x =>
    simp only [leaves,List.length_singleton,Nat.sub_self,treeList]
    exact List.mem_map.mpr ⟨x,sub x (by simp [leaves]),rfl⟩
  | fork A B hA hB =>
    have nds := List.nodup_append.mp nd
    have memA := hA nds.1 (fun x hx => sub x (by simp [leaves,hx]))
    have memB := hB nds.2.1 (fun x hx => sub x (by simp [leaves,hx]))
    have posA : 0 < (leaves A).length := List.length_pos_iff.mpr (leaves_nonempty A)
    have posB : 0 < (leaves B).length := List.length_pos_iff.mpr (leaves_nonempty B)
    let a := (leaves A).length-1
    let b := (leaves B).length-1
    have nEq : (leaves (.fork A B)).length-1 = (a+b)+1 := by
      simp only [leaves,List.length_append]; dsimp [a,b]; omega
    rw [nEq,treeList]
    apply List.mem_filter.mpr
    refine ⟨?_,by simpa using nd⟩
    let i : Fin (a+b+1) := ⟨a,by omega⟩
    apply List.mem_flatMap.mpr
    refine ⟨i,List.mem_finRange i,?_⟩
    apply List.mem_flatMap.mpr
    refine ⟨A,memA,List.mem_map.mpr ⟨B,?_,rfl⟩⟩
    have diff : a+b-i.val = b := by dsimp [i]; omega
    rw [diff]
    exact memB

theorem five_treeList_complete (T : Tree) (good : valid (Finset.range 5) T) :
    T ∈ treeList [0,1,2,3,4] 4 := by
  have length : (leaves T).length = 5 := by
    rw [← List.toFinset_card_of_nodup good.1,good.2]
    rfl
  have h := treeList_complete [0,1,2,3,4] T good.1 (by
    intro x hx
    have hm : x ∈ (leaves T).toFinset := by simpa using hx
    rw [good.2] at hm
    simp only [Finset.mem_range] at hm
    simp only [List.mem_cons,List.mem_singleton]
    omega)
  simpa only [length] using h

end PendantKernel
