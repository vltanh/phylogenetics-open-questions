module
public import PendantKernel.TreeBasics
@[expose] public section
namespace PendantKernel

/-- All ordered binary trees with n+1 distinct leaves selected from V. -/
def treeEnum (V : Finset Nat) (n : Nat) : Finset Tree :=
  match n with
  | 0 => V.image Tree.tip
  | n+1 => ((Finset.univ : Finset (Fin (n+1))).biUnion (fun i =>
      ((treeEnum V i.val) ×ˢ (treeEnum V (n-i.val))).image
        (fun p => Tree.fork p.1 p.2))).filter (fun T => (leaves T).Nodup)
termination_by n
decreasing_by all_goals omega

theorem treeEnum_complete (V : Finset Nat) (T : Tree) (nd : (leaves T).Nodup)
    (sub : (leaves T).toFinset ⊆ V) : T ∈ treeEnum V ((leaves T).length-1) := by
  induction T with
  | tip x =>
    simp only [leaves,List.length_singleton,Nat.sub_self,treeEnum]
    apply Finset.mem_image.mpr
    exact ⟨x,sub (by simp [leaves]),rfl⟩
  | fork A B hA hB =>
    have nds := List.nodup_append.mp nd
    have subA : (leaves A).toFinset ⊆ V := by
      intro x hx; exact sub (by simp [leaves,hx])
    have subB : (leaves B).toFinset ⊆ V := by
      intro x hx; exact sub (by simp [leaves,hx])
    have memA := hA nds.1 subA
    have memB := hB nds.2.1 subB
    have posA : 0 < (leaves A).length := List.length_pos_iff.mpr (leaves_nonempty A)
    have posB : 0 < (leaves B).length := List.length_pos_iff.mpr (leaves_nonempty B)
    let a := (leaves A).length-1
    let b := (leaves B).length-1
    have nEq : (leaves (.fork A B)).length-1 = (a+b)+1 := by simp only [leaves,List.length_append]; dsimp [a,b]; omega
    rw [nEq,treeEnum]
    apply Finset.mem_filter.mpr
    refine ⟨?_,nd⟩
    let i : Fin (a+b+1) := ⟨a,by omega⟩
    apply Finset.mem_biUnion.mpr
    refine ⟨i,Finset.mem_univ _,?_⟩
    apply Finset.mem_image.mpr
    refine ⟨(A,B),Finset.mem_product.mpr ⟨memA,?_⟩,rfl⟩
    have diff : a+b-i.val = b := by dsimp [i]; omega
    rw [diff]
    exact memB

theorem treeEnum_complete_valid (V : Finset Nat) (T : Tree) (good : valid V T) :
    T ∈ treeEnum V (V.card-1) := by
  have length : (leaves T).length = V.card := by
    rw [← good.2,List.toFinset_card_of_nodup good.1]
  rw [← length]
  exact treeEnum_complete V T good.1 (by rw [good.2])

end PendantKernel
