module
public import QuartetApprox.TreeWordLocalCollectionData
public import QuartetApprox.TreeWordTemplateBelow
@[expose] public section
namespace QuartetApprox.TreeWordLocalCollection
open TreeWordTemplate

def actualEdge {b : Nat} (anchor : Fin b → Nat) (t : Tree Nat) (i : Fin (edgeNames t).length) : Finset Nat :=
  (edgeAt t i).image (anchorLabel anchor)

theorem actualEdge_injective {b : Nat} (anchor : Fin b → Nat) (hi : Function.Injective anchor)
    (t : Tree Nat) (valid : onLabels b t) : Function.Injective (actualEdge anchor t) := by
  intro i j heq
  have hG : clade t⊆Finset.range b := by rw [clade_onLabels b t valid]
  have hsame := (image_eq_iff (Finset.range b) (anchorLabel anchor) (anchor_faithful anchor hi)
    (edgeAt t i) (edgeAt t j) ((edgeName_subset t _ (edgeAt_mem t i)).trans hG)
    ((edgeName_subset t _ (edgeAt_mem t j)).trans hG)).mp heq
  exact Fin.ext ((edgeNames_nodup t (nodup_onLabels b t valid)).getElem_inj_iff.mp hsame)

theorem actualEdge_exists {b : Nat} (anchor : Fin b → Nat) (t : Tree Nat) (e : Finset Nat)
    (he : e∈edgeNames (rename (anchorLabel anchor) t)) :
    ∃ i : Fin (edgeNames t).length,actualEdge anchor t i=e := by
  rw [edgeNames_rename,List.mem_map] at he
  obtain ⟨q,hq,rfl⟩ := he
  obtain ⟨i,hi,heq⟩ := List.mem_iff_getElem.mp hq
  exact ⟨⟨i,hi⟩,by simpa only [actualEdge,edgeAt,heq]⟩

noncomputable def localFamily {b : Nat} (anchor : Fin b → Nat) (t : Tree Nat)
    (N : Fin (edgeNames t).length → Tree Nat) : Finset Nat → Tree Nat :=
  Function.extend (actualEdge anchor t) N (fun _ => .tip 0)

theorem localFamily_at {b : Nat} (anchor : Fin b → Nat) (hi : Function.Injective anchor)
    (t : Tree Nat) (valid : onLabels b t) (N : Fin (edgeNames t).length → Tree Nat)
    (i : Fin (edgeNames t).length) : localFamily anchor t N (actualEdge anchor t i)=N i :=
  (actualEdge_injective anchor hi t valid).extend_apply N (fun _ => .tip 0) i

/-- The literal accumulated word is the installer's original preorder
array, including the actual runtime anchor edge names. -/
theorem storedWords_family {b : Nat} (anchor : Fin b → Nat) (hi : Function.Injective anchor)
    (t : Tree Nat) (valid : onLabels b t) (N : Fin (edgeNames t).length → Tree Nat) :
    storedWords (List.finRange (edgeNames t).length).reverse N=
      encodeWords ((edgeNames t).map (fun e => outputCode (localFamily anchor t N (e.image (anchorLabel anchor))))) := by
  rw [storedWords_complete]
  conv_rhs => rw [← map_edgeAt t,List.map_map]
  congr 1
  apply List.map_congr_left
  intro i _
  change outputCode (N i)=outputCode (localFamily anchor t N (actualEdge anchor t i))
  rw [localFamily_at anchor hi t valid N i]

theorem localFamily_spec {b : Nat} (anchor : Fin b → Nat) (hi : Function.Injective anchor)
    (t : Tree Nat) (valid : onLabels b t) (N : Fin (edgeNames t).length → Tree Nat)
    (property : Finset Nat → Tree Nat → Prop)
    (spec : ∀ i,property (actualEdge anchor t i) (N i)) :
    ∀ e∈edgeNames (rename (anchorLabel anchor) t),property e (localFamily anchor t N e) := by
  intro e he
  obtain ⟨i,rfl⟩ := actualEdge_exists anchor t e he
  rw [localFamily_at anchor hi t valid N i]
  exact spec i

end QuartetApprox.TreeWordLocalCollection
