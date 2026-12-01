module
public import QuartetApprox.TreeWordBackboneAnchors
@[expose] public section
namespace QuartetApprox.TreeWordBackbone
open TreeWordTemplate

/-- Every original good-backbone/correction witness occurs in the static
b-template family and in the literal n-range anchor tuple enumeration.
No comparator tree or inverse-label computation is supplied to the machine. -/
theorem enumerated_fixed_witness (n b R : Nat) (hb : 2≤b) (hn : 2*b≤n)
    (t : Tree Nat) (valid : onLabels n t) (data : Profile) (C : ℚ)
    (density : (score 3 n data t : ℚ)≤C*(n:ℚ)^2) (rounding : 12*(b:ℚ)^2*C≤R) :
    ∃ a : Fin b → Nat,StrictMono a ∧ (∀ i,a i<n) ∧
      List.ofFn a∈TreeWordEnumerate.tuples (List.replicate b n) ∧
      ∃ T∈backboneTrees (List.range b) b,onLabels b T ∧
        prune (fun x => decide (x∈(List.ofFn a).toFinset)) t=some (rename (anchorLabel a) T) ∧
        (∀ e∈edgeNames (rename (anchorLabel a) T),
          (attachmentGroup (List.ofFn a).toFinset t e).card≤4*((n+b-1)/b)) ∧
        ∃ edits∈correctionEdits (Finset.range n\(List.ofFn a).toFinset) (edgeNames (rename (anchorLabel a) T)) R,
          ∀ x∈Finset.range n\(List.ofFn a).toFinset,
            patchPlacement (predict data (rename (anchorLabel a) T)) edits x=
              truePlace (List.ofFn a).toFinset x t := by
  obtain ⟨anchors,hanchors,B,_hB,hprune,hgroups,edits,hedits,hexact⟩ :=
    enumerated_backbone_witness n b R hb hn t valid data C density rounding
  have hchoice := (mem_choose b (List.range n) anchors).mp hanchors
  have unique : anchors.Nodup := (List.nodup_range : (List.range n).Nodup).sublist hchoice.1
  let A := anchors.toFinset
  have subset : A⊆Finset.range n := by
    intro x hx
    exact Finset.mem_range.mpr (List.mem_range.mp (hchoice.1.subset (List.mem_toFinset.mp hx)))
  have card : A.card=b := by
    rw [List.toFinset_card_of_nodup unique]
    exact hchoice.2
  have all : clade B=A := by
    rw [clade_of_prune A t B hprune,clade_onLabels n t valid]
    exact Finset.inter_eq_left.mpr subset
  have bUnique : (labels B).Nodup := prune_nodup _ t B (nodup_onLabels n t valid) hprune
  obtain ⟨a,ordered,bounded,sorted,tuple,T,hT,tValid,renamed,_clade⟩ :=
    complete n A card subset B (labels_perm_sort A B bUnique all)
  have set : (List.ofFn a).toFinset=A := by rw [sorted]; simp
  refine ⟨a,ordered,bounded,tuple,T,hT,tValid,?_⟩
  have packet : prune (fun x => decide (x∈A)) t=some B ∧
      (∀ e∈edgeNames B,(attachmentGroup A t e).card≤4*((n+b-1)/b)) ∧
      ∃ edits∈correctionEdits (Finset.range n\A) (edgeNames B) R,
        ∀ x∈Finset.range n\A,patchPlacement (predict data B) edits x=truePlace A x t :=
    ⟨hprune,hgroups,edits,hedits,hexact⟩
  simpa only [set,renamed] using packet

end QuartetApprox.TreeWordBackbone
