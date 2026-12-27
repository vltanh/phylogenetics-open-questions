module
public import QuartetApprox.TreeWordBackboneCompression
public import QuartetApprox.TreeWordEnumerateTuples
@[expose] public section
namespace QuartetApprox.TreeWordBackbone
open TreeWordTemplate

theorem anchor_set (A : Finset Nat) {b : Nat} (card : A.card=b) :
    (List.ofFn (anchor A card)).toFinset=A := by rw [anchorList]; simp

theorem anchor_tuple_bounded (n : Nat) (A : Finset Nat) {b : Nat} (card : A.card=b)
    (subset : A⊆Finset.range n) :
    TreeWordEnumerate.Bounded (List.ofFn (anchor A card)) (List.replicate b n) := by
  apply List.forall₂_iff_get.mpr
  refine ⟨by simp,?_⟩
  intro i hi hj
  have hib : i<b := by simpa only [List.length_ofFn] using hi
  simpa [List.get_eq_getElem] using anchor_lt n A card subset ⟨i,hib⟩

theorem anchor_tuple_mem (n : Nat) (A : Finset Nat) {b : Nat} (card : A.card=b)
    (subset : A⊆Finset.range n) :
    List.ofFn (anchor A card)∈TreeWordEnumerate.tuples (List.replicate b n) :=
  (TreeWordEnumerate.mem_tuples _ _).mpr (anchor_tuple_bounded n A card subset)

theorem anchor_choose (n : Nat) (A : Finset Nat) {b : Nat} (card : A.card=b)
    (subset : A⊆Finset.range n) : List.ofFn (anchor A card)∈choose b (List.range n) := by
  rw [anchorList]
  apply (mem_choose b _ _).mpr
  have sub : A.sort (·≤·) ⊆ List.range n := by
    intro x hx
    have hxA : x∈A := by simpa only [Finset.mem_sort] using hx
    exact List.mem_range.mpr (Finset.mem_range.mp (subset hxA))
  refine ⟨List.sublist_of_subperm_of_pairwise (List.subperm_of_subset (Finset.sort_nodup _ _) sub)
    (Finset.pairwise_sort _ _) ?_,by simp [card]⟩
  exact List.pairwise_lt_range.imp (fun h => Nat.le_of_lt h)

theorem renamed_clade (A : Finset Nat) {b : Nat} (card : A.card=b) (B : Tree Nat)
    (valid : (labels B).Perm (A.sort (·≤·))) :
    clade (rename (anchorLabel (anchor A card)) (template A B))=A := by
  rw [template_rename A card B valid]
  ext x
  rw [mem_clade]
  simpa only [Finset.mem_sort] using valid.mem_iff (a := x)

/-- A concrete actual anchor backbone occurs in the fixed b-template family
and in the literal n^b tuple loops, with its exact labels and shape. -/
theorem complete (n : Nat) (A : Finset Nat) {b : Nat} (card : A.card=b)
    (subset : A⊆Finset.range n) (B : Tree Nat) (valid : (labels B).Perm (A.sort (·≤·))) :
    ∃ a : Fin b → Nat,StrictMono a ∧ (∀ i,a i<n) ∧ List.ofFn a=A.sort (·≤·) ∧
      List.ofFn a∈TreeWordEnumerate.tuples (List.replicate b n) ∧
      ∃ T∈backboneTrees (List.range b) b,onLabels b T ∧
        rename (anchorLabel a) T=B ∧ clade (rename (anchorLabel a) T)=A := by
  refine ⟨anchor A card,anchor_strictMono A card,anchor_lt n A card subset,anchorList A card,
    anchor_tuple_mem n A card subset,template A B,template_mem A card B valid,
    template_valid A card B valid,template_rename A card B valid,renamed_clade A card B valid⟩

end QuartetApprox.TreeWordBackbone
