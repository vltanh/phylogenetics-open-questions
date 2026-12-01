module
public import QuartetApprox.TreeWordTemplateMatching
public import QuartetApprox.TreeEnumeration
@[expose] public section
namespace QuartetApprox.TreeWordBackbone
open TreeWordTemplate

/-- The literal increasing b-anchor tuple, in sorted original-label order. -/
def anchor (A : Finset Nat) {b : Nat} (card : A.card=b) : Fin b → Nat := A.orderEmbOfFin card

/-- Proof-side compression uses the actual sorted anchor list position.
The uniform algorithm enumerates fixed templates; it does not need to run
this inverse on an unknown comparator backbone. -/
def compress (A : Finset Nat) (x : Nat) : Nat := (A.sort (·≤·)).idxOf x

theorem anchor_strictMono (A : Finset Nat) {b : Nat} (card : A.card=b) : StrictMono (anchor A card) :=
  (A.orderEmbOfFin card).strictMono

theorem anchor_mem (A : Finset Nat) {b : Nat} (card : A.card=b) (i : Fin b) : anchor A card i∈A :=
  Finset.orderEmbOfFin_mem A card i

theorem anchor_lt (n : Nat) (A : Finset Nat) {b : Nat} (card : A.card=b)
    (subset : A⊆Finset.range n) (i : Fin b) : anchor A card i<n :=
  Finset.mem_range.mp (subset (anchor_mem A card i))

theorem anchorList (A : Finset Nat) {b : Nat} (card : A.card=b) :
    List.ofFn (anchor A card)=A.sort (·≤·) := by
  apply List.ext_getElem
  · simp [card]
  · intro i hi hj
    simp only [List.getElem_ofFn,anchor,Finset.orderEmbOfFin_apply,Fin.getElem_fin]

theorem compress_at (A : Finset Nat) {b : Nat} (card : A.card=b) (i : Fin b) :
    compress A (anchor A card i)=i.val := by
  have hi : i.val<(A.sort (·≤·)).length := by simpa only [Finset.length_sort,card] using i.isLt
  have h := List.get_idxOf (Finset.sort_nodup A (·≤·)) ⟨i.val,hi⟩
  simpa only [compress,anchor,Finset.orderEmbOfFin_apply,List.get_eq_getElem,Fin.getElem_fin] using h

theorem expand_compress (A : Finset Nat) {b : Nat} (card : A.card=b) (x : Nat) (hx : x∈A) :
    anchorLabel (anchor A card) (compress A x)=x := by
  obtain ⟨i,hi⟩ := (A.orderIsoOfFin card).surjective ⟨x,hx⟩
  have same : anchor A card i=x := congrArg Subtype.val hi
  rw [← same,compress_at]
  exact anchorLabel_at (anchor A card) i

theorem compress_sort (A : Finset Nat) {b : Nat} (card : A.card=b) :
    (A.sort (·≤·)).map (compress A)=List.range b := by
  apply List.ext_getElem
  · simp [card]
  · intro i hi hj
    have hib : i<b := by simpa only [List.length_range] using hj
    simpa only [List.getElem_map,List.getElem_range,anchor,Finset.orderEmbOfFin_apply,Fin.getElem_fin] using compress_at A card ⟨i,hib⟩

theorem rename_comp (g f : Nat → Nat) (t : Tree Nat) :
    rename g (rename f t)=rename (fun x => g (f x)) t := by
  induction t with
  | tip x => rfl
  | fork l r hl hr => simp only [rename_fork,hl,hr]

theorem rename_fixed (g : Nat → Nat) (t : Tree Nat) (fixed : ∀ x∈labels t,g x=x) : rename g t=t := by
  induction t with
  | tip x => simp [fixed x (by simp [labels])]
  | fork l r hl hr =>
    rw [rename_fork,hl (fun x hx => fixed x (List.mem_append_left _ hx)),
      hr (fun x hx => fixed x (List.mem_append_right _ hx))]

end QuartetApprox.TreeWordBackbone
