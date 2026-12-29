module

public import FoldingGap.Inverse

@[expose] public section

noncomputable section
namespace FoldingGap
open Finset
open scoped Classical BigOperators

namespace Valid

variable {V S : Type} {N : Graph V S} {u v w : V} {a b : S}

variable [Fintype V] [Fintype S]

theorem readback_arc (ok : Valid N) (term : Terminal N) (x y : ok.openTree.Code) :
    Arc ok.openTree.network x y ↔ Arc N (ok.readback x) (ok.readback y) := by
  have top : ok.readback ok.openTree.entry = N.top := by
    rw [Gene.entry_eq (ok.open_good term)]
    rfl
  have inj := ok.readback_inj term
  cases x with
  | plant =>
    rw [Gene.arc, Gene.next, mem_singleton, readback,ok.root_to,← top,inj.eq_iff]
  | tip a =>
    rw [Gene.arc,Gene.next,readback]
    simp [Arc,ok.leaf_children]
  | joint s =>
    have hy := (ok.open_gate term s.val).mp s.property
    obtain ⟨a,h⟩ := term (sire N s.val) hy
    have ea : a = s.val := by
      apply ok.leaf_injective
      have p := ok.sire_arc (a := s.val)
      symm
      simpa [Arc,h] using p
    subst a
    rw [Gene.arc,Gene.next,mem_singleton,readback]
    change _ ↔ ok.readback y ∈ N.children (sire N s.val)
    rw [h,List.mem_singleton]
    exact (inj.eq_iff (a := y) (b := .tip s.val)).symm
  | node i =>
    constructor
    · intro e
      rw [Gene.arc,Gene.next,mem_union] at e
      rcases e with e|e
      · obtain ⟨j,h,rfl⟩ := mem_image.mp e
        apply ok.branch_iff.mp
        apply (ok.openTree.internal i j).mp
        rw [Gene.arc,Gene.next,mem_union]
        exact Or.inl (mem_image_of_mem _ h)
      · obtain ⟨a,h,rfl⟩ := mem_image.mp e
        rw [ok.readback_gate term]
        exact (ok.port_iff term).mp (mem_filter.mp h).2
    · intro e
      rcases ok.classify_child term i.val.property e with t|⟨a,ha⟩
      · let v : Trunk N := ⟨ok.readback y,t⟩
        let j : ok.openTree.Core := ⟨v,ok.color_live term v⟩
        have eq : y = .node j := inj rfl
        rw [eq,Gene.internal]
        exact ok.branch_iff.mpr e
      · have eq : y = ok.openTree.gate a := inj (ha.trans (ok.readback_gate term a).symm)
        rw [eq,Gene.exposed]
        rw [ha] at e
        exact (ok.port_iff term).mpr e

theorem open_matches (ok : Valid N) (term : Terminal N) :
    Matches ok.openTree.network N :=
  ⟨Equiv.ofBijective ok.readback ⟨ok.readback_inj term,ok.reaches_all term⟩,
    rfl, fun _ => rfl,ok.readback_arc term⟩


end Valid

end FoldingGap
