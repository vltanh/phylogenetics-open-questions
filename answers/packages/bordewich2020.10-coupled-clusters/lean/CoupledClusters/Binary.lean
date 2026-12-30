module

public import CoupledClusters.Template

set_option autoImplicit false

@[expose] public section

namespace CoupledClustersChallenge
open CoupledClusters
noncomputable section
open Finset
open scoped Classical

variable {P : Profile} {K : Template} {t : Row}
variable {i j k c d x : ℕ} {a b z : V} {U S B D E J : Finset V} {F : Family}

def Next (F : Family) (D E : Finset V) : Prop :=
  E ⊂ D ∧ ∀ B ∈ F, E ⊂ B → B ⊆ D → B = D

lemma next_exists (f : Forked S F) (he : E ∈ F) (ne : E ≠ S) :
    ∃ D ∈ F, Next F D E := by
  let T := F.filter (fun D => E ⊂ D)
  have hs : S ∈ T := mem_filter.mpr ⟨f.root,
    Finset.ssubset_iff_subset_ne.mpr ⟨(f.parts E he).2,ne⟩⟩
  obtain ⟨D,h,min⟩ := exists_min_image T card ⟨_,hs⟩
  refine ⟨D,(mem_filter.mp h).1,(mem_filter.mp h).2,?_⟩
  intro B hb lt sub
  exact eq_of_subset_of_card_le sub (min B (mem_filter.mpr ⟨hb,lt⟩))

lemma next_unique (f : Forked S F) (he : E ∈ F) (hd : D ∈ F) (hj : J ∈ F)
    (d : Next F D E) (j : Next F J E) : D = J := by
  obtain ⟨u,hu⟩ := (f.parts _ he).1
  rcases f.nested _ hd _ hj with dis|sub|sub
  · exact (disjoint_left.mp dis (d.1.1 hu) (j.1.1 hu)).elim
  · exact j.2 D hd d.1 sub
  exact (d.2 J hj j.1 sub).symm

lemma next_split (f : Forked S F) (he : E ∈ F) (hj : J ∈ F)
    (dis : Disjoint E J) (eq : E ∪ J = D) : Next F D E := by
  refine ⟨child_small dis eq (f.parts _ hj).1,?_⟩
  intro B hb lt sub
  have meet : ¬ Disjoint B J := by
    intro d
    apply lt.2
    intro a ha
    exact (mem_union.mp (show a ∈ E ∪ J from eq.symm ▸ sub ha)).resolve_right
      (fun m => disjoint_left.mp d ha m)
  have m := (f.nested _ hb _ hj).resolve_left meet
  obtain ⟨u,hu⟩ := (f.parts _ he).1
  have right := m.resolve_left (fun l => disjoint_left.mp dis hu (l (lt.1 hu)))
  exact Subset.antisymm sub (eq ▸ union_subset lt.1 right)

lemma next_cases (f : Forked S F) (he : E ∈ F) (hj : J ∈ F)
    (dis : Disjoint E J) (eq : E ∪ J = D) (hb : B ∈ F) (p : Next F D B) :
    B = E ∨ B = J := by
  have test {A} (ha : A ∈ F) (ne : A ⊂ D) (incl : B ⊆ A) : B = A := by
    by_contra no
    exact ne.2 ((p.2 _ ha (Finset.ssubset_iff_subset_ne.mpr ⟨incl,no⟩) ne.1).symm.subset)
  have left := child_small dis eq (f.parts _ hj).1
  have right := child_small dis.symm ((union_comm _ _).trans eq) (f.parts _ he).1
  rcases f.nested _ hb _ he with d|l|l
  · exact Or.inr (test hj right (fun x hx =>
      (mem_union.mp (show x ∈ E ∪ J from eq.symm ▸ p.1.1 hx)).resolve_left
        (fun m => disjoint_left.mp d hx m)))
  · exact Or.inl (test he left l)
  rcases f.nested _ hb _ hj with d|r|r
  · exact Or.inl (test he left (fun x hx =>
      (mem_union.mp (show x ∈ E ∪ J from eq.symm ▸ p.1.1 hx)).resolve_right
        (fun m => disjoint_left.mp d hx m)))
  · exact Or.inr (test hj right r)
  exact (p.1.2 (eq ▸ union_subset l r)).elim

end
end CoupledClustersChallenge
