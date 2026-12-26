module
public import PendantKernel.ForkFacts
@[expose] public section
namespace PendantKernel

def anchorTaxa : Finset Nat := Finset.range 4

def sharpPartner (t : Finset Nat) : Nat :=
  if t = {0,1,2} then 0 else if t = {0,1,3} then 0 else if t = {0,2,3} then 2 else 1

theorem sharpPartner_mem : ∀ t ∈ anchorTaxa.powersetCard 3, sharpPartner t ∈ t := by
  decide +kernel

noncomputable def sharpCompletion (M : Finset Nat) (base : Table) : Table := fun q =>
  if q = anchorTaxa then {0,1}
  else if (q ∩ M).card = 1 then {rep (q ∩ M),sharpPartner (q\M)} else base q

theorem rep_singleton (x : Nat) : rep {x} = x :=
  Finset.mem_singleton.mp (rep_mem {x} (by simp))

theorem sharpCompletion_many (M : Finset Nat) (base : Table) (dis : Disjoint M anchorTaxa)
    (q : Finset Nat) (many : 2 ≤ (q ∩ M).card) : sharpCompletion M base q = base q := by
  have ne : q ≠ anchorTaxa := by
    intro heq
    have empty : anchorTaxa ∩ M = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro x hx
      exact Finset.disjoint_left.mp dis (Finset.mem_inter.mp hx).2 (Finset.mem_inter.mp hx).1
    rw [heq,empty] at many
    simp at many
  have notOne : (q ∩ M).card ≠ 1 := by omega
  simp only [sharpCompletion,if_neg ne,if_neg notOne]

theorem sharpCompletion_one (M : Finset Nat) (base : Table) (dis : Disjoint M anchorTaxa)
    (a x y z : Nat) (ha : a ∈ M) (hx : x ∈ anchorTaxa) (hy : y ∈ anchorTaxa) (hz : z ∈ anchorTaxa) :
    sharpCompletion M base {a,x,y,z} = {a,sharpPartner {x,y,z}} := by
  have aOut : a ∉ anchorTaxa := fun h => Finset.disjoint_left.mp dis ha h
  have xOut : x ∉ M := fun h => Finset.disjoint_left.mp dis h hx
  have yOut : y ∉ M := fun h => Finset.disjoint_left.mp dis h hy
  have zOut : z ∉ M := fun h => Finset.disjoint_left.mp dis h hz
  have ne : ({a,x,y,z} : Finset Nat) ≠ anchorTaxa := by
    intro h
    exact aOut (h ▸ (show a ∈ ({a,x,y,z} : Finset Nat) by simp))
  have inter : ({a,x,y,z} : Finset Nat) ∩ M = {a} := by
    ext v
    simp only [Finset.mem_inter,Finset.mem_insert,Finset.mem_singleton]
    aesop
  have diff : ({a,x,y,z} : Finset Nat)\M = {x,y,z} := by
    ext v
    simp only [Finset.mem_sdiff,Finset.mem_insert,Finset.mem_singleton]
    aesop
  simp only [sharpCompletion,if_neg ne,inter,Finset.card_singleton,ite_true,rep_singleton,diff]

theorem sharpCompletion_wellFormed (M : Finset Nat) (base : Table)
    (dis : Disjoint M anchorTaxa) (wf : wellFormed (M ∪ anchorTaxa) base) :
    wellFormed (M ∪ anchorTaxa) (sharpCompletion M base) := by
  classical
  intro q hq
  obtain ⟨qsub,qcard⟩ := Finset.mem_powersetCard.mp hq
  by_cases anchor : q = anchorTaxa
  · subst q
    simp only [sharpCompletion,eq_self_iff_true,ite_true]
    constructor
    · have small : ({0,1} : Finset Nat) ⊆ anchorTaxa := by decide +kernel
      exact small
    · decide
  by_cases one : (q ∩ M).card = 1
  · obtain ⟨a,ha⟩ := Finset.card_eq_one.mp one
    have aInter : a ∈ q ∩ M := by rw [ha]; simp
    have aM := (Finset.mem_inter.mp aInter).2
    have aq := (Finset.mem_inter.mp aInter).1
    have outsideSub : q\M ⊆ anchorTaxa := by
      intro x hx
      obtain ⟨hxq,hxM⟩ := Finset.mem_sdiff.mp hx
      exact (Finset.mem_union.mp (qsub hxq)).resolve_left hxM
    have outsideCard : (q\M).card = 3 := by
      rw [Finset.card_sdiff,Finset.inter_comm M q,one,qcard]
    have pMem := sharpPartner_mem (q\M) (Finset.mem_powersetCard.mpr ⟨outsideSub,outsideCard⟩)
    have pQ := (Finset.mem_sdiff.mp pMem).1
    have pNotM := (Finset.mem_sdiff.mp pMem).2
    have ap : a ≠ sharpPartner (q\M) := fun h => pNotM (h ▸ aM)
    simp only [sharpCompletion,if_neg anchor,if_pos one,ha,Finset.card_singleton,rep_singleton,ite_true]
    constructor
    · simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]
      exact ⟨aq,pQ⟩
    · simp [ap]
  · simpa only [sharpCompletion,if_neg anchor,if_neg one] using wf q
      (Finset.mem_powersetCard.mpr ⟨qsub,qcard⟩)

end PendantKernel
