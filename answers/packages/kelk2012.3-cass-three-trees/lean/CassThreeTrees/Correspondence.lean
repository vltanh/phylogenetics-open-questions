module

public import CassThreeTrees.PairCheck
public import CassThreeTrees.Defs
public import CassThreeTrees.Witnesses

@[expose] public section
namespace CassThreeTrees

section

open Finset

theorem seedSlots (s : State) : SameSlots (seed s) (seedDiagram s) := by
  simp [SameSlots,seed,seedDiagram,treeRow,tagsFor,treeEdges]

theorem graftSlots (s : State) (x : Cluster) {q : Profile} {g : Diagram}
    (h : SameSlots q g) :
    SameSlots (graft x s q) (graftDiagram x s g) := by
  obtain ⟨ht,he,hr⟩ := h
  refine ⟨?_,?_,?_⟩
  · simp [graft,graftDiagram,ht]
  · simp [graft,graftDiagram,tagsFor,treeEdges,he]
  · intro r h
    obtain ⟨t,hm,rfl⟩ := List.mem_map.mp h
    simp [graft,treeRow,tagsFor,hr _ hm]

theorem expandSlots (s : State) (d : Deletion) {q : Profile} {g : Diagram}
    (h : SameSlots q g) :
    SameSlots (expansion s d q) (expandDiagram s d g) := by
  unfold expansion expandDiagram
  induction d.later.blocks generalizing q g with
  | nil => exact h
  | cons x xs ih =>
    rw [List.foldl_cons,List.foldl_cons]
    split
    · exact ih h
    · exact ih (graftSlots _ x h)

theorem attachSlots (x i j : Nat) {q : Profile} {g : Diagram}
    (h : SameSlots q g) : SameSlots (attach q x i j) (hang g x i j) := by
  obtain ⟨ht,he,hr⟩ := h
  refine ⟨?_,?_,?_⟩
  · simp [attach,hang,ht]
  · simp [attach,hang,he]
  · intro r h
    obtain ⟨t,hm,ht⟩ := List.mem_flatMap.mp h
    rcases List.mem_cons.mp ht with rfl|ht
    · simp [attach,attachRow,hr _ hm]
    · obtain rfl := List.mem_singleton.mp ht
      simp [attach,attachRow,hr _ hm]

theorem slots_of_raw {p : Policy} {k : Nat} {s : State} {q : Profile} {g : Diagram}
    (h : RawCass p k s q g) : SameSlots q g := by
  induction h with
  | tree => exact seedSlots _
  | grow d i j _ _ _ ih => exact attachSlots _ _ _ (expandSlots _ d ih)

theorem raw_iff_run {p : Policy} {k : Nat} {s : State} {q : Profile} {g : Diagram} :
    RawCass p k s q g ↔ CassRun p k s q g := by
  constructor
  · intro h
    induction h with
    | tree h => exact .tree h
    | @grow k s d q g i j h smaller covers ih =>
      have slots := expandSlots s d (slots_of_raw smaller)
      obtain ⟨hi,hj,hc⟩ := (allowed_rows _ _ _ _ _ slots.2.2).mp covers
      exact .grow d i j h ih hi (by rw [← slots.2.1];exact hj) hc
  · intro h
    induction h with
    | tree h => exact .tree h
    | @grow k s d q g i j h _ hi hj hc ih =>
      have slots := expandSlots s d (slots_of_raw ih)
      exact .grow d i j h ih ((allowed_rows _ _ _ _ _ slots.2.2).mpr
        ⟨hi,by rw [slots.2.1];exact hj,hc⟩)

theorem minimum_budget (p : Policy) :
    (∀ k ≤ 3, ¬∃ q g, CassRun p k initial q g) ∧
    (∃ q, CassRun p 4 initial q finalDiagram) ∧
    cleanCheck finalDiagram 5 finalOrder = true ∧ fullCertificate outNetwork outLeaves 4 := by
  simpa only [raw_iff_run] using first_success_at_four p

def bare : State := ⟨[2,4,8,32,64,128],[2,14,12,224,128,96,4,32],false⟩
def dummy : Deletion := ⟨0,bare⟩
def laterFive : Deletion := ⟨16,{bare with forceDummy := true}⟩
def underDummy := attach (seed bare) 0 1 3
def dummyGraph := hang (seedDiagram bare) 0 1 3
def underFive := attach underDummy 16 5 15
def secondGraph := hang dummyGraph 16 5 15

set_option maxHeartbeats 4000000
set_option maxRecDepth 6000

theorem below_five (small : Bool) : RawCass ⟨small,true⟩ 2 skipped.later underFive secondGraph := by
  have h : RawCass ⟨small,true⟩ 1 laterFive.later underDummy dummyGraph := by
    apply RawCass.grow dummy 1 3 _ (.tree (by decide +kernel))
    · apply allowed_iff.mpr
      decide +kernel
    · cases small <;> decide +kernel
  apply RawCass.grow laterFive 5 15 _ h
  · apply allowed_iff.mpr
    decide +kernel
  · cases small <;> decide +kernel

theorem one_skip :
    (∀ p, skipped ∉ choices p 2 initial) ∧
    (∀ small, skipWitness ⟨small,true⟩) := by
  constructor
  · rintro ⟨_|_,_|_⟩ <;> decide +kernel
  · intro small
    refine ⟨underFive,secondGraph,0,15,raw_iff_run.mp (below_five small),
      by decide,by decide +kernel,?_,?_⟩
    · have t := (slots_of_raw (below_five small)).2.2
      have h : (0,15) ∈ allowed underFive 1 (marks initial.need) := by
        apply allowed_iff.mpr
        decide +kernel
      exact ((allowed_rows underFive 1 initial.need 0 15 t).mp h).2.2
    · dsimp only
      simp only [← Array.toList_inj]
      decide +kernel

theorem search_iff {p : Policy} {k : Nat} {s : State} {q : Profile} :
    q ∈ search (choices p) k s ↔ ∃ g, CassRun p k s q g := by
  constructor
  · intro h
    induction k generalizing q s with
    | zero =>
      rw [search] at h
      split at h
      · obtain rfl := List.mem_singleton.mp h
        exact ⟨_,.tree (by assumption)⟩
      · contradiction
    | succ k ih =>
      rw [search] at h
      obtain ⟨d,hd,h⟩ := List.mem_flatMap.mp h
      obtain ⟨t,ht,h⟩ := List.mem_flatMap.mp h
      obtain ⟨⟨i,j⟩,valid,rfl⟩ := List.mem_map.mp h
      obtain ⟨g,hg⟩ := ih ht
      exact ⟨_,raw_iff_run.mp (.grow d i j hd (raw_iff_run.mpr hg) valid)⟩
  · rintro ⟨_,hg⟩
    exact raw_mem (raw_iff_run.mpr hg)

end

end CassThreeTrees
