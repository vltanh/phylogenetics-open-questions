module

public import GallCoverage.SeedDefs
public import GallCoverage.Gall

set_option autoImplicit false

@[expose] public section

namespace GallCoverageProof

open GallCoverageDraft Finset

variable {X : Type*} [DecidableEq X]

lemma terminal_mem (L : List X) (h : X) (A : Finset X)
    (ha : A ∈ suffixClusters (L ++ [h])) : h ∈ A := by
  induction L with
  | nil => simp [suffixClusters] at ha
  | cons a L ih =>
    have e : suffixClusters (a :: L ++ [h]) =
        insert ((a :: L ++ [h]).toFinset) (suffixClusters (L ++ [h])) := by
      cases L <;> simp [suffixClusters]
    rw [e] at ha
    rcases mem_insert.mp ha with rfl|h'
    · simp
    exact ih h'

lemma opposite_order (L : List X) (h : X) (fresh : h ∉ L) :
    suffixClusters (h :: L) ≠ suffixClusters (L ++ [h]) ↔ 2 ≤ L.length := by
  cases L with
  | nil => simp
  | cons u L =>
    cases L with
    | nil =>
      simp [suffixClusters]
      ext i
      simp [or_comm]
    | cons v L =>
      let A := (u :: v :: L).toFinset
      have mem : A ∈ suffixClusters (h :: u :: v :: L) := by
        simp [suffixClusters,A]
      refine ⟨fun _ => by simp,fun _ eq => fresh ?_⟩
      exact List.mem_toFinset.mp (terminal_mem _ h A (eq ▸ mem))

/-- `lem:seed` -/
theorem seed_swap {X : Type*} [DecidableEq X]
    (initial : List X) (p h : X) (fp : p ∉ initial) (fh : h ∉ initial)
    (Y : Finset X) :
    seedClusters initial p h Y ≠ seedClusters initial h p Y ↔
      (¬ (h ∈ Y ↔ p ∈ Y)) ∧ 2 ≤ (chosen Y initial).length := by
  have hp : p ∉ chosen Y initial := fun l => fp ((in_chosen ..).mp l).1
  have hh : h ∉ chosen Y initial := fun l => fh ((in_chosen ..).mp l).1
  by_cases ph : p ∈ Y
  · by_cases hy : h ∈ Y
    · have eq := suffix_swap p h (chosen Y initial)
      simpa [seedClusters,chosen,List.filter_append,ph,hy] using eq
    simpa [seedClusters,chosen,List.filter_append,ph,hy] using
      (ne_comm.trans (opposite_order _ p hp))
  by_cases hy : h ∈ Y
  · simpa [seedClusters,chosen,List.filter_append,ph,hy] using opposite_order _ h hh
  simp [seedClusters,chosen,List.filter_append,ph,hy]

/-- `lem:seed` -/
theorem seed_ambiguity {X : Type*} [DecidableEq X] (x p h : X)
    (xp : x ≠ p) (xh : x ≠ h) (ph : p ≠ h) :
    validGall {x,p,h} ⟨h,[x,p],[]⟩ ∧ validGall {x,p,h} ⟨p,[x,h],[]⟩ ∧
    ¬ sameGall ⟨h,[x,p],[]⟩ ⟨p,[x,h],[]⟩ ∧
    ∀ Y : Finset X, seedClusters [x] p h Y = seedClusters [x] h p Y := by
  refine ⟨?_,?_,fun e => ph e.1.symm,?_⟩
  · simp [validGall,xp,xh.symm,ph.symm]
    ext y
    simp
    tauto
  · simp [validGall,xh,xp.symm,ph]
    ext y
    simp
    tauto
  intro Y
  by_contra ne
  have size := ((seed_swap [x] p h (by simp [xp.symm]) (by simp [xh.symm]) Y).mp ne).2
  by_cases m : x ∈ Y <;> simp [chosen,m] at size

/-- `lem:seed` -/
theorem seed_projection_failure :
    seedClusters [0,1] 2 3 {0,1,2,3} = seedClusters [0,1] 3 2 {0,1,2,3} ∧
    seedClusters [0,1] 2 3 {0,1,3} ≠ seedClusters [0,1] 3 2 {0,1,3} := by
  decide

end GallCoverageProof
