module

public import OutgroupRestriction.CardDefs

set_option autoImplicit false

@[expose] public section

namespace OutgroupRestrictionProof
open OutgroupRestriction Finset

/-- `thm:lift`. The observed pairs from a trimmed cluster are precisely
the corresponding trace, even if the whole block disappears. -/
theorem trim_trace {L : Type*} [DecidableEq L] (S A : Finset L) (y : L) :
    incidence (S.erase y) (trimCut S A y) = traceCut S A y := by
  funext u v
  unfold trimCut incidence traceCut
  split
  · rename_i h
    have eq := show (u ∈ A.erase y ↔ u ∈ S.erase y) ∧
        (v ∈ A.erase y ↔ v ∈ S.erase y) by rw [h]; simp
    simp only [mem_erase,notMem_empty] at *
    grind
  simp only [mem_erase]
  grind

/-- `lem:traces`. A surviving row and column recover the lost cluster. -/
theorem decode_traces {L : Type*} (S A : Finset L) (y z t : L)
    (hA : A ⊂ S) (yz : y ≠ z) (ht : t ∈ S) (ty : t ≠ y) (tz : t ≠ z) :
    decodeCut S t (traceCut S A y) (traceCut S A z) = A := by
  classical
  have row (v : L) (hv : v ∈ S) :
      (traceCut S A y t v ∨ traceCut S A z t v) ↔ (t ∈ A ∧ v ∉ A) := by
    unfold traceCut
    grind
  have col (u : L) :
      (traceCut S A y u t ∨ traceCut S A z u t) ↔ (u ∈ A ∧ t ∉ A) := by
    unfold traceCut
    grind
  unfold decodeCut
  by_cases h : t ∈ A
  · obtain ⟨v,hv,na⟩ := exists_of_ssubset hA
    rw [ite_eq_left ⟨v,hv,(row v hv).mpr ⟨h,na⟩⟩]
    ext u
    rw [mem_filter]
    exact ⟨fun e => Classical.byContradiction fun hu => e.2 ((row u e.1).mpr ⟨h,hu⟩),
      fun hu => ⟨hA.1 hu,fun e => ((row u (hA.1 hu)).mp e).2 hu⟩⟩
  rw [ite_eq_right (fun ⟨v,hv,n⟩ => h ((row v hv).mp n).1)]
  ext u
  rw [mem_filter,col]
  exact ⟨fun e => e.2.1,fun hu => ⟨hA.1 hu,hu,h⟩⟩

/-- `lem:traces`. Two distinct deletions determine a proper cluster, including
the empty code for a tree. -/
theorem trace_rigidity {L : Type*} [DecidableEq L] (S A B : Finset L) (y z : L)
    (hs : 3 ≤ S.card) (hA : A ⊂ S) (hB : B ⊂ S) (yz : y ≠ z)
    (hy : traceCut S A y = traceCut S B y) (hz : traceCut S A z = traceCut S B z) :
    A = B := by
  obtain ⟨t,ht⟩ := card_pos.mp (show 0 < (S \ {y,z}).card by
    have h := le_card_sdiff ({y,z} : Finset L) S
    have h' := card_le_two (a:=y) (b:=z)
    omega)
  obtain ⟨ts,tn⟩ := mem_sdiff.mp ht
  simp only [mem_insert,mem_singleton,not_or] at tn
  have a := decode_traces S A y z t hA yz ts tn.1 tn.2
  rw [hy,hz,decode_traces S B y z t hB yz ts tn.1 tn.2] at a
  exact a.symm

/-- `lem:traces`. A single probe can miss a block on the removed pendant edge. -/
theorem one_probe_ambiguous :
    traceCut {0,1,2,3} {0} (0 : ℕ) = traceCut {0,1,2,3} ∅ 0 ∧
    ({0} : Finset ℕ) ≠ ∅ := by
  constructor
  · funext i j
    simp [traceCut]
    grind
  decide

end OutgroupRestrictionProof
