module

public import SignedParsimony.Tables

set_option autoImplicit false

@[expose] public section

namespace SignedParsimony

open Finset Relation
open scoped Classical

variable {N : Network} {v h a b : ℕ} {label : Character}

lemma state_cases (ha : a ∈ binaryStates) : a = 0 ∨ a = 1 := by simpa [binaryStates] using ha

lemma copy_support (s : SemiSimplex N) (hh : h ∈ N.reticulations)
    (a b : ℕ) (C : Finset ℕ) (ne : C.Nonempty) (sub : C ⊆ binaryStates)
    (cover : ∀ v ∈ pendant N h, v ∈ N.leaves → label v ∈ C) :
    ∃ A, pendantFeasible N binaryStates label h A ∧
      pendantCost N h a b A = (C \ {a,b}).card := by
  let A := fun v => if v ∈ N.leaves then ({label v} : Finset ℕ) else C
  have start : A h = C := ite_eq_right (retic_internal s.1.1 hh)
  have fits (v) (hv : v ∈ pendant N h) : A v ⊆ C := by
    unfold A
    split
    · exact singleton_subset_iff.mpr (cover _ hv ‹_›)
    exact Subset.refl _
  have source (v) (hv : v ∈ (pendant N h).erase h) :
      ∃ u, N.parents v = {u} ∧ A u = C := by
    obtain ⟨u,_,e⟩ := pendant_parent s.1.1 hv
    have f : (u,v) ∈ N.arcs := parent_iff.mp (e.symm ▸ mem_singleton_self _)
    exact ⟨u,e,ite_eq_right (source_internal f)⟩
  refine ⟨A,⟨?_,?_,?_,?_⟩,?_⟩
  · rw [start]
    exact (card_le_card sub).trans card_le_two
  · intro v hv
    refine ⟨?_,(fits _ hv).trans sub⟩
    unfold A
    split
    · exact singleton_nonempty _
    exact ne
  · exact fun _ _ hv => ite_eq_left hv
  · intro v hv
    obtain ⟨u,e,k⟩ := source _ hv
    rw [e,sum_singleton,k]
    exact card_le_card (fits _ (mem_erase.mp hv).2)
  rw [pendantCost,start]
  suffices (∑ v ∈ (pendant N h).erase h, charge N A v) = 0 by rw [this,add_zero]
  refine sum_eq_zero ?_
  intro v hv
  obtain ⟨u,e,k⟩ := source _ hv
  rw [charge,incoming,e,singleton_biUnion,k,card_eq_zero,sdiff_eq_empty_iff_subset]
  exact fits _ (mem_erase.mp hv).2

lemma missing_state_cost (bin : N.Binary) (hh : h ∈ N.reticulations)
    {A : Lineage} (p : pendantFeasible N binaryStates label h A)
    (zero : pendantCost N h a b A = 0) (hv : v ∈ pendant N h) (hl : v ∈ N.leaves) :
    label v ∈ ({a,b} : Finset ℕ) := by
  have hp := (mem_filter.mp hv).2
  obtain ⟨hz,hs⟩ := Nat.add_eq_zero_iff.mp zero
  have h0 := sum_eq_zero_iff.mp hs
  suffices sub : A v ⊆ {a,b} by
    exact sub ((p.2.2.1 _ hv hl).symm ▸ mem_singleton_self _)
  clear hv hl
  induction hp with
  | refl => exact sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp hz)
  | @tail u v q e ih =>
    have ne : v ≠ h := fun he => e.2 (he.symm ▸ hh)
    have hm : v ∈ (pendant N h).erase h :=
      mem_erase.mpr ⟨ne,mem_filter.mpr ⟨target_in e.1,.tail q e⟩⟩
    have hc := h0 _ hm
    rw [charge,incoming,tree_parent bin e,singleton_biUnion,card_eq_zero,
      sdiff_eq_empty_iff_subset] at hc
    exact hc.trans ih

lemma binary_witness (s : SemiSimplex N) (hh : h ∈ N.reticulations)
    (valid : ∀ v ∈ N.leaves, label v ∈ binaryStates)
    (ha : a ∈ binaryStates) (hb : b ∈ binaryStates) :
    ∃ A, pendantFeasible N binaryStates label h A ∧
      pendantCost N h a b A = binaryTable N label h a b := by
  unfold binaryTable hasColor
  split
  next same =>
    subst b
    split
    next yes =>
      obtain ⟨A,p,c⟩ := copy_support s hh a a binaryStates ⟨a,ha⟩ (Subset.refl _)
        (fun _ _ hl => valid _ hl)
      refine ⟨A,p,c.trans ?_⟩
      rcases state_cases ha with rfl|rfl <;> decide
    next no =>
      have cover (v) (hv : v ∈ pendant N h) (hl : v ∈ N.leaves) :
          label v ∈ ({a} : Finset ℕ) := by
        have ne : label v ≠ 1 - a := fun eq => no ⟨_,hv,hl,eq⟩
        exact mem_singleton.mpr (by have := state_cases ha; have := state_cases (valid _ hl); omega)
      obtain ⟨A,p,c⟩ := copy_support s hh a a {a} (singleton_nonempty _)
        (singleton_subset_iff.mpr ha) cover
      exact ⟨A,p,c.trans (by simp)⟩
  next diff =>
    obtain ⟨A,p,c⟩ := copy_support s hh a b binaryStates ⟨a,ha⟩ (Subset.refl _)
      (fun _ _ hl => valid _ hl)
    refine ⟨A,p,c.trans ?_⟩
    rcases state_cases ha with rfl|rfl <;> rcases state_cases hb with rfl|rfl <;>
      first | decide | exact (diff rfl).elim

/-- `thm:binary` -/
theorem binary_boundary_table (N : Network) (hN : SemiSimplex N)
    (label : Character) (valid : ∀ v ∈ N.leaves, label v ∈ binaryStates) :
    BoundaryTables N binaryStates label (binaryTable N label) := by
  intro h hh a ha b hb
  refine ⟨binary_witness hN hh valid ha hb,?_⟩
  intro A p
  unfold binaryTable hasColor
  split
  next same =>
    subst b
    split
    next yes =>
      obtain ⟨v,hv,hl,e⟩ := yes
      by_contra! lt
      have hm := missing_state_cost hN.1.1 hh p (show pendantCost N h a a A = 0 by omega) hv hl
      simp only [mem_insert,mem_singleton] at hm
      rcases state_cases ha with ha|ha <;> omega
    exact Nat.zero_le _
  exact Nat.zero_le _

end SignedParsimony
