module

public import SignedParsimony.Pieces

set_option autoImplicit false

@[expose] public section

namespace SignedParsimony

open Finset Relation
open scoped Classical

variable {N : Network} {u v w h a b : ℕ} {S : Finset ℕ} {label x : Character}
    {A : Lineage}

lemma tree_charge (bin : N.Binary) (ag : agreement N x A) (e : (u,v) ∈ N.arcs)
    (hv : v ∈ rootComponent N) :
    charge N A v = if x u = x v then 0 else 1 := by
  rw [charge,incoming,tree_parent bin ⟨e,base_not_retic bin hv⟩,singleton_biUnion,
    ag _ hv,ag _ (base_parent bin hv e)]
  split
  next he => simp [he]
  next he =>
    rw [sdiff_singleton_eq_erase,erase_eq_of_notMem (by simpa using he),card_singleton]

lemma root_part (bin : N.Binary) (ag : agreement N x A) :
    rootCost N x = ∑ v ∈ (rootComponent N).erase N.root, charge N A v := by
  refine sum_bij (fun e _ => e.2) ?_ ?_ ?_ ?_
  · intro e he
    obtain ⟨e',h⟩ := mem_filter.mp he
    exact mem_erase.mpr ⟨target_ne bin (u:=e.1) e',h⟩
  · rintro ⟨u,v⟩ hu ⟨w,t⟩ hw (rfl : v = t)
    obtain ⟨eu,hv⟩ := mem_filter.mp hu
    exact Prod.ext (unique_previous bin ⟨(mem_filter.mp hw).1,base_not_retic bin hv⟩ eu) rfl
  · intro v hv
    obtain ⟨ne,hv⟩ := mem_erase.mp hv
    obtain ⟨u,_,e⟩ := (base_path hv).cases_tail.resolve_left ne
    exact ⟨(u,v),mem_filter.mpr ⟨e.1,hv⟩,rfl⟩
  intro e he
  exact (tree_charge bin ag (u:=e.1) (mem_filter.mp he).1 (mem_filter.mp he).2).symm

lemma cost_split (s : SemiSimplex N) (ag : agreement N x A) :
    ppsCost N A = rootCost N x +
      ∑ h ∈ N.reticulations, pendantCost N h (x (first N h)) (x (last N h)) A := by
  rw [ppsCost,fibers s.1.1,root_part s.1.1 ag]
  congr 1
  refine sum_congr rfl ?_
  intro h hh
  rw [← sum_erase_add _ _ (pendant_head hh),add_comm,pendantCost]
  exact congrArg (· + _) (show charge N A h = _ by rw [charge,(parent_agrees s ag hh).1])

lemma pendant_nonempty (bin : N.Binary) (valid : ∀ v ∈ N.leaves, label v ∈ S)
    (ha : a ∈ S) (h : ℕ) : ∃ A, pendantFeasible N S label h A := by
  let A := fun v => ({if v ∈ N.leaves then label v else a} : Finset ℕ)
  refine ⟨A,by simp [A],?_,?_,?_⟩
  · intro v _
    refine ⟨singleton_nonempty _,singleton_subset_iff.mpr ?_⟩
    split
    · exact valid _ ‹_›
    exact ha
  · intro v _ hv
    simp [A,hv]
  intro v hv
  obtain ⟨u,_,e⟩ := pendant_parent bin hv
  simp [e,A]

lemma obtain_tables (bin : N.Binary) (S : Finset ℕ) (label : Character)
    (valid : ∀ v ∈ N.leaves, label v ∈ S) :
    ∃ V : ℕ → ℕ → ℕ → ℕ, BoundaryTables N S label V := by
  let realizes := fun h a b n => ∃ A, pendantFeasible N S label h A ∧ pendantCost N h a b A = n
  let V := fun h a b => if e : ∃ n, realizes h a b n then Nat.find e else 0
  refine ⟨V,?_⟩
  intro h _ a ha b _
  obtain ⟨A,p⟩ := pendant_nonempty bin valid ha h
  have e : ∃ n, realizes h a b n := ⟨_,A,p,rfl⟩
  rw [show V h a b = Nat.find e from dite_eq_left e]
  exact ⟨Nat.find_spec e,fun A p => Nat.find_min' e ⟨_,p,rfl⟩⟩

lemma optimal_extension (s : SemiSimplex N) (hx : rootedLabeling N S label x)
    {V : ℕ → ℕ → ℕ → ℕ} (table : BoundaryTables N S label V) :
    attainableMinimum (fun A => validLineage N S label A ∧ agreement N x A)
      (ppsCost N) (rootCost N x + tableCost N V x) := by
  have m (h) (hh : h ∈ N.reticulations) :=
    table _ hh _ (hx.1 (first N h) (mem_sdiff.mp (retic_parent s hh
      (show first N h ∈ N.parents h by rw [(parent_pair hh).1]; exact mem_insert_self ..))).1)
      _ (hx.1 (last N h) (mem_sdiff.mp (retic_parent s hh
      (show last N h ∈ N.parents h by rw [(parent_pair hh).1]
                                      exact mem_insert_of_mem (mem_singleton_self _)))).1)
  constructor
  · have witness (h) : ∃ D, h ∈ N.reticulations → pendantFeasible N S label h D ∧
        pendantCost N h (x (first N h)) (x (last N h)) D = V h (x (first N h)) (x (last N h)) := by
      by_cases hh : h ∈ N.reticulations
      · obtain ⟨D,hd⟩ := (m h hh).1
        exact ⟨D,fun _ => hd⟩
      exact ⟨fun _ => ∅,fun he => (hh he).elim⟩
    choose D hd using witness
    have ag := glue_agrees s.1.1 x D
    have part (h) (hh : h ∈ N.reticulations) :=
      same_pendant (S:=S) (label:=label) (a:=x (first N h)) (b:=x (last N h))
        s.1.1 hh (glue_pendant s.1.1 hh x D)
    refine ⟨glue N x D,⟨assembled s hx ag (fun h hh => (part _ hh).1 (hd _ hh).1),ag⟩,?_⟩
    rw [cost_split s ag]
    exact congrArg (_ + ·) (sum_congr rfl fun h hh => (part h hh).2.symm.trans (hd h hh).2)
  rintro A ⟨hv,ag⟩
  rw [cost_split s ag]
  exact Nat.add_le_add_left (sum_le_sum fun h hh =>
    (m _ hh).2 A (inherited s hv ag hh)) _

/-- `thm:tables` -/
theorem exact_boundary_tables (N : Network) (hN : SemiSimplex N) (S : Finset ℕ)
    (label : Character) (valid : ∀ v ∈ N.leaves, label v ∈ S)
    (x : Character) (hx : rootedLabeling N S label x) :
    ∃ V : ℕ → ℕ → ℕ → ℕ, BoundaryTables N S label V ∧
      attainableMinimum (fun A => validLineage N S label A ∧ agreement N x A)
        (ppsCost N) (rootCost N x + tableCost N V x) := by
  obtain ⟨V,t⟩ := obtain_tables hN.1.1 S label valid
  exact ⟨V,t,optimal_extension hN hx t⟩

end SignedParsimony
