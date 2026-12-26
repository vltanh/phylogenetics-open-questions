module
public import QuartetApprox.MinCutWordMaxFlowSaved
public import QuartetApprox.MinCutWordGlobalSave
@[expose] public section
namespace QuartetApprox.MinCut.Word.Global
open WordProgram

structure Pick (n : Nat) where
  state : Flow.SearchState (Fin n)
  value : Nat

structure Proper {n : Nat} (c : Flow.Capacity (Fin n)) (s : Fin n) (p : Pick n) : Prop where
  search : ∃ f,Flow.GoodSearch c f s p.state
  source : s∈Flow.seen p.state
  other : (Flow.seen p.state)ᶜ.Nonempty
  cost : p.value=Flow.cutCapacity c (Flow.seen p.state)

structure Candidate {n : Nat} (c : Flow.Capacity (Fin n)) (s t : Fin n) (p : Pick n) : Prop where
  search : ∃ f,Flow.GoodSearch c f s p.state
  source : s∈Flow.seen p.state
  terminal : t∉Flow.seen p.state
  cost : p.value=Flow.cutCapacity c (Flow.seen p.state)
  minimum : ∀ B : Finset (Fin n),s∈B → t∉B → p.value≤Flow.cutCapacity c B

structure Good {n : Nat} (c : Flow.Capacity (Fin n)) (s : Fin n) (k : Nat) (p : Pick n)
    : Prop extends Proper c s p where
  minimum : ∀ u : Fin n,0<u.val → u.val<k → ∀ B : Finset (Fin n),s∈B → u∉B → p.value≤Flow.cutCapacity c B

theorem Candidate.proper {n : Nat} (c : Flow.Capacity (Fin n)) (s t : Fin n) (p : Pick n)
    (h : Candidate c s t p) : Proper c s p :=
  ⟨h.search,h.source,⟨t,Finset.mem_compl.mpr h.terminal⟩,h.cost⟩

theorem candidate_from_minimum {n : Nat} (c : Flow.Capacity (Fin n)) (s t : Fin n) (W : Nat)
    (r : RegisterFile 31) (h : MaxFlow.MinimumCode c s t W r) :
    ∃ p : Pick n,Candidate c s t p ∧ r 2=stateArray p.state ∧ r 25=List.replicate p.value true := by
  obtain ⟨f,value,state,code,valid,hs,ht,hvalue,hminimum⟩ := h
  have certificate := valid.2.2.2.2 state rfl
  refine ⟨⟨state,value⟩,⟨⟨f,certificate.1⟩,hs,ht,hvalue,?_⟩,?_,code.2.1⟩
  · intro B hB htB
    rw [hvalue]
    exact hminimum B hB htB
  · exact code.2.2.2.2

theorem first_good {n : Nat} (c : Flow.Capacity (Fin n)) (s t : Fin n) (k : Nat)
    (hk : k≤1) (index : t.val=k) (nonzero : 0<t.val) (p : Pick n) (candidate : Candidate c s t p) :
    Good c s (k+1) p := by
  refine ⟨candidate.proper c s t p,?_⟩
  intro u hu huk B hsB huB
  have he : u=t := Fin.ext (by omega)
  subst u
  exact candidate.minimum B hsB huB

theorem keep_good {n : Nat} (c : Flow.Capacity (Fin n)) (s t : Fin n) (k : Nat)
    (index : t.val=k) (old next : Pick n) (good : Good c s k old)
    (candidate : Candidate c s t next) (compare : old.value≤next.value) : Good c s (k+1) old := by
  refine ⟨good.toProper,?_⟩
  intro u hu huk B hsB huB
  by_cases previous : u.val<k
  · exact good.minimum u hu previous B hsB huB
  · have he : u=t := Fin.ext (by omega)
    subst u
    exact compare.trans (candidate.minimum B hsB huB)

theorem replace_good {n : Nat} (c : Flow.Capacity (Fin n)) (s t : Fin n) (k : Nat)
    (index : t.val=k) (old next : Pick n) (good : Good c s k old)
    (candidate : Candidate c s t next) (compare : next.value≤old.value) : Good c s (k+1) next := by
  refine ⟨candidate.proper c s t next,?_⟩
  intro u hu huk B hsB huB
  by_cases previous : u.val<k
  · exact compare.trans (good.minimum u hu previous B hsB huB)
  · have he : u=t := Fin.ext (by omega)
    subst u
    exact candidate.minimum B hsB huB

theorem Good.global_minimum {n : Nat} (positive : 0<n) (c : Flow.Capacity (Fin n))
    (symmetric : ∀ x y,c x y=c y x) (p : Pick n) (good : Good c ⟨0,positive⟩ n p) :
    (Flow.seen p.state).Nonempty ∧ (Flow.seen p.state)ᶜ.Nonempty ∧
      ∀ B : Finset (Fin n),B.Nonempty → Bᶜ.Nonempty →
        Flow.cutCapacity c (Flow.seen p.state)≤Flow.cutCapacity c B := by
  refine ⟨⟨⟨0,positive⟩,good.source⟩,good.other,?_⟩
  intro B hB hcB
  rw [← good.cost]
  by_cases hs : (⟨0,positive⟩ : Fin n)∈B
  · obtain ⟨u,hu⟩ := hcB
    have huB : u∉B := Finset.mem_compl.mp hu
    have nonzero : 0<u.val := by
      by_contra hn
      have eq : u=⟨0,positive⟩ := Fin.ext (by change u.val=0; omega)
      exact huB (eq ▸ hs)
    exact good.minimum u nonzero u.isLt B hs huB
  · obtain ⟨u,hu⟩ := hB
    have nonzero : 0<u.val := by
      by_contra hn
      have eq : u=⟨0,positive⟩ := Fin.ext (by change u.val=0; omega)
      exact hs (eq ▸ hu)
    have bound := good.minimum u nonzero u.isLt Bᶜ (Finset.mem_compl.mpr hs)
      (by simpa only [Finset.mem_compl,not_not] using hu)
    simpa only [Flow.complement_capacity c symmetric B] using bound

end QuartetApprox.MinCut.Word.Global
