module

public import CoupledClusters.Mass
public import CoupledClusters.Extract

set_option autoImplicit false

@[expose] public section

namespace CoupledClustersChallenge
open CoupledClusters
noncomputable section
open Finset
open scoped Classical

variable {P : Profile} {K : Template} {t : Row}
variable {i j k c d x : ℕ} {a b z : V} {U S B D E J : Finset V} {F : Family}
variable {T : Plan P K} {keep : ℕ → Bool → Prop} {s : Bool}

lemma singleton_feasible (hp : good P) (hx : P.taxa.card = 1) (k : ℕ) : Feasible P k := by
  obtain ⟨x,e⟩ := card_eq_one.mp hx
  let N : Graph := ⟨{.inl x},∅,.inl x⟩
  have n : net N P.taxa := by
    rw [e]
    simp [net,N,tips,post,pre]
  refine ⟨N,n,by simp [rank,N],?_⟩
  intro t ht
  refine ⟨∅,⟨empty_subset _,?_⟩,?_⟩
  · intro v hv hr
    exact (hr (mem_singleton.mp hv)).elim
  intro C hc
  obtain ⟨sub,lt,_⟩ := (hp.2.2 t ht).1 C hc
  have le := card_le_card sub
  omega

/-- `thm:assemble` The donor template constructs a displaying binary network within its rank. -/
theorem Proof.assemble {P : Profile} {K : Template} (hp : good P) (ok : TemplateOK P K) :
    Feasible P K.rank := by
  by_cases one : P.taxa.card = 1
  · exact singleton_feasible hp one _
  have pos := card_pos.mpr hp.1
  obtain ⟨l,F,trees,cover⟩ := (Proof.template_iff hp).mp ok
  let T : Plan P K := ⟨l,F,trees⟩
  obtain ⟨N,n,cost,safe⟩ := Proof.cleanup (wired_loose T) (by omega)
  refine (Proof.domination hp).mpr ⟨N,n,cost.trans (wired_rank T),?_⟩
  intro t ht
  apply safe
  refine ⟨_,wired_switch T t,?_⟩
  intro C hC
  obtain ⟨c,hc,D,hD,e⟩ := cover t ht C hC
  have m : Entry T c D := ⟨hc,hD⟩
  exact mem_filter.mpr ⟨mem_image.mpr ⟨_,m.mem,(wired_mass T t m).trans e⟩,
    ((hp.2.2 t (mem_filter.mp ht).1).1 C hC).2⟩

/-- `thm:iff` The whole-tree feasibility problem is equivalent to the finite template tests. -/
theorem Proof.assembly_iff {P : Profile} {k : ℕ} (hp : good P) :
    Feasible P k ↔ ∃ K, K.rank ≤ k ∧ TemplateOK P K := by
  constructor
  · rintro ⟨N,n,cost,d⟩
    obtain ⟨K,e,ok⟩ := Proof.extract n d
    exact ⟨K,e.le.trans cost,ok⟩
  rintro ⟨K,cost,ok⟩
  obtain ⟨N,n,r,h⟩ := Proof.assemble hp ok
  exact ⟨N,n,r.trans cost,h⟩

end
end CoupledClustersChallenge
