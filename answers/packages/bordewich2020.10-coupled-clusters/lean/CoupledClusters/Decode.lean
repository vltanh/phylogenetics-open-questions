module

public import CoupledClusters.Fan

set_option autoImplicit false

@[expose] public section

namespace CoupledClustersChallenge
open CoupledClusters
noncomputable section
open Finset
open scoped Classical

variable {P : Profile} {K : Template} {t : Row} {C D : Finset ℕ}
variable {i j k c d x : ℕ} {a b z : V} {U S B : Finset V} {F G : Family}
variable {N : Graph} {X : Finset ℕ} {A : Finset Arc} {u v w z : V}

variable {H : Host}

lemma row_mark_ne (H : Host) (t) (C) : rowV H t ≠ markV H C := by
  unfold rowV markV
  cases (H.mark C).2 <;> simp [copyV]
  omega

lemma row_inj (ok : ValidHost P k H) {t u : Row} (ht : t ∈ coupled P) (hu : u ∈ coupled P)
    (e : rowV H t = rowV H u) : t = u := by
  apply ok.2.2 ht hu
  have h := Sum.inr.inj e
  omega

lemma mark_mem (ok : ValidHost P k H) (hc : C ∈ marks P) : markV H C ∈ hostVertices P H := by
  obtain ⟨T,m,v,_⟩ := ok.2.1 C hc
  exact mem_union_left _ (unionV_of m v)

lemma mark_inj (ok : ValidHost P k H) (hc : C ∈ marks P) (hd : D ∈ marks P)
    (e : markV H C = markV H D) : C = D := by
  obtain ⟨T,m,v,f⟩ := ok.2.1 C hc
  obtain ⟨G,n,w,g⟩ := ok.2.1 D hd
  have same := copy_same_source e
  rw [← f,← g,same]
  rcases copy_inj e with i|⟨x,h⟩
  · rw [i] at m
    rw [Option.some.inj (m.symm.trans n)]
  obtain ⟨_,_,_,_,valid⟩ := ok.1
  have test (M : Graph) (hm : M ∈ H.trees) (a : Sum.inl x ∈ M.vertices) :
      desc M.arcs P.taxa (.inl x) = {x} := by
    obtain ⟨_,u,sz⟩ := (valid M hm).1
    have sel : switching M M.arcs := by
      refine ⟨Subset.rfl,fun u' m' nr => ?_⟩
      rw [Proof.rank_eq_indegree_two u,card_eq_zero] at sz
      exact (nonroot_pre_count u m' nr).resolve_right (fun h =>
        notMem_empty u' (sz ▸ mem_filter.mpr ⟨m',h⟩))
    exact on_tip u sel (u.2.2.1 x a)
  have h' := same.symm.trans h
  rw [h',test T (List.mem_of_getElem? m) (h ▸ v),test G (List.mem_of_getElem? n) (h' ▸ w)]

lemma incidence_iff {a : V} :
    (a,markV H C) ∈ incidence P H ↔ ∃ t ∈ coupled P, ∃ D ∈ t, rowV H t = a ∧ markV H D = markV H C := by
  simp [incidence]

lemma demand_row (ok : ValidHost P k H) (ht : t ∈ coupled P) :
    demand P H (rowV H t) = t := by
  ext C
  rw [demand,mem_filter,incidence_iff]
  constructor
  · rintro ⟨m,e|⟨u,hu,D,hd,a,b⟩⟩
    · exact (row_mark_ne _ _ _ e).elim
    have hD : D ∈ marks P := mem_biUnion.mpr ⟨u,(mem_filter.mp hu).1,hd⟩
    exact row_inj ok hu ht a ▸ mark_inj ok hD m b ▸ hd
  intro hc
  exact ⟨mem_biUnion.mpr ⟨t,(mem_filter.mp ht).1,hc⟩,Or.inr ⟨t,ht,C,hc,rfl,rfl⟩⟩

lemma demand_mark (ok : ValidHost P k H) (hc : C ∈ marks P) :
    demand P H (markV H C) = {C} := by
  ext D
  rw [demand,mem_filter,incidence_iff,mem_singleton]
  refine ⟨?_,by rintro rfl; exact ⟨hc,Or.inl rfl⟩⟩
  rintro ⟨m,e|⟨_,_,_,_,e,_⟩⟩
  · exact (mark_inj ok hc m e).symm
  exact (row_mark_ne _ _ _ e).elim

lemma decoded_sub (ok : ValidHost P k H) (hp : good P) (m : t ∈ (decoded P H).rows) :
    ∃ u ∈ P.rows, t ⊆ u := by
  have empty : ∃ u ∈ P.rows, (∅ : Row) ⊆ u := by
    obtain ⟨u,hu⟩ := hp.2.1
    exact ⟨u,hu,empty_subset _⟩
  rcases mem_insert.mp m with rfl|h
  · exact empty
  obtain ⟨a,_,rfl⟩ := mem_image.mp h
  rcases (demand P H a).eq_empty_or_nonempty with e|⟨C,hc⟩
  · rw [e]; exact empty
  obtain ⟨mc,p⟩ := mem_filter.mp hc
  rcases p with e | s
  · obtain ⟨u,hu,m⟩ := mem_biUnion.mp mc
    rw [e,demand_mark ok mc]
    exact ⟨u,(mem_filter.mp hu).1,singleton_subset_iff.mpr m⟩
  obtain ⟨u,hu,_,_,e,_⟩ := incidence_iff.mp s
  rw [← e,demand_row ok hu]
  exact ⟨u,(mem_filter.mp (mem_filter.mp hu).1).1,Subset.rfl⟩

lemma maximal_decoded (ok : ValidHost P k H) (m : t ∈ maximalRows P) :
    t ∈ (decoded P H).rows := by
  by_cases big : 2 ≤ t.card
  · have ht : t ∈ coupled P := mem_filter.mpr ⟨m,big⟩
    exact mem_insert_of_mem (mem_image.mpr ⟨rowV H t,
      mem_union_right _ (mem_image_of_mem _ ht),demand_row ok ht⟩)
  rcases t.eq_empty_or_nonempty with rfl|pos
  · exact mem_insert_self _ _
  obtain ⟨C,rfl⟩ := card_eq_one.mp (Nat.le_antisymm (Nat.le_of_lt_succ (lt_of_not_ge big))
    (card_pos.mpr pos))
  have hc : C ∈ marks P := mem_biUnion.mpr ⟨_,m,mem_singleton_self _⟩
  exact mem_insert_of_mem (mem_image.mpr ⟨markV H C,mark_mem ok hc,demand_mark ok hc⟩)

/-- `thm:decode` Reading marked incidences preserves the displays of every network. -/
theorem Proof.read_host {P : Profile} {H : Host} {k : ℕ} (hp : good P) (ok : ValidHost P k H) :
    good (decoded P H) ∧ ∀ N, (∀ t ∈ P.rows, Displays N P.taxa t) ↔
      (∀ t ∈ (decoded P H).rows, Displays N P.taxa t) := by
  constructor
  · refine ⟨hp.1,⟨∅,mem_insert_self _ _⟩,?_⟩
    intro t m
    obtain ⟨u,hu,sub⟩ := decoded_sub ok hp m
    obtain ⟨a,b⟩ := hp.2.2 u hu
    exact ⟨fun C h => a C (sub h),fun C h D g => b C (sub h) D (sub g)⟩
  intro N
  constructor
  · intro d t m
    obtain ⟨u,hu,sub⟩ := decoded_sub ok hp m
    exact monotone_display sub (d _ hu)
  intro d t m
  obtain ⟨u,hu,sub⟩ := row_subset_maximal m
  exact monotone_display sub (d _ (maximal_decoded ok hu))

end
end CoupledClustersChallenge
