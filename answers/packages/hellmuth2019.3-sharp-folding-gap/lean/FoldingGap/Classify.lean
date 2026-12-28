module

public import FoldingGap.Image
public import FoldingGap.Budget

@[expose] public section

noncomputable section
namespace FoldingGap
open Finset
open scoped Classical BigOperators

variable {V W S : Type} [Fintype V] [Fintype W] [Fintype S] {N : Graph V S} {M : Graph W S}

omit [Fintype S] in
theorem indegree_matches (ok : Valid N) (good : Valid M) (e : V ≃ W)
    (edges : ∀ p q, Arc N p q ↔ Arc M (e p) (e q)) (u : V) :
    (N.parents u).length = (M.parents (e u)).length := by
  rw [← actual_indegree ok,← actual_indegree good]
  exact card_equiv e (by simp [edges])

omit [Fintype S] in
theorem Matches.excess_eq (iso : Matches N M) (ok : Valid N) (good : Valid M) :
    excess N = excess M := by
  obtain ⟨e,_,_,edges⟩ := iso
  exact Fintype.sum_equiv e _ _ fun u => by rw [indegree_matches ok good e edges u]

omit [Fintype S] in
theorem Matches.terminal (iso : Matches N M) (ok : Valid N) (good : Valid M)
    (t : Terminal N) : Terminal M := by
  obtain ⟨e,_,leaves,edges⟩ := iso
  intro v h
  obtain ⟨u,rfl⟩ := e.surjective v
  obtain ⟨a,p⟩ := t u (by rw [indegree_matches ok good e edges u]; exact h)
  have q : Arc N u (N.leaf a) := by simp [Arc,p]
  rw [edges,leaves] at q
  obtain ⟨b,hb⟩ := List.length_eq_one_iff.mp (good.hybrid_child h)
  rw [Arc,hb,List.mem_singleton] at q
  exact ⟨a,by rw [hb,q]⟩

theorem Valid.output_iff (ok : Valid N) : outputs N ↔ Terminal N := by
  constructor
  · rintro ⟨I,inst,T,g,_,m⟩
    exact m.terminal g.valid ok g.terminal
  · intro t
    exact ⟨_,inferInstance,ok.openTree,ok.open_good t,fun _ h => h.elim,ok.open_matches t⟩

namespace Gene
variable {I : Type} [Fintype I] {T : Gene I S}

omit [Fintype S] in
theorem complete_sites (mixed : ∀ i, T.Mixed i) (distinct : ∀ i, (T.buds i).Nodup)
    (a : S) : T.d a = T.copies a := by
  rw [site_count,card_filter,copies]
  apply sum_congr rfl
  intro i _
  have single (j : I) : T.colors j ≠ {a} := by
    intro eq
    have h := mixed j
    simp [Mixed,eq] at h
  by_cases h : a ∈ T.buds i
  · simp [mixed,port,h,List.count_eq_one_of_mem (distinct i) h]
  · simp [mixed,port,h,single,List.count_eq_zero_of_not_mem h]

theorem saturated (mixed : ∀ i, T.Mixed i) (distinct : ∀ i, (T.buds i).Nodup) :
    T.incidence = T.genes := by
  simp_rw [incidence,complete_sites mixed distinct,total_copies]

end Gene

end FoldingGap
