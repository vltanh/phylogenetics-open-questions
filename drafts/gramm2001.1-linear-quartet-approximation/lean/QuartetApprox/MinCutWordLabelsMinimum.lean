module
public import QuartetApprox.MinCutWordLabels
public import QuartetApprox.MinCutWordLocalCut
@[expose] public section
namespace QuartetApprox.MinCut.Word.Labels

def Minimum (vs : List Nat) (qs : List (Request Nat)) (A : Finset Nat) : Prop :=
  A⊆vs.toFinset ∧ A.Nonempty ∧ (vs.toFinset\A).Nonempty ∧
    ∀ B⊆vs.toFinset,B.Nonempty → (vs.toFinset\B).Nonempty → cutCost qs A≤cutCost qs B

theorem push_nontrivial (vs : List Nat) (nodup : vs.Nodup) (A : Finset (Fin vs.length))
    (left : A.Nonempty) (right : Aᶜ.Nonempty) :
    (push vs A).Nonempty ∧ (vs.toFinset\push vs A).Nonempty := by
  obtain ⟨i,hi⟩ := left
  obtain ⟨j,hj⟩ := right
  refine ⟨⟨vs[i],Finset.mem_image.mpr ⟨i,hi,rfl⟩⟩,vs[j],Finset.mem_sdiff.mpr ⟨?_,?_⟩⟩
  · exact List.mem_toFinset.mpr (List.getElem_mem j.isLt)
  · intro h
    exact (Finset.mem_compl.mp hj) ((mem_push_label vs nodup A j).mp h)

theorem pull_nontrivial (vs : List Nat) (B : Finset Nat) (sub : B⊆vs.toFinset)
    (left : B.Nonempty) (right : (vs.toFinset\B).Nonempty) :
    (pull vs B).Nonempty ∧ (pull vs B)ᶜ.Nonempty := by
  obtain ⟨x,hx⟩ := left
  obtain ⟨y,hy⟩ := right
  obtain ⟨i,hi⟩ := List.mem_iff_get.mp (List.mem_toFinset.mp (sub hx))
  obtain ⟨j,hj⟩ := List.mem_iff_get.mp (List.mem_toFinset.mp (Finset.mem_sdiff.mp hy).1)
  have hi' : vs[i]=x := hi
  have hj' : vs[j]=y := hj
  refine ⟨⟨i,?_⟩,j,?_⟩
  · simp only [pull,Finset.mem_filter,Finset.mem_univ,true_and,hi']
    exact hx
  · simp only [pull,Finset.mem_compl,Finset.mem_filter,Finset.mem_univ,true_and,hj']
    exact (Finset.mem_sdiff.mp hy).2

theorem minimum_push (vs : List Nat) (nodup : vs.Nodup) (fallback : Fin vs.length)
    (qs : List (Request Nat)) (cover : ∀ q∈qs,∀ x∈[q.close₁,q.close₂,q.far],x∈vs)
    (A : Finset (Fin vs.length)) (left : A.Nonempty) (right : Aᶜ.Nonempty)
    (minimum : ∀ B : Finset (Fin vs.length),B.Nonempty → Bᶜ.Nonempty →
      Flow.cutCapacity (Capacity.capacity vs qs) A≤Flow.cutCapacity (Capacity.capacity vs qs) B) :
    Minimum vs qs (push vs A) := by
  have shape := push_nontrivial vs nodup A left right
  refine ⟨push_subset vs A,shape.1,shape.2,?_⟩
  intro B sub hB hVB
  have hp := pull_nontrivial vs B sub hB hVB
  have bound := minimum (pull vs B) hp.1 hp.2
  rw [capacity_cutCost vs nodup fallback qs cover A,capacity_cutCost vs nodup fallback qs cover (pull vs B),
    push_pull vs B sub] at bound
  exact bound

theorem from_global_minimum (vs : List Nat) (nodup : vs.Nodup) (qs : List (Request Nat))
    (cover : ∀ q∈qs,∀ x∈[q.close₁,q.close₂,q.far],x∈vs) (s : Fin vs.length)
    (out : RegisterFile 39) (h : Global.MinimumCode (Capacity.capacity vs qs) s out) :
    ∃ p : Global.Pick vs.length,Global.BestWords (some p) out ∧
      (∃ f,Flow.GoodSearch (Capacity.capacity vs qs) f s p.state) ∧
      p.value=cutCost qs (push vs (Flow.seen p.state)) ∧ Minimum vs qs (push vs (Flow.seen p.state)) := by
  obtain ⟨p,words,good,minimum⟩ := h
  refine ⟨p,words,good.search,?_,?_⟩
  · exact good.cost.trans (capacity_cutCost vs nodup s qs cover (Flow.seen p.state))
  · exact minimum_push vs nodup s qs cover (Flow.seen p.state) ⟨s,good.source⟩ good.other minimum

end QuartetApprox.MinCut.Word.Labels
