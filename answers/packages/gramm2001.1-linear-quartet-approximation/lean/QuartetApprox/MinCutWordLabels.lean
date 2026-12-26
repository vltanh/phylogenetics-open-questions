module
public import QuartetApprox.MinCutWordLocalBounds
@[expose] public section
namespace QuartetApprox.MinCut.Word.Labels

def push (vs : List Nat) (A : Finset (Fin vs.length)) : Finset Nat := A.image (fun i => vs[i])
def pull (vs : List Nat) (B : Finset Nat) : Finset (Fin vs.length) := Finset.univ.filter (fun i => vs[i]∈B)
def index (vs : List Nat) (fallback : Fin vs.length) (x : Nat) : Fin vs.length :=
  if h : x∈vs then ⟨vs.idxOf x,List.idxOf_lt_length_iff.mpr h⟩ else fallback

theorem label_injective (vs : List Nat) (nodup : vs.Nodup) : Function.Injective (fun i : Fin vs.length => vs[i]) := by
  intro i j h
  exact Fin.ext (nodup.getElem_inj_iff.mp h)

theorem label_index (vs : List Nat) (fallback : Fin vs.length) (x : Nat) (hx : x∈vs) :
    vs[index vs fallback x]=x := by
  simp only [index,dite_eq_left hx]
  change vs[vs.idxOf x]'(List.idxOf_lt_length_iff.mpr hx)=x
  exact List.getElem_idxOf _

theorem label_eq_index (vs : List Nat) (nodup : vs.Nodup) (fallback : Fin vs.length)
    (x : Nat) (hx : x∈vs) (i : Fin vs.length) : vs[i]=x ↔ i=index vs fallback x := by
  constructor
  · intro h
    exact label_injective vs nodup (h.trans (label_index vs fallback x hx).symm)
  · rintro rfl
    exact label_index vs fallback x hx

theorem mem_push_label (vs : List Nat) (nodup : vs.Nodup) (A : Finset (Fin vs.length)) (i : Fin vs.length) :
    vs[i]∈push vs A ↔ i∈A := by
  constructor
  · intro h
    obtain ⟨j,hj,eq⟩ := Finset.mem_image.mp h
    have he : j=i := label_injective vs nodup eq
    exact he ▸ hj
  · intro hi
    exact Finset.mem_image.mpr ⟨i,hi,rfl⟩

theorem push_subset (vs : List Nat) (A : Finset (Fin vs.length)) : push vs A⊆vs.toFinset := by
  intro x hx
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
  exact List.mem_toFinset.mpr (List.getElem_mem i.isLt)

theorem push_pull (vs : List Nat) (B : Finset Nat) (sub : B⊆vs.toFinset) : push vs (pull vs B)=B := by
  ext x
  constructor
  · intro hx
    obtain ⟨i,hi,eq⟩ := Finset.mem_image.mp hx
    have mem : vs[i]∈B := (Finset.mem_filter.mp hi).2
    exact eq ▸ mem
  · intro hx
    obtain ⟨i,hi⟩ := List.mem_iff_get.mp (List.mem_toFinset.mp (sub hx))
    refine Finset.mem_image.mpr ⟨i,?_,hi⟩
    simp only [pull,Finset.mem_filter,Finset.mem_univ,true_and]
    have hi' : vs[i]=x := hi
    exact hi'.symm ▸ hx

theorem separates_push (vs : List Nat) (nodup : vs.Nodup) (A : Finset (Fin vs.length)) (i j : Fin vs.length) :
    separates (push vs A) vs[i] vs[j] ↔ separates A i j := by
  simp only [separates,mem_push_label vs nodup A]

theorem requests_back (vs : List Nat) (fallback : Fin vs.length) (qs : List (Request Nat))
    (cover : ∀ q∈qs,∀ x∈[q.close₁,q.close₂,q.far],x∈vs) :
    (qs.map (mapRequest (index vs fallback))).map (mapRequest (fun i => vs[i]))=qs := by
  rw [List.map_map]
  calc
    _ = qs.map (fun q => q) := by
      apply List.map_congr_left
      intro q hq
      have h1 := cover q hq q.close₁ (by simp)
      have h2 := cover q hq q.close₂ (by simp)
      have h3 := cover q hq q.far (by simp)
      simp only [Function.comp_def,mapRequest,label_index vs fallback q.close₁ h1,
        label_index vs fallback q.close₂ h2,label_index vs fallback q.far h3]
    _ = qs := List.map_id' qs

theorem capacity_reindexed (vs : List Nat) (nodup : vs.Nodup) (fallback : Fin vs.length)
    (qs : List (Request Nat)) (cover : ∀ q∈qs,∀ x∈[q.close₁,q.close₂,q.far],x∈vs) :
    Capacity.capacity vs qs=Flow.requestCapacity (qs.map (mapRequest (index vs fallback))) := by
  funext i j
  unfold Capacity.capacity Flow.requestCapacity
  rw [List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro q hq
  have h1 := cover q hq q.close₁ (by simp)
  have h2 := cover q hq q.close₂ (by simp)
  simp only [Function.comp_def,mapRequest,Flow.singleCapacity,
    label_eq_index vs nodup fallback q.close₁ h1 i,label_eq_index vs nodup fallback q.close₂ h2 i,
    label_eq_index vs nodup fallback q.close₁ h1 j,label_eq_index vs nodup fallback q.close₂ h2 j]
  rfl

theorem cutCost_push (vs : List Nat) (nodup : vs.Nodup) (qs : List (Request (Fin vs.length)))
    (A : Finset (Fin vs.length)) :
    cutCost (qs.map (mapRequest (fun i => vs[i]))) (push vs A)=cutCost qs A := by
  induction qs with
  | nil => simp [cutCost]
  | cons q qs ih =>
    simpa only [cutCost,List.map_cons,List.sum_cons,mapRequest,separates_push vs nodup A] using
      congrArg (fun rest => (if separates A q.close₁ q.close₂ then q.weight else 0)+rest) ih

theorem capacity_cutCost (vs : List Nat) (nodup : vs.Nodup) (fallback : Fin vs.length)
    (qs : List (Request Nat)) (cover : ∀ q∈qs,∀ x∈[q.close₁,q.close₂,q.far],x∈vs)
    (A : Finset (Fin vs.length)) : Flow.cutCapacity (Capacity.capacity vs qs) A=cutCost qs (push vs A) := by
  rw [capacity_reindexed vs nodup fallback qs cover,Flow.request_cut_capacity]
  have eq := cutCost_push vs nodup (qs.map (mapRequest (index vs fallback))) A
  rw [requests_back vs fallback qs cover] at eq
  exact eq.symm

end QuartetApprox.MinCut.Word.Labels
