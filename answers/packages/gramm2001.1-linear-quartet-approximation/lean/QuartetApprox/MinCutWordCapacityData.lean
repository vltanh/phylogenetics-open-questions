module
public import QuartetApprox.TreeWordLocalInput
public import QuartetApprox.MinCutWordInitializeMatrix
@[expose] public section
namespace QuartetApprox.MinCut.Word.Capacity

def verticesWord (vs : List Nat) := encodeWords (vs.map (fun x => List.replicate x true))
def requestsWord (qs : List (Request Nat)) := encodeWords (qs.map TreeWordLocalInput.requestWord)
def capacity (vs : List Nat) (qs : List (Request Nat)) : Flow.Capacity (Fin vs.length) :=
  fun i j => Flow.requestCapacity qs vs[i] vs[j]

theorem request_capacity_cons (q : Request Nat) (qs : List (Request Nat)) (a b : Nat) :
    Flow.requestCapacity (q::qs) a b=Flow.singleCapacity q a b+Flow.requestCapacity qs a b := by
  simp [Flow.requestCapacity]

theorem single_capacity_le (q : Request Nat) (a b : Nat) : Flow.singleCapacity q a b≤2*q.weight := by
  unfold Flow.singleCapacity
  split_ifs <;> omega

theorem request_capacity_le (qs : List (Request Nat)) (a b : Nat) :
    Flow.requestCapacity qs a b≤2*(qs.map Request.weight).sum := by
  induction qs with
  | nil => simp [Flow.requestCapacity]
  | cons q qs ih =>
    rw [request_capacity_cons]
    have h := single_capacity_le q a b
    simp only [List.map_cons,List.sum_cons]
    omega

theorem weight_sum_length (qs : List (Request Nat)) :
    2*(qs.map Request.weight).sum≤(requestsWord qs).length := by
  induction qs with
  | nil => simp [requestsWord]
  | cons q qs ih =>
    simp only [requestsWord,List.map_cons,encodeWords_cons,List.length_append,encodeWord_length,
      TreeWordLocalInput.requestWord_length,List.map_cons,List.sum_cons] at ih ⊢
    omega

theorem capacity_bounded (vs : List Nat) (qs : List (Request Nat)) (W : Nat)
    (weight : 2*(qs.map Request.weight).sum≤W) : ∀ i j,capacity vs qs i j≤W := by
  intro i j
  exact (request_capacity_le qs vs[i] vs[j]).trans weight

end QuartetApprox.MinCut.Word.Capacity
