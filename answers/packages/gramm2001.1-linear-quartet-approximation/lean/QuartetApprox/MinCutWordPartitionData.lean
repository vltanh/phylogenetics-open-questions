module
public import QuartetApprox.MinCutWordCapacityData
public import QuartetApprox.MinCutWordEncoding
@[expose] public section
namespace QuartetApprox.MinCut.Word.Partition

def leftBit (path : List Bool) : Bool := !path.isEmpty

theorem leftBit_true (path : List Bool) : leftBit path=true ↔ path≠[] := by cases path <;> simp [leftBit]
theorem leftBit_false (path : List Bool) : leftBit path=false ↔ path=[] := by cases path <;> simp [leftBit]

/-- Stable selection by the actual decoded path words. The selected labels
retain their original Nat values and their original array order. -/
def selectVertices (side : Bool) : List Nat → List (List Bool) → List Nat
  | x::xs,path::paths =>
    if leftBit path=side then x::selectVertices side xs paths else selectVertices side xs paths
  | _,_ => []

def selectedLabels (side : Bool) (vs : List Nat) (state : Flow.SearchState (Fin vs.length)) :=
  selectVertices side vs ((List.finRange vs.length).map (stateWord state))

def withinLabels (vs : List Nat) (q : Request Nat) : Bool :=
  decide (q.close₁∈vs ∧ q.close₂∈vs ∧ q.far∈vs)

def filterRequests (vs : List Nat) (qs : List (Request Nat)) := qs.filter (withinLabels vs)
def childInput (vs : List Nat) (qs : List (Request Nat)) :=
  encodeWords [Capacity.verticesWord vs,Capacity.requestsWord qs]

theorem selectVertices_sublist (side : Bool) (vs : List Nat) (paths : List (List Bool)) :
    (selectVertices side vs paths).Sublist vs := by
  induction vs generalizing paths with
  | nil => simp [selectVertices]
  | cons x xs ih =>
    cases paths with
    | nil => simp [selectVertices]
    | cons p ps =>
      by_cases h : leftBit p=side
      · simpa only [selectVertices,h,ite_true] using (ih ps).cons₂ x
      · simpa only [selectVertices,h,ite_false] using (ih ps).cons x

theorem selectedLabels_sublist (side : Bool) (vs : List Nat) (state : Flow.SearchState (Fin vs.length)) :
    (selectedLabels side vs state).Sublist vs := selectVertices_sublist side vs _

theorem selectVertices_code_length (side : Bool) (vs : List Nat) (paths : List (List Bool)) :
    (Capacity.verticesWord (selectVertices side vs paths)).length≤(Capacity.verticesWord vs).length := by
  induction vs generalizing paths with
  | nil => simp [selectVertices]
  | cons x xs ih =>
    cases paths with
    | nil => simp [selectVertices,Capacity.verticesWord]
    | cons p ps =>
      have htail := ih ps
      by_cases h : leftBit p=side
      · simpa only [selectVertices,h,ite_true,Capacity.verticesWord,List.map_cons,encodeWords_cons,List.length_append]
          using Nat.add_le_add_left htail (encodeWord (List.replicate x true)).length
      · simp only [selectVertices,h,ite_false]
        have hwhole : (Capacity.verticesWord xs).length≤(Capacity.verticesWord (x::xs)).length := by
          simp only [Capacity.verticesWord,List.map_cons,encodeWords_cons,List.length_append]
          omega
        exact htail.trans hwhole

theorem filterRequests_code_length (vs : List Nat) (qs : List (Request Nat)) :
    (Capacity.requestsWord (filterRequests vs qs)).length≤(Capacity.requestsWord qs).length := by
  induction qs with
  | nil => simp [filterRequests,Capacity.requestsWord]
  | cons q qs ih =>
    cases h : withinLabels vs q
    · simpa only [filterRequests,List.filter_cons,h,Bool.false_eq_true,ite_false,Capacity.requestsWord,List.map_cons,
        encodeWords_cons,List.length_append] using ih.trans (Nat.le_add_left _ _)
    · simpa only [filterRequests,List.filter_cons,h,ite_true,Capacity.requestsWord,List.map_cons,encodeWords_cons,List.length_append]
        using Nat.add_le_add_left ih (encodeWord (TreeWordLocalInput.requestWord q)).length

theorem filterRequests_weight (vs : List Nat) (qs : List (Request Nat)) :
    ((filterRequests vs qs).map Request.weight).sum≤(qs.map Request.weight).sum := by
  induction qs with
  | nil => simp [filterRequests]
  | cons q qs ih =>
    cases h : withinLabels vs q <;> simp only [filterRequests,List.filter_cons,h,Bool.false_eq_true,ite_false,ite_true,
      List.map_cons,List.sum_cons] at ih ⊢ <;> omega

theorem filterRequests_covered (vs : List Nat) (qs : List (Request Nat)) :
    ∀ q∈filterRequests vs qs, q.close₁∈vs ∧ q.close₂∈vs ∧ q.far∈vs := by
  intro q hq
  exact of_decide_eq_true (List.mem_filter.mp hq).2

theorem child_length (side : Bool) (vs : List Nat) (paths : List (List Bool)) (qs : List (Request Nat)) :
    (childInput (selectVertices side vs paths) (filterRequests (selectVertices side vs paths) qs)).length≤
      (childInput vs qs).length := by
  have hv := selectVertices_code_length side vs paths
  have hq := filterRequests_code_length (selectVertices side vs paths) qs
  simp only [childInput,encodeWords_cons,encodeWords_nil,List.length_append,encodeWord_length,List.length_nil]
  omega

theorem state_leftBit {n : Nat} (c : Flow.Capacity (Fin n)) (f : Flow.Assignment (Fin n))
    (s : Fin n) (state : Flow.SearchState (Fin n)) (good : Flow.GoodSearch c f s state) (i : Fin n) :
    leftBit (stateWord state i)=true ↔ state i≠none := by
  rw [leftBit_true]
  exact not_congr (stateWord_empty_iff c f s state good i)

end QuartetApprox.MinCut.Word.Partition
