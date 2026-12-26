module
public import QuartetApprox.MinCutWordReadAt
@[expose] public section
namespace QuartetApprox.MinCut.Word
open WordProgram

def capacityReadAt {n : Nat} (c : Flow.Capacity (Fin n)) (x y : Fin n) : MatrixReadData :=
  matrixReadAt (fun i j => List.replicate (c i j) true) x y

def flowReadAt {n : Nat} (W : Nat) (f : Flow.Assignment (Fin n)) (x y : Fin n) : MatrixReadData :=
  matrixReadAt (fun i j => List.replicate (Flow.encodedFlow W f i j) true) x y

def candidateTerminal {n : Nat} (c : Flow.Capacity (Fin n)) (f : Flow.Assignment (Fin n))
    (W : Nat) (state : Flow.SearchState (Fin n)) (x y : Fin n) : Control fetchProgram :=
  fetchTerminal (Flow.encodedFlow W f x y) (c x y) W (stateWord state x) (stateWord state y)

noncomputable def candidateRegisters {n : Nat} (c : Flow.Capacity (Fin n)) (f : Flow.Assignment (Fin n))
    (W : Nat) (state : Flow.SearchState (Fin n)) (x y : Fin n) (r : RegisterFile 13) :=
  fetchRegisters (stateReadAt state x) (stateReadAt state y) (capacityReadAt c x y) (flowReadAt W f x y)
    (Flow.encodedFlow W f x y) (c x y) W r

/-- On encoded actual graph/search data, the literal finite word controller
returns the source residual-edge predicate. No layout witnesses are assumed:
all four lookup decompositions are constructed from the actual finite arrays. -/
theorem eval_candidate {n : Nat} (c : Flow.Capacity (Fin n)) (f : Flow.Assignment (Fin n))
    (W : Nat) (state : Flow.SearchState (Fin n)) (x y : Fin n) (r : RegisterFile 13)
    (S : Nat) (size : ∀ i,(r i).length≤S)
    (hcap : r 0=capacityArray c) (hflow : r 1=flowArray W f) (hstate : r 2=stateArray state)
    (hx : r 3=nodeWord x) (hy : r 4=nodeWord y) (hW : r 5=List.replicate W true) :
    fetchProgram.eval (270*(S+1)) ⟨fetchProgram.start,r⟩=
      some ⟨candidateTerminal c f W state x y,candidateRegisters c f W state x y r⟩ := by
  have he := eval_fetch (stateReadAt state x) (stateReadAt state y) (capacityReadAt c x y) (flowReadAt W f x y)
    (Flow.encodedFlow W f x y) (c x y) W r S size
    (by simpa only [capacityReadAt,matrixReadAt_code,capacityArray] using hcap)
    (by simpa only [flowReadAt,matrixReadAt_code,flowArray] using hflow)
    (by simpa only [stateReadAt_code] using hstate)
    (by simpa only [stateReadAt_code] using hstate)
    (by simpa only [stateReadAt_index,nodeWord] using hx)
    (by simpa only [stateReadAt_index,nodeWord] using hy)
    (by simpa only [capacityReadAt,matrixReadAt_row_index,nodeWord] using hx)
    (by simpa only [capacityReadAt,matrixReadAt_col_index,nodeWord] using hy)
    (by simpa only [flowReadAt,matrixReadAt_row_index,nodeWord] using hx)
    (by simpa only [flowReadAt,matrixReadAt_col_index,nodeWord] using hy)
    hW (matrixReadAt_value _ x y) (matrixReadAt_value _ x y)
  simpa only [stateReadAt_value,candidateTerminal,candidateRegisters] using he

theorem candidateFlag_correct {n : Nat} (c : Flow.Capacity (Fin n)) (f : Flow.Assignment (Fin n))
    (W : Nat) (capacityBound : ∀ x y,c x y≤W) (skew : ∀ x y,f x y= -f y x)
    (bound : ∀ x y,f x y≤(c x y : Int)) (s : Fin n) (state : Flow.SearchState (Fin n))
    (good : Flow.GoodSearch c f s state) (x y : Fin n) :
    fetchFlag (candidateTerminal c f W state x y)=true ↔ Flow.eligible c f state (x,y)=true :=
  fetchFlag_matches_eligible c f W capacityBound skew bound s state good x y

theorem candidateRegisters_sources {n : Nat} (c : Flow.Capacity (Fin n)) (f : Flow.Assignment (Fin n))
    (W : Nat) (state : Flow.SearchState (Fin n)) (x y : Fin n) (r : RegisterFile 13) (j : Fin 6) :
    candidateRegisters c f W state x y r (sourceSlot j)=r (sourceSlot j) :=
  fetchRegisters_sources _ _ _ _ _ _ _ _ j

theorem candidateRegisters_size {n : Nat} (c : Flow.Capacity (Fin n)) (f : Flow.Assignment (Fin n))
    (W : Nat) (capacityBound : ∀ x y,c x y≤W) (skew : ∀ x y,f x y= -f y x)
    (bound : ∀ x y,f x y≤(c x y : Int)) (state : Flow.SearchState (Fin n)) (x y : Fin n)
    (r : RegisterFile 13) (S : Nat) (size : ∀ i,(r i).length≤S) (big : 2*W≤S)
    (hcap : r 0=capacityArray c) (hflow : r 1=flowArray W f) (hstate : r 2=stateArray state)
    (hW : r 5=List.replicate W true) : ∀ i,(candidateRegisters c f W state x y r i).length≤S := by
  let px := stateReadAt state x
  let py := stateReadAt state y
  let cap := capacityReadAt c x y
  let flow := flowReadAt W f x y
  let got := fetchedRegisters px py cap flow r
  have sz : ∀ i,(got i).length≤S := fetchedRegisters_size px py cap flow r S size
    (by simpa only [px,py,cap,capacityReadAt,matrixReadAt_code,capacityArray] using hcap)
    (by simpa only [flow,flowReadAt,matrixReadAt_code,flowArray] using hflow)
    (by simpa only [px,stateReadAt_code] using hstate)
    (by simpa only [py,stateReadAt_code] using hstate)
  have values := fetchedRegisters_values px py cap flow r
  have hcGot : got 8=List.replicate (c x y) true := values.2.2.1.trans (matrixReadAt_value _ x y)
  have hWGot : got 5=List.replicate W true := (fetchedRegisters_sources px py cap flow r 5).trans hW
  have ha : Flow.encodedFlow W f x y≤S :=
    (Flow.flow_encoding c f W capacityBound skew bound x y).2.1.trans big
  have hsum : W+c x y≤S := by have hh := capacityBound x y; omega
  exact residualRegisters_size (gateSlots fetchGateSlots) (gateSlots_injective fetchGateSlots fetchGateSlots_injective)
    (Flow.encodedFlow W f x y) (c x y) W S got sz
    (by simpa [gateSlots,fetchGateSlots] using hcGot)
    (by simpa [gateSlots,fetchGateSlots] using hWGot) ha hsum

end QuartetApprox.MinCut.Word
