module
public import QuartetApprox.MinCutWordMatrix
public import QuartetApprox.MinCutWordGate
@[expose] public section
namespace QuartetApprox.MinCut.Word
open WordProgram

/-- Concrete decomposition of an encoded array at a selected entry. -/
structure ArrayReadData where
  before : List (List Bool)
  after : List (List Bool)
  value : List Bool

def ArrayReadData.code (d : ArrayReadData) : List Bool := encodeWords (d.before++d.value::d.after)

/-- Concrete decomposition of a row-encoded matrix at a selected entry. -/
structure MatrixReadData where
  rowBefore : List (List Bool)
  rowAfter : List (List Bool)
  colBefore : List (List Bool)
  colAfter : List (List Bool)
  value : List Bool

def MatrixReadData.row (d : MatrixReadData) : List Bool := encodeWords (d.colBefore++d.value::d.colAfter)
def MatrixReadData.code (d : MatrixReadData) : List Bool := encodeWords (d.rowBefore++d.row::d.rowAfter)

/-- Registers0..5 are the saved capacity matrix, offset-flow matrix, path array,
source index, target index and W. Registers6..9 receive the four fetched words;
registers10..13 are private work. -/
def fetchXSlots : Fin 6 → Fin 14 := ![2,3,10,6,11,12]
def fetchYSlots : Fin 6 → Fin 14 := ![2,4,10,7,11,12]
def fetchCapSlots : Fin 8 → Fin 14 := ![0,3,4,10,11,8,12,13]
def fetchFlowSlots : Fin 8 → Fin 14 := ![1,3,4,10,11,9,12,13]
def fetchGateSlots : Fin 9 → Fin 14 := ![6,7,9,8,5,10,11,12,13]

theorem fetchXSlots_injective : Function.Injective fetchXSlots := by decide
theorem fetchYSlots_injective : Function.Injective fetchYSlots := by decide
theorem fetchCapSlots_injective : Function.Injective fetchCapSlots := by decide
theorem fetchFlowSlots_injective : Function.Injective fetchFlowSlots := by decide
theorem fetchGateSlots_injective : Function.Injective fetchGateSlots := by decide

noncomputable def fetchedX (d : ArrayReadData) (r : RegisterFile 13) := arrayRegisters fetchXSlots d.after d.value r
noncomputable def fetchedY (d : ArrayReadData) (r : RegisterFile 13) := arrayRegisters fetchYSlots d.after d.value r
noncomputable def fetchedCap (d : MatrixReadData) (r : RegisterFile 13) := matrixRegisters fetchCapSlots d.rowAfter d.row d.colAfter d.value r
noncomputable def fetchedFlow (d : MatrixReadData) (r : RegisterFile 13) := matrixRegisters fetchFlowSlots d.rowAfter d.row d.colAfter d.value r

noncomputable def fetchedRegisters (px py : ArrayReadData) (cap flow : MatrixReadData) (r : RegisterFile 13) :=
  fetchedFlow flow (fetchedCap cap (fetchedY py (fetchedX px r)))

noncomputable def fetchRegisters (px py : ArrayReadData) (cap flow : MatrixReadData)
    (a c W : Nat) (r : RegisterFile 13) :=
  residualRegisters (gateSlots fetchGateSlots) a c W (fetchedRegisters px py cap flow r)

def fetchProgram := sequence (arrayProgram fetchXSlots)
  (sequence (arrayProgram fetchYSlots)
    (sequence (matrixProgram fetchCapSlots) (sequence (matrixProgram fetchFlowSlots) (gateProgram fetchGateSlots))))

def fetchTerminal (a c W : Nat) (px py : List Bool) : Control fetchProgram :=
  .second (.second (.second (.second
    (.second (.second (.second (.second (.second (.second (UnaryCompare.result a (W+c)))))))
      (.second (wordStatus px) (wordStatus py))))))

def fetchFlag (q : Control fetchProgram) : Bool :=
  match q with
  | .second (.second (.second (.second test))) => gateFlag fetchGateSlots test
  | _ => false

theorem fetchFlag_terminal (a c W : Nat) (px py : List Bool) :
    fetchFlag (fetchTerminal a c W px py)=true ↔ a<W+c ∧ px≠[] ∧ py=[] :=
  gateFlag_terminal fetchGateSlots a c W px py

theorem fetchedX_frame (d : ArrayReadData) (r : RegisterFile 13) (j : Fin 14)
    (h6 : j≠6) (h10 : j≠10) (h11 : j≠11) (h12 : j≠12) : fetchedX d r j=r j := by
  exact array_frame fetchXSlots fetchXSlots_injective d.after d.value r j h10 h6 h11 h12

theorem fetchedY_frame (d : ArrayReadData) (r : RegisterFile 13) (j : Fin 14)
    (h7 : j≠7) (h10 : j≠10) (h11 : j≠11) (h12 : j≠12) : fetchedY d r j=r j := by
  exact array_frame fetchYSlots fetchYSlots_injective d.after d.value r j h10 h7 h11 h12

theorem fetchedCap_frame (d : MatrixReadData) (r : RegisterFile 13) (j : Fin 14)
    (h8 : j≠8) (h10 : j≠10) (h11 : j≠11) (h12 : j≠12) (h13 : j≠13) : fetchedCap d r j=r j := by
  exact matrix_frame fetchCapSlots fetchCapSlots_injective d.rowAfter d.row d.colAfter d.value r j h10 h11 h8 h12 h13

theorem fetchedFlow_frame (d : MatrixReadData) (r : RegisterFile 13) (j : Fin 14)
    (h9 : j≠9) (h10 : j≠10) (h11 : j≠11) (h12 : j≠12) (h13 : j≠13) : fetchedFlow d r j=r j := by
  exact matrix_frame fetchFlowSlots fetchFlowSlots_injective d.rowAfter d.row d.colAfter d.value r j h10 h11 h9 h12 h13

theorem fetchedRegisters_sources (px py : ArrayReadData) (cap flow : MatrixReadData) (r : RegisterFile 13)
    (j : Fin 6) : fetchedRegisters px py cap flow r (Fin.castLE (by decide : 6≤14) j)=r (Fin.castLE (by decide : 6≤14) j) := by
  fin_cases j
  all_goals unfold fetchedRegisters
  all_goals rw [fetchedFlow_frame _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide),
    fetchedCap_frame _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide),
    fetchedY_frame _ _ _ (by decide) (by decide) (by decide) (by decide),
    fetchedX_frame _ _ _ (by decide) (by decide) (by decide) (by decide)]

def sourceSlot (j : Fin 6) : Fin 14 := Fin.castLE (by decide : 6≤14) j

theorem fetchedX_sources (d : ArrayReadData) (r : RegisterFile 13) (j : Fin 6) :
    fetchedX d r (sourceSlot j)=r (sourceSlot j) := by
  fin_cases j
  all_goals exact fetchedX_frame _ _ _ (by decide) (by decide) (by decide) (by decide)

theorem fetchedY_sources (d : ArrayReadData) (r : RegisterFile 13) (j : Fin 6) :
    fetchedY d r (sourceSlot j)=r (sourceSlot j) := by
  fin_cases j
  all_goals exact fetchedY_frame _ _ _ (by decide) (by decide) (by decide) (by decide)

theorem fetchedCap_sources (d : MatrixReadData) (r : RegisterFile 13) (j : Fin 6) :
    fetchedCap d r (sourceSlot j)=r (sourceSlot j) := by
  fin_cases j
  all_goals exact fetchedCap_frame _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide)

theorem fetchedRegisters_values (px py : ArrayReadData) (cap flow : MatrixReadData) (r : RegisterFile 13) :
    fetchedRegisters px py cap flow r 6=px.value ∧ fetchedRegisters px py cap flow r 7=py.value ∧
      fetchedRegisters px py cap flow r 8=cap.value ∧ fetchedRegisters px py cap flow r 9=flow.value := by
  constructor
  · unfold fetchedRegisters
    rw [fetchedFlow_frame _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide),
      fetchedCap_frame _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide),
      fetchedY_frame _ _ _ (by decide) (by decide) (by decide) (by decide)]
    exact array_value fetchXSlots fetchXSlots_injective _ _ _
  constructor
  · unfold fetchedRegisters
    rw [fetchedFlow_frame _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide),
      fetchedCap_frame _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact array_value fetchYSlots fetchYSlots_injective _ _ _
  constructor
  · unfold fetchedRegisters
    rw [fetchedFlow_frame _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact matrix_value fetchCapSlots fetchCapSlots_injective _ _ _ _ _
  · exact matrix_value fetchFlowSlots fetchFlowSlots_injective flow.rowAfter flow.row flow.colAfter flow.value
      (fetchedCap cap (fetchedY py (fetchedX px r)))

end QuartetApprox.MinCut.Word
