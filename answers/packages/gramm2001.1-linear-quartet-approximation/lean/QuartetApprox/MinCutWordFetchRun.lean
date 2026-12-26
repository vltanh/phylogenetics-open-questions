module
public import QuartetApprox.MinCutWordFetch
@[expose] public section
namespace QuartetApprox.MinCut.Word
open WordProgram

/-- The actual four readonly lookups and residual predicate, on one concrete
fourteen-register word controller. The decomposition hypotheses describe actual
array positions; they contain no graph or scheduling correctness assumption. -/
theorem eval_fetch (px py : ArrayReadData) (cap flow : MatrixReadData)
    (a c W : Nat) (r : RegisterFile 13) (S : Nat) (size : ∀ i,(r i).length≤S)
    (hcap : r 0=cap.code) (hflow : r 1=flow.code)
    (hpx : r 2=px.code) (hpy : r 2=py.code)
    (hx : r 3=List.replicate px.before.length true)
    (hy : r 4=List.replicate py.before.length true)
    (hxc : r 3=List.replicate cap.rowBefore.length true)
    (hyc : r 4=List.replicate cap.colBefore.length true)
    (hxf : r 3=List.replicate flow.rowBefore.length true)
    (hyf : r 4=List.replicate flow.colBefore.length true)
    (hW : r 5=List.replicate W true)
    (hc : cap.value=List.replicate c true) (hf : flow.value=List.replicate a true) :
    fetchProgram.eval (270*(S+1)) ⟨fetchProgram.start,r⟩=
      some ⟨fetchTerminal a c W px.value py.value,fetchRegisters px py cap flow a c W r⟩ := by
  let rX := fetchedX px r
  let rY := fetchedY py rX
  let rC := fetchedCap cap rY
  let rF := fetchedFlow flow rC
  have keepX (j : Fin 6) : rX (sourceSlot j)=r (sourceSlot j) := fetchedX_sources px r j
  have keepY (j : Fin 6) : rY (sourceSlot j)=r (sourceSlot j) :=
    (fetchedY_sources py rX j).trans (keepX j)
  have keepC (j : Fin 6) : rC (sourceSlot j)=r (sourceSlot j) :=
    (fetchedCap_sources cap rY j).trans (keepY j)
  have keepF (j : Fin 6) : rF (sourceSlot j)=r (sourceSlot j) :=
    fetchedRegisters_sources px py cap flow r j
  have heX := eval_array_linear fetchXSlots fetchXSlots_injective px.before px.after px.value r S size
    (by simpa [fetchXSlots,ArrayReadData.code] using hpx) (by simpa [fetchXSlots] using hx)
  have sizeX : ∀ i,(rX i).length≤S := arrayRegisters_size fetchXSlots fetchXSlots_injective
    px.before px.after px.value r S size (by simpa [fetchXSlots,ArrayReadData.code] using hpx)
  have heY := eval_array_linear fetchYSlots fetchYSlots_injective py.before py.after py.value rX S sizeX
    (by simpa [fetchYSlots,sourceSlot,ArrayReadData.code] using (keepX 2).trans hpy)
    (by simpa [fetchYSlots,sourceSlot] using (keepX 4).trans hy)
  have sizeY : ∀ i,(rY i).length≤S := arrayRegisters_size fetchYSlots fetchYSlots_injective
    py.before py.after py.value rX S sizeX
    (by simpa [fetchYSlots,sourceSlot,ArrayReadData.code] using (keepX 2).trans hpy)
  have heC := eval_matrix_linear fetchCapSlots fetchCapSlots_injective cap.rowBefore cap.rowAfter cap.colBefore cap.colAfter cap.value rY S sizeY
    (by simpa [fetchCapSlots,sourceSlot,MatrixReadData.code,MatrixReadData.row] using (keepY 0).trans hcap)
    (by simpa [fetchCapSlots,sourceSlot] using (keepY 3).trans hxc)
    (by simpa [fetchCapSlots,sourceSlot] using (keepY 4).trans hyc)
  have sizeC : ∀ i,(rC i).length≤S := matrixRegisters_size fetchCapSlots fetchCapSlots_injective
    cap.rowBefore cap.rowAfter cap.colBefore cap.colAfter cap.value rY S sizeY
    (by simpa [fetchCapSlots,sourceSlot,MatrixReadData.code,MatrixReadData.row] using (keepY 0).trans hcap)
  have heF := eval_matrix_linear fetchFlowSlots fetchFlowSlots_injective flow.rowBefore flow.rowAfter flow.colBefore flow.colAfter flow.value rC S sizeC
    (by simpa [fetchFlowSlots,sourceSlot,MatrixReadData.code,MatrixReadData.row] using (keepC 1).trans hflow)
    (by simpa [fetchFlowSlots,sourceSlot] using (keepC 3).trans hxf)
    (by simpa [fetchFlowSlots,sourceSlot] using (keepC 4).trans hyf)
  have sizeF : ∀ i,(rF i).length≤S := matrixRegisters_size fetchFlowSlots fetchFlowSlots_injective
    flow.rowBefore flow.rowAfter flow.colBefore flow.colAfter flow.value rC S sizeC
    (by simpa [fetchFlowSlots,sourceSlot,MatrixReadData.code,MatrixReadData.row] using (keepC 1).trans hflow)
  have values := fetchedRegisters_values px py cap flow r
  have haF : rF 9=List.replicate a true := values.2.2.2.trans hf
  have hcF : rF 8=List.replicate c true := values.2.2.1.trans hc
  have hWF : rF 5=List.replicate W true := (keepF 5).trans hW
  have heG := eval_gate fetchGateSlots fetchGateSlots_injective a c W rF
    (by simpa [fetchGateSlots] using haF) (by simpa [fetchGateSlots] using hcF)
    (by simpa [fetchGateSlots] using hWF)
  have pxF : rF 6=px.value := values.1
  have pyF : rF 7=py.value := values.2.1
  simp only [fetchGateSlots,Matrix.cons_val_zero,Matrix.cons_val_one] at heG
  rw [pxF,pyF] at heG
  have hclock := residualClock_linear (gateSlots fetchGateSlots) a c W rF S sizeF
    (by simpa [gateSlots,fetchGateSlots] using haF)
    (by simpa [gateSlots,fetchGateSlots] using hcF)
    (by simpa [gateSlots,fetchGateSlots] using hWF)
  have hb : residualClock (gateSlots fetchGateSlots) a c W rF+8≤58*(S+1) := by omega
  have hp := (gateProgram fetchGateSlots).eval_add_fuel _
    (58*(S+1)-(residualClock (gateSlots fetchGateSlots) a c W rF+8)) _ _ heG
  have heG' : (gateProgram fetchGateSlots).eval (58*(S+1)) ⟨(gateProgram fetchGateSlots).start,rF⟩=
      some ⟨.second (.second (.second (.second (.second (.second (UnaryCompare.result a (W+c)))))))
        (.second (wordStatus px.value) (wordStatus py.value)),residualRegisters (gateSlots fetchGateSlots) a c W rF⟩ := by
    convert hp using 1 <;> congr 1 <;> exact (Nat.add_sub_of_le hb).symm
  have hFG := sequence_eval (matrixProgram fetchFlowSlots) (gateProgram fetchGateSlots) _ _ _ _ _ heF heG'
  have hCFG := sequence_eval (matrixProgram fetchCapSlots)
    (sequence (matrixProgram fetchFlowSlots) (gateProgram fetchGateSlots)) _ _ _ _ _ heC hFG
  have hYCFG := sequence_eval (arrayProgram fetchYSlots)
    (sequence (matrixProgram fetchCapSlots) (sequence (matrixProgram fetchFlowSlots) (gateProgram fetchGateSlots))) _ _ _ _ _ heY hCFG
  have hall := sequence_eval (arrayProgram fetchXSlots)
    (sequence (arrayProgram fetchYSlots)
      (sequence (matrixProgram fetchCapSlots) (sequence (matrixProgram fetchFlowSlots) (gateProgram fetchGateSlots)))) _ _ _ _ _ heX hYCFG
  let cost := 33*(S+1)+(33*(S+1)+(67*(S+1)+(67*(S+1)+58*(S+1)+1)+1)+1)+1
  have hexact : fetchProgram.eval cost ⟨fetchProgram.start,r⟩=
      some ⟨fetchTerminal a c W px.value py.value,fetchRegisters px py cap flow a c W r⟩ := by
    simpa only [fetchProgram,fetchTerminal,fetchRegisters,fetchedRegisters,WordProgram.sequence,
      WordConfig.mapState,cost,rX,rY,rC,rF,fetchedX,fetchedY,fetchedCap,fetchedFlow,MatrixReadData.row] using hall
  have hcst : cost≤270*(S+1) := by dsimp only [cost]; omega
  have padded := fetchProgram.eval_add_fuel cost (270*(S+1)-cost) _ _ hexact
  simpa only [Nat.add_sub_of_le hcst] using padded

theorem fetchedRegisters_size (px py : ArrayReadData) (cap flow : MatrixReadData)
    (r : RegisterFile 13) (S : Nat) (size : ∀ i,(r i).length≤S)
    (hcap : r 0=cap.code) (hflow : r 1=flow.code) (hpx : r 2=px.code) (hpy : r 2=py.code) :
    ∀ i,(fetchedRegisters px py cap flow r i).length≤S := by
  let rX := fetchedX px r
  let rY := fetchedY py rX
  let rC := fetchedCap cap rY
  have keepX (j : Fin 6) : rX (sourceSlot j)=r (sourceSlot j) := fetchedX_sources px r j
  have keepY (j : Fin 6) : rY (sourceSlot j)=r (sourceSlot j) :=
    (fetchedY_sources py rX j).trans (keepX j)
  have keepC (j : Fin 6) : rC (sourceSlot j)=r (sourceSlot j) :=
    (fetchedCap_sources cap rY j).trans (keepY j)
  have sizeX : ∀ i,(rX i).length≤S := arrayRegisters_size fetchXSlots fetchXSlots_injective
    px.before px.after px.value r S size (by simpa [fetchXSlots,ArrayReadData.code] using hpx)
  have sizeY : ∀ i,(rY i).length≤S := arrayRegisters_size fetchYSlots fetchYSlots_injective
    py.before py.after py.value rX S sizeX
    (by simpa [fetchYSlots,sourceSlot,ArrayReadData.code] using (keepX 2).trans hpy)
  have sizeC : ∀ i,(rC i).length≤S := matrixRegisters_size fetchCapSlots fetchCapSlots_injective
    cap.rowBefore cap.rowAfter cap.colBefore cap.colAfter cap.value rY S sizeY
    (by simpa [fetchCapSlots,sourceSlot,MatrixReadData.code,MatrixReadData.row] using (keepY 0).trans hcap)
  exact matrixRegisters_size fetchFlowSlots fetchFlowSlots_injective
    flow.rowBefore flow.rowAfter flow.colBefore flow.colAfter flow.value rC S sizeC
    (by simpa [fetchFlowSlots,sourceSlot,MatrixReadData.code,MatrixReadData.row] using (keepC 1).trans hflow)

theorem fetchRegisters_sources (px py : ArrayReadData) (cap flow : MatrixReadData)
    (a c W : Nat) (r : RegisterFile 13) (j : Fin 6) :
    fetchRegisters px py cap flow a c W r (sourceSlot j)=r (sourceSlot j) := by
  unfold fetchRegisters
  rw [residualRegisters_frame (gateSlots fetchGateSlots) a c W _ (sourceSlot j)
    (by fin_cases j <;> decide) (by fin_cases j <;> decide)
    (by fin_cases j <;> decide) (by fin_cases j <;> decide)]
  exact fetchedRegisters_sources px py cap flow r j

end QuartetApprox.MinCut.Word
