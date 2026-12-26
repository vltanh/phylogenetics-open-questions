module
public import QuartetApprox.MinCutWordAdvance
@[expose] public section
namespace QuartetApprox.MinCut.Word.PathAdvance
open WordProgram

set_option maxHeartbeats 3000000 in
theorem eval_program {n : Nat} (state : Flow.SearchState (Fin n)) (x y : Fin n)
    (r : RegisterFile 20) (S : Nat) (size : WordBound S r)
    (paths : r 2=stateArray state) (hx : r 15=nodeWord x) (hy : r 16=nodeWord y) :
    program.eval (clock state x y r S) ⟨program.start,r⟩=
      some ⟨.second (.second (.second (.second (.second (.second (.second (true))))))),output state x y r⟩ := by
  let a := copiedX r
  let b := copiedY r
  let c := fetched state x r
  let d := copiedHead state x r
  let e := prefixed state x y r
  let f := cleared state x y r
  let g := replaced state x y r
  have hbSize : WordBound S b := copy_bound copyY a S (copy_bound copyX r S size)
  have hb2 : b 2=stateArray state := by simpa [b,copiedY,copiedX,copyRegisters,copyX,copyY] using paths
  have hb3 : b 3=nodeWord x := by simpa [b,copiedY,copiedX,copyRegisters,copyX,copyY] using hx
  have hb4 : b 4=nodeWord y := by simpa [b,copiedY,copiedX,copyRegisters,copyX,copyY] using hy
  have hb16 : b 16=nodeWord y := by simpa [b,copiedY,copiedX,copyRegisters,copyX,copyY] using hy
  have readCode : encodeWords ((stateReadAt state x).before++stateWord state x::(stateReadAt state x).after)=
      stateArray state := by
    rw [← stateReadAt_value state x]
    exact stateReadAt_code state x
  have readIndex : List.replicate (stateReadAt state x).before.length true=nodeWord x := by
    rw [stateReadAt_index]
    rfl
  have get := eval_array_linear readX readX_injective (stateReadAt state x).before
    (stateReadAt state x).after (stateWord state x) b S hbSize
    (by simpa only [readX,Matrix.cons_val_zero] using hb2.trans readCode.symm)
    (by simpa [readX,readIndex] using hb3)
  have keep (j : Fin 21) (h7 : j≠7) (h6 : j≠6) (h8 : j≠8) (h9 : j≠9) : c j=b j :=
    array_frame readX readX_injective _ _ b j h7 h6 h8 h9
  have hc2 : c 2=stateArray state := (keep 2 (by decide) (by decide) (by decide) (by decide)).trans hb2
  have hc4 : c 4=nodeWord y := (keep 4 (by decide) (by decide) (by decide) (by decide)).trans hb4
  have hc16 : c 16=nodeWord y := (keep 16 (by decide) (by decide) (by decide) (by decide)).trans hb16
  have hc6 : c 6=stateWord state x := array_value readX readX_injective _ _ b
  have hd2 : d 2=stateArray state := by simpa [d,copiedHead,copyRegisters,copyHead] using hc2
  have hd4 : d 4=nodeWord y := by simpa [d,copiedHead,copyRegisters,copyHead] using hc4
  have hd6 : d 6=stateWord state x := by simpa [d,copiedHead,copyRegisters,copyHead] using hc6
  have hd10 : d 10=(nodeWord y).reverse := by
    simpa [d,copiedHead,copyRegisters,copyHead,nodeWord] using hc16
  have he2 : e 2=stateArray state := by simpa [e,prefixed,prepended,prependHead] using hd2
  have he4 : e 4=nodeWord y := by simpa [e,prefixed,prepended,prependHead] using hd4
  have he6 : e 6=encodeWord (nodeWord y)++stateWord state x := by
    simp [e,prefixed,prepended,prependHead]
  have hf2 : f 2=(stateReadAt state y).code := by
    simpa [f,cleared,stateReadAt_code] using he2
  have hf4 : f 4=List.replicate (stateReadAt state y).before.length true := by
    simpa [f,cleared,stateReadAt_index,nodeWord] using he4
  have hf6 : f 6=encodeWord (nodeWord y)++stateWord state x := by
    simpa [f,cleared] using he6
  have hf7 : f 7=[] := Function.update_self _ _ _
  have hxRun := copyProgram_eval copyX copyX_injective r
  have hyRun := copyProgram_eval copyY copyY_injective a
  have headRun := copyProgram_eval copyHead copyHead_injective c
  have prefixRun := eval_prepend prependHead prependHead_injective (nodeWord y) (stateWord state x) d hd10 hd6
  have prefixRun' : (prependProgram prependHead).eval (3*y.val+3) ⟨.delimiter,d⟩=some ⟨.halt,e⟩ := by
    simpa only [nodeWord,List.length_replicate,e,prefixed] using prefixRun
  have clearRun : (clearProgram (7 : Fin 21)).eval ((e 7).length+2) ⟨false,e⟩=some ⟨true,f⟩ :=
    eval_clearProgram 7 e
  have writeRun := eval_writeAt replacePath replacePath_injective
    (stateReadAt state y).before (stateReadAt state y).after (stateReadAt state y).value
    (encodeWord (nodeWord y)++stateWord state x) f hf2 hf4 hf6 hf7
  have writeRun' : (writeAtProgram replacePath).eval
      (10*((stateArray state).length+(encodeWord (nodeWord y)++stateWord state x).length+1))
      ⟨.check,f⟩=some ⟨.halt,g⟩ := by
    change (writeAtProgram replacePath).eval
      (10*((stateReadAt state y).code.length+(encodeWord (nodeWord y)++stateWord state x).length+1))
      ⟨.check,f⟩=some ⟨.halt,g⟩ at writeRun
    rw [stateReadAt_code] at writeRun
    exact writeRun
  have flagRun : (clearProgram (14 : Fin 21)).eval ((g 14).length+2) ⟨false,g⟩=
      some ⟨true,output state x y r⟩ := eval_clearProgram 14 g
  let p8 := clearProgram (14 : Fin 21)
  let p7 := sequence (writeAtProgram replacePath) p8
  let p6 := sequence (clearProgram (7 : Fin 21)) p7
  let p5 := sequence (prependProgram prependHead) p6
  let p4 := sequence (copyProgram copyHead) p5
  let p3 := sequence (arrayProgram readX) p4
  let p2 := sequence (copyProgram copyY) p3
  have h7 := sequence_eval (writeAtProgram replacePath) p8 _ _ _ _ _ writeRun' flagRun
  have h6 := sequence_eval (clearProgram (7 : Fin 21)) p7 _ _ _ _ _ clearRun h7
  have h5 := sequence_eval (prependProgram prependHead) p6 _ _ _ _ _ prefixRun' h6
  have h4 := sequence_eval (copyProgram copyHead) p5 _ _ _ _ _ headRun h5
  have h3 := sequence_eval (arrayProgram readX) p4 _ _ _ _ _ get h4
  have h2 := sequence_eval (copyProgram copyY) p3 _ _ _ _ _ hyRun h3
  have h1 := sequence_eval (copyProgram copyX) p2 _ _ _ _ _ hxRun h2
  change program.eval _ ⟨program.start,r⟩=some _ at h1
  convert h1 using 1 <;> congr 1
  dsimp [clock,copyClock,a,b,c,d,e,f,g]
  omega

end QuartetApprox.MinCut.Word.PathAdvance
