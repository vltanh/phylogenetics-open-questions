module
public import QuartetApprox.TreeWordGlobalLoopsDecodeData
@[expose] public section
namespace QuartetApprox.TreeWordGlobal.Loops

/-- A bounded literal slice is exactly the corresponding finite tuple. -/
theorem slice_ofFn (tuple : List Nat) (offset size : Nat) (enough : offset+size≤tuple.length) :
    (tuple.drop offset).take size=List.ofFn (fun i : Fin size => tuple.getD (offset+i.val) 0) := by
  apply List.ext_getElem
  · simp only [List.length_take,List.length_drop,List.length_ofFn]; omega
  · intro i hi hj
    have his : i<size := by simpa only [List.length_ofFn] using hj
    simp only [List.getElem_take,List.getElem_drop,List.getElem_ofFn,
      getD_at tuple (offset+i) (by omega)]

theorem zip_ofFn {k : Nat} (f g : Fin k → Nat) :
    (List.ofFn f).zip (List.ofFn g)=List.ofFn (fun i => (f i,g i)) := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp only [List.getElem_zip,List.getElem_ofFn]

theorem tupleEdits_eq_zip (b r : Nat) (tuple : List Nat) (len : tuple.length=b+2*r) :
    tupleEdits b r tuple=((tuple.drop b).take r).zip ((tuple.drop (b+r)).take r) := by
  rw [slice_ofFn tuple b r (by omega),slice_ofFn tuple (b+r) r (by omega),zip_ofFn]
  rfl

end QuartetApprox.TreeWordGlobal.Loops
