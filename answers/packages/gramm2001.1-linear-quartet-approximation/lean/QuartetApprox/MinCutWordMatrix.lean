module
public import QuartetApprox.MinCutWordArray
@[expose] public section
namespace QuartetApprox.MinCut.Word
open WordProgram
variable {K : Nat}

def matrixOuterSlots (slot : Fin 8 → Fin (K+1)) : Fin 6 → Fin (K+1) := fun i => slot (![0,1,4,3,6,7] i)
def matrixInnerSlots (slot : Fin 8 → Fin (K+1)) : Fin 6 → Fin (K+1) := fun i => slot (![3,2,4,5,6,7] i)

theorem matrixOuterSlots_injective (slot : Fin 8 → Fin (K+1)) (hi : Function.Injective slot) :
    Function.Injective (matrixOuterSlots slot) := by
  apply hi.comp
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all

theorem matrixInnerSlots_injective (slot : Fin 8 → Fin (K+1)) (hi : Function.Injective slot) :
    Function.Injective (matrixInnerSlots slot) := by
  apply hi.comp
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all

/-- Two literal readonly array scans access a matrix entry. Slots0,1,2 are
saved matrix/row/column;3 holds the decoded row and5 the selected word. -/
def matrixProgram (slot : Fin 8 → Fin (K+1)) :=
  sequence (arrayProgram (matrixOuterSlots slot)) (arrayProgram (matrixInnerSlots slot))

noncomputable def matrixRegisters (slot : Fin 8 → Fin (K+1)) (rowAfter : List (List Bool))
    (rowWord : List Bool) (colAfter : List (List Bool)) (word : List Bool) (r : RegisterFile K) :=
  arrayRegisters (matrixInnerSlots slot) colAfter word
    (arrayRegisters (matrixOuterSlots slot) rowAfter rowWord r)

noncomputable def matrixClock (slot : Fin 8 → Fin (K+1)) (rowBefore rowAfter colBefore colAfter : List (List Bool))
    (word : List Bool) (r : RegisterFile K) :=
  let rowWord := encodeWords (colBefore++word::colAfter)
  arrayClock (matrixOuterSlots slot) rowBefore rowAfter rowWord r+
    arrayClock (matrixInnerSlots slot) colBefore colAfter word
      (arrayRegisters (matrixOuterSlots slot) rowAfter rowWord r)+1

theorem eval_matrix (slot : Fin 8 → Fin (K+1)) (hi : Function.Injective slot)
    (rowBefore rowAfter colBefore colAfter : List (List Bool)) (word : List Bool) (r : RegisterFile K)
    (ha : r (slot 0)=encodeWords (rowBefore++encodeWords (colBefore++word::colAfter)::rowAfter))
    (hx : r (slot 1)=List.replicate rowBefore.length true)
    (hy : r (slot 2)=List.replicate colBefore.length true) :
    (matrixProgram slot).eval (matrixClock slot rowBefore rowAfter colBefore colAfter word r)
      ⟨(matrixProgram slot).start,r⟩=
      some ⟨.second (.second .halt),matrixRegisters slot rowAfter (encodeWords (colBefore++word::colAfter)) colAfter word r⟩ := by
  let rowWord := encodeWords (colBefore++word::colAfter)
  let got := arrayRegisters (matrixOuterSlots slot) rowAfter rowWord r
  have hout := eval_array (matrixOuterSlots slot) (matrixOuterSlots_injective slot hi)
    rowBefore rowAfter rowWord r (by simpa [matrixOuterSlots,rowWord] using ha)
    (by simpa [matrixOuterSlots] using hx)
  have hrow : got (slot 3)=rowWord := by
    exact array_value (matrixOuterSlots slot) (matrixOuterSlots_injective slot hi) rowAfter rowWord r
  have hcol : got (slot 2)=List.replicate colBefore.length true := by
    have he := array_frame (matrixOuterSlots slot) (matrixOuterSlots_injective slot hi) rowAfter rowWord r (slot 2)
      (by simp [matrixOuterSlots,hi.eq_iff]) (by simp [matrixOuterSlots,hi.eq_iff])
      (by simp [matrixOuterSlots,hi.eq_iff]) (by simp [matrixOuterSlots,hi.eq_iff])
    exact he.trans hy
  have hin := eval_array (matrixInnerSlots slot) (matrixInnerSlots_injective slot hi)
    colBefore colAfter word got (by simpa [matrixInnerSlots,rowWord] using hrow)
    (by simpa [matrixInnerSlots] using hcol)
  have hall := sequence_eval (arrayProgram (matrixOuterSlots slot)) (arrayProgram (matrixInnerSlots slot))
    _ _ _ _ _ hout hin
  simpa only [matrixProgram,matrixClock,WordProgram.sequence,WordConfig.mapState,matrixRegisters,rowWord,got] using hall

theorem matrix_value (slot : Fin 8 → Fin (K+1)) (hi : Function.Injective slot)
    (rowAfter : List (List Bool)) (rowWord : List Bool) (colAfter : List (List Bool))
    (word : List Bool) (r : RegisterFile K) :
    matrixRegisters slot rowAfter rowWord colAfter word r (slot 5)=word := by
  exact array_value (matrixInnerSlots slot) (matrixInnerSlots_injective slot hi) colAfter word _

theorem matrix_frame (slot : Fin 8 → Fin (K+1)) (hi : Function.Injective slot)
    (rowAfter : List (List Bool)) (rowWord : List Bool) (colAfter : List (List Bool))
    (word : List Bool) (r : RegisterFile K) (j : Fin (K+1))
    (h3 : j≠slot 3) (h4 : j≠slot 4) (h5 : j≠slot 5) (h6 : j≠slot 6) (h7 : j≠slot 7) :
    matrixRegisters slot rowAfter rowWord colAfter word r j=r j := by
  unfold matrixRegisters
  rw [array_frame (matrixInnerSlots slot) (matrixInnerSlots_injective slot hi) colAfter word _ j
    (by simpa [matrixInnerSlots] using h4) (by simpa [matrixInnerSlots] using h5)
    (by simpa [matrixInnerSlots] using h6) (by simpa [matrixInnerSlots] using h7)]
  exact array_frame (matrixOuterSlots slot) (matrixOuterSlots_injective slot hi) rowAfter rowWord r j
    (by simpa [matrixOuterSlots] using h4) (by simpa [matrixOuterSlots] using h3)
    (by simpa [matrixOuterSlots] using h6) (by simpa [matrixOuterSlots] using h7)

theorem matrixRegisters_size (slot : Fin 8 → Fin (K+1)) (hi : Function.Injective slot)
    (rowBefore rowAfter colBefore colAfter : List (List Bool)) (word : List Bool)
    (r : RegisterFile K) (S : Nat) (size : ∀ i,(r i).length≤S)
    (ha : r (slot 0)=encodeWords (rowBefore++encodeWords (colBefore++word::colAfter)::rowAfter)) :
    ∀ i,(matrixRegisters slot rowAfter (encodeWords (colBefore++word::colAfter)) colAfter word r i).length≤S := by
  have hsz := arrayRegisters_size (matrixOuterSlots slot) (matrixOuterSlots_injective slot hi)
    rowBefore rowAfter (encodeWords (colBefore++word::colAfter)) r S size (by simpa [matrixOuterSlots] using ha)
  exact arrayRegisters_size (matrixInnerSlots slot) (matrixInnerSlots_injective slot hi)
    colBefore colAfter word _ S hsz (array_value (matrixOuterSlots slot) (matrixOuterSlots_injective slot hi) rowAfter _ r)

theorem matrixClock_linear (slot : Fin 8 → Fin (K+1)) (hi : Function.Injective slot)
    (rowBefore rowAfter colBefore colAfter : List (List Bool)) (word : List Bool)
    (r : RegisterFile K) (S : Nat) (size : ∀ i,(r i).length≤S)
    (ha : r (slot 0)=encodeWords (rowBefore++encodeWords (colBefore++word::colAfter)::rowAfter)) :
    matrixClock slot rowBefore rowAfter colBefore colAfter word r≤67*(S+1) := by
  have hsz := arrayRegisters_size (matrixOuterSlots slot) (matrixOuterSlots_injective slot hi)
    rowBefore rowAfter (encodeWords (colBefore++word::colAfter)) r S size (by simpa [matrixOuterSlots] using ha)
  have hout := arrayClock_linear (matrixOuterSlots slot) rowBefore rowAfter (encodeWords (colBefore++word::colAfter))
    r S size (by simpa [matrixOuterSlots] using ha)
  have hin := arrayClock_linear (matrixInnerSlots slot) colBefore colAfter word _ S hsz
    (array_value (matrixOuterSlots slot) (matrixOuterSlots_injective slot hi) rowAfter _ r)
  dsimp only [matrixClock]
  omega

theorem eval_matrix_linear (slot : Fin 8 → Fin (K+1)) (hi : Function.Injective slot)
    (rowBefore rowAfter colBefore colAfter : List (List Bool)) (word : List Bool)
    (r : RegisterFile K) (S : Nat) (size : ∀ i,(r i).length≤S)
    (ha : r (slot 0)=encodeWords (rowBefore++encodeWords (colBefore++word::colAfter)::rowAfter))
    (hx : r (slot 1)=List.replicate rowBefore.length true)
    (hy : r (slot 2)=List.replicate colBefore.length true) :
    (matrixProgram slot).eval (67*(S+1)) ⟨(matrixProgram slot).start,r⟩=
      some ⟨.second (.second .halt),matrixRegisters slot rowAfter (encodeWords (colBefore++word::colAfter)) colAfter word r⟩ := by
  have he := eval_matrix slot hi rowBefore rowAfter colBefore colAfter word r ha hx hy
  have hb := matrixClock_linear slot hi rowBefore rowAfter colBefore colAfter word r S size ha
  have hp := (matrixProgram slot).eval_add_fuel _ (67*(S+1)-matrixClock slot rowBefore rowAfter colBefore colAfter word r) _ _ he
  simpa only [Nat.add_sub_of_le hb] using hp

end QuartetApprox.MinCut.Word
