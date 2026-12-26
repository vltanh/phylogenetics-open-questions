module
public import QuartetApprox.MinCutWordInitializeRepeatRun
public import QuartetApprox.MinCutWordAugmentEdgeData
@[expose] public section
namespace QuartetApprox.MinCut.Word.Initialize
open WordProgram

def zeroRow (n W : Nat) := encodeWords (List.replicate n (List.replicate W true))
def zeroMatrix (n W : Nat) := encodeWords (List.replicate n (zeroRow n W))

theorem zeroMatrix_code (n W : Nat) : zeroMatrix n W=flowArray W (fun _ _ : Fin n => 0) := by
  simp [zeroMatrix,zeroRow,flowArray,matrixArray,Flow.encodedFlow,List.map_const]

theorem zeroMatrix_size (n W S : Nat) (storage : storageBound n W≤S) : (zeroMatrix n W).length≤S := by
  rw [zeroMatrix_code]
  exact AugmentEdge.matrixArray_bound _ W S (by
    intro u v
    simp [Flow.encodedFlow]
    omega) storage

theorem zeroRow_size (n W S : Nat) (storage : storageBound n W≤S) : (zeroRow n W).length≤S := by
  have hm := zeroMatrix_size n W S storage
  cases n with
  | zero => simp [zeroRow]
  | succ n =>
    rw [zeroMatrix,InitializeRepeat.repeated_length] at hm
    have hp := Nat.mul_le_mul_right (2*(zeroRow (n+1) W).length+1) (show 1≤n+1 by omega)
    omega

theorem empty_words (n : Nat) : encodeWords (List.replicate n [])=List.replicate n false := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ,ih]

theorem initial_code (n : Nat) (positive : 0<n) :
    stateArray (Flow.initial (⟨0,positive⟩ : Fin n))=true::List.replicate (n+1) false := by
  cases n with
  | zero => omega
  | succ n =>
    have tails : (List.finRange n).map (fun i => stateWord (Flow.initial (0 : Fin (n+1))) i.succ)=
        List.replicate n [] := by
      simp [stateWord,Flow.initial,List.map_const]
    change encodeWords ((List.finRange (n+1)).map (stateWord (Flow.initial (0 : Fin (n+1)))))=_
    rw [List.finRange_succ,List.map_cons,List.map_map]
    change encodeWords (stateWord (Flow.initial (0 : Fin (n+1))) 0::
      (List.finRange n).map (fun i => stateWord (Flow.initial (0 : Fin (n+1))) i.succ))=_
    rw [tails,encodeWords_cons,empty_words]
    simp [stateWord,Flow.initial,pathWord,nodeWord,List.replicate_succ]

theorem initial_size (n W S : Nat) (positive : 0<n) (storage : storageBound n W≤S) : n+2≤S := by
  apply le_trans _ storage
  unfold storageBound
  nlinarith [Nat.zero_le (n*(n*(4*W+1))),Nat.zero_le (n*(n*(2*n+1)))]

end QuartetApprox.MinCut.Word.Initialize
