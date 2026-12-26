module
public import QuartetApprox.MinCutWordLocalParseCount
@[expose] public section
namespace QuartetApprox.MinCut.Word.LocalParse
open WordProgram

def copyInput : Fin 3 → Fin 8 := ![0,5,7]
def readField : Fin 2 → Fin 8 := ![5,6]
def moveFirst : Fin 2 → Fin 8 := ![6,1]
def moveSecond : Fin 2 → Fin 8 := ![6,2]
theorem copyInput_injective : Function.Injective copyInput := by decide
theorem readField_injective : Function.Injective readField := by decide
theorem moveFirst_injective : Function.Injective moveFirst := by decide
theorem moveSecond_injective : Function.Injective moveSecond := by decide

def fields := sequence (copyProgram copyInput)
  (sequence (AugmentRead.program readField)
    (sequence (clearProgram (1 : Fin 8))
      (sequence (addProgram moveFirst)
        (sequence (AugmentRead.program readField)
          (sequence (clearProgram (2 : Fin 8)) (addProgram moveSecond))))))

theorem read_bound {K : Nat} (slot : Fin 2 → Fin (K+1)) (word rest : List Bool)
    (r : RegisterFile K) (S : Nat) (small : WordBound S r)
    (source : r (slot 0)=encodeWord word++rest) : WordBound S (AugmentRead.output slot word rest r) := by
  have size := small (slot 0)
  rw [source,List.length_append,encodeWord_length] at size
  exact (small.update _ _ _ rest (by omega)).update _ _ _ word.reverse (by simp; omega)

/-- Parse the two literal outer fields while preserving the original input
word. Both returned fields retain their original bit order. -/
theorem fields_runs (a b : List Bool) (S : Nat) (r : RegisterFile 7) (small : WordBound S r)
    (source : r 0=encodeWords [a,b]) :
    fields.Runs (40*(S+1)) r (fun final => final 0=r 0 ∧ final 1=a ∧ final 2=b ∧
      final 3=r 3 ∧ final 4=r 4 ∧ final 5=[] ∧ final 6=[] ∧ final 7=[] ∧ WordBound S final) := by
  let r1 := copyRegisters copyInput r
  let r2 := AugmentRead.output readField a (encodeWords [b]) r1
  let r3 := Function.update r2 (1 : Fin 8) []
  let r4 := moveRegisters moveFirst a.reverse [] r3
  let r5 := AugmentRead.output readField b [] r4
  let r6 := Function.update r5 (2 : Fin 8) []
  let r7 := moveRegisters moveSecond b.reverse [] r6
  have hcopy := copyProgram_eval copyInput copyInput_injective r
  have input1 : r1 (readField 0)=encodeWord a++encodeWords [b] := by
    simpa [r1,copyRegisters,copyInput,readField,source] using copyRegisters_target copyInput r
  have hread1 := AugmentRead.read_eval readField readField_injective a (encodeWords [b]) r1 input1
  have hclear1 := eval_clearProgram (1 : Fin 8) r2
  have ha : r3 (moveFirst 0)=a.reverse := by
    simp [r3,r2,AugmentRead.output,readField,moveFirst,Function.update]
  have hmove1 := eval_move moveFirst moveFirst_injective a.reverse [] r3 ha (Function.update_self _ _ _)
  have input2 : r4 (readField 0)=encodeWord b++[] := by
    simp [r4,moveRegisters,moveFirst,r3,r2,AugmentRead.output,readField,Function.update]
  have hread2 := AugmentRead.read_eval readField readField_injective b [] r4 input2
  have hclear2 := eval_clearProgram (2 : Fin 8) r5
  have hb : r6 (moveSecond 0)=b.reverse := by
    simp [r6,r5,AugmentRead.output,readField,moveSecond,Function.update]
  have hmove2 := eval_move moveSecond moveSecond_injective b.reverse [] r6 hb (Function.update_self _ _ _)
  have h67 := sequence_eval (clearProgram (2 : Fin 8)) (addProgram moveSecond) _ _ _ _ _ hclear2 hmove2
  have h567 := sequence_eval (AugmentRead.program readField) _ _ _ _ _ _ hread2 h67
  have h4567 := sequence_eval (addProgram moveFirst) _ _ _ _ _ _ hmove1 h567
  have h34567 := sequence_eval (clearProgram (1 : Fin 8)) _ _ _ _ _ _ hclear1 h4567
  have h234567 := sequence_eval (AugmentRead.program readField) _ _ _ _ _ _ hread1 h34567
  have hall := sequence_eval (copyProgram copyInput) _ _ _ _ _ _ hcopy h234567
  have b1 := AugmentMatrix.copy_bound copyInput r S small
  have b2 := read_bound readField a (encodeWords [b]) r1 S b1 input1
  have b3 := WordBound.update S r2 b2 1 [] (by simp)
  have aSize : a.length≤S := by
    have h := b2 6
    simpa [r2,AugmentRead.output,readField] using h
  have b4 : WordBound S r4 := by
    dsimp only [r4,moveRegisters]
    exact (b3.update _ _ _ [] (by simp)).update _ _ _ _ (by simpa using aSize)
  have b5 := read_bound readField b [] r4 S b4 input2
  have b6 := WordBound.update S r5 b5 2 [] (by simp)
  have bSize : b.length≤S := by
    have h := b5 6
    simpa [r5,AugmentRead.output,readField] using h
  have b7 : WordBound S r7 := by
    dsimp only [r7,moveRegisters]
    exact (b6.update _ _ _ [] (by simp)).update _ _ _ _ (by simpa using bSize)
  let budget := (r 5).length+(r 7).length+7*(r 0).length+10+
    ((r1 6).length+3*a.length+5)+((r2 1).length+2)+(2*a.reverse.length+2)+
      ((r4 6).length+3*b.length+5)+((r5 2).length+2)+(2*b.reverse.length+2)+6
  have hr : fields.Runs budget r (fun final => final 0=r 0 ∧ final 1=a ∧ final 2=b ∧
      final 3=r 3 ∧ final 4=r 4 ∧ final 5=[] ∧ final 6=[] ∧ final 7=[] ∧ WordBound S final) := by
    refine ⟨⟨.second (.second (.second (.second (.second (.second .halt))))),r7⟩,?_,?_,?_,?_,?_,?_,?_,?_,?_,b7⟩
    · convert hall using 1
      · simp only [fields,WordProgram.sequence,WordConfig.mapState]
        congr 1
        dsimp only [budget,copyInput,readField,Matrix.cons_val]
        omega
      · simp only [WordConfig.mapState,r7]
    all_goals simp [r7,moveRegisters,moveSecond,r6,r5,AugmentRead.output,readField,r4,moveFirst,r3,r2,r1,copyRegisters,copyInput,Function.update]
  apply hr.mono
  have h0 := small 0
  have h5 := small 5
  have h7 := small 7
  have h16 : (r1 6).length≤S := b1 6
  have h21 : (r2 1).length≤S := b2 1
  have h46 := b4 6
  have h52 : (r5 2).length≤S := b5 2
  dsimp only [budget]
  simp only [List.length_reverse]
  omega

theorem fields_finite : Finite (Control fields) := by infer_instance

end QuartetApprox.MinCut.Word.LocalParse
