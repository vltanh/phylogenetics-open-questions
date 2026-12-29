module
public import QuartetApprox.TreeWordClassesExtra
@[expose] public section
namespace QuartetApprox.TreeWordClasses
open WordProgram
open TreeWordRelabel (unary)
set_option maxRecDepth 6000
set_option synthInstance.maxSize 30000

def classBits (value : Fin 3) : List Bool := (encodeWord (unary value.val)).reverse
def emitPrograms {K : Nat} (acc : Fin (K+1)) (value : Fin 3) :=
  TreeWordConstant.program (classBits value) acc
def emitProgram {K : Nat} (acc : Fin (K+1)) (value : Fin 3) := family (emitPrograms acc) value

theorem classBits_length (value : Fin 3) : (classBits value).length ≤ 5 := by
  simp only [classBits,List.length_reverse,encodeWord_length,unary,List.length_replicate]
  have hv := value.isLt
  omega

theorem eval_emit {K : Nat} (acc : Fin (K+1)) (value : Fin 3) (r : RegisterFile K) :
    (emitProgram acc value).eval 6 ⟨(emitProgram acc value).start,r⟩=
      some ⟨⟨value,0⟩,Function.update r acc (classBits value++r acc)⟩ := by
  have he := TreeWordConstant.eval_prepend (classBits value) acc r
  have hpad := (emitPrograms acc value).eval_add_fuel _ (6-((classBits value).length+1)) _ _ he
  have he' : (emitPrograms acc value).eval 6 ⟨(emitPrograms acc value).start,r⟩=
      some ⟨0,Function.update r acc (classBits value++r acc)⟩ := by
    have hb := classBits_length value
    have hc : (classBits value).length+1+(6-((classBits value).length+1))=6 := by omega
    rw [hc] at hpad
    rw [show (emitPrograms acc value).start=(TreeWordConstant.program (classBits value) acc).start from rfl]
    exact hpad
  have hh := family_eval (emitPrograms acc) value 6 ⟨(emitPrograms acc value).start,r⟩
  rw [he',Option.map_some] at hh
  rw [show (emitProgram acc value).start=⟨value,(emitPrograms acc value).start⟩ from rfl]
  simpa only [emitProgram,WordConfig.mapState] using hh

def FrameExceptAcc {K b : Nat} (l : Layout K b) (final reference : RegisterFile K) : Prop :=
  ∀ i,Protected l i → i≠l.acc → final i=reference i

def extraEmitProgram {K b : Nat} (l : Layout K b) (t : Tree Nat) (e : Finset Nat)
    (sources : List (TreeWordCorrection.EditSource K)) :=
  branch (extraProgram l t sources) (fun q => emitProgram l.acc (extraClassValue l t e sources q))

theorem extra_emit_runs {K b : Nat} (l : Layout K b) (h : WellFormed l)
    (t : Tree Nat) (e : Finset Nat) (sources : List (TreeWordCorrection.EditSource K)) (safe : SourcesProtected l sources)
    (edits : List (Nat×Nat)) (bounded : ∀ edit∈edits,edit.2<(edgeNames t).length)
    (n S x : Nat) (labels : Fin b → Nat) (ordered : StrictMono labels)
    (fresh : ∀ i,x≠labels i) (hx : x<n) (hn : ∀ i,labels i<n) (nS : n ≤ S)
    (oneS : 1 ≤ S) (edgeS : (edgeNames t).length ≤ S) (data : Profile) (r : RegisterFile K)
    (input : r l.profile=inputCode 3 n data) (currentWord : r l.current=unary x)
    (anchorWords : ∀ i,r (l.anchor i)=unary (labels i)) (small : WordBound S r)
    (editWords : TreeWordCorrection.SourceWords sources edits r)
    (space : (classBits (TreeWordClassData.extraClass t e (correctedIndex t
      (TreeWordTemplate.predictedIndex labels x t data) x edits bounded))++r l.acc).length ≤ S) :
    (extraEmitProgram l t e sources).Runs (extraClock b t sources.length S+7) r (fun final =>
      WordBound S final ∧ final l.acc=classBits (TreeWordClassData.extraClass t e (correctedIndex t
        (TreeWordTemplate.predictedIndex labels x t data) x edits bounded))++r l.acc ∧ FrameExceptAcc l final r) := by
  obtain ⟨middle,he,hsmall,hframe,hloc⟩ := eval_extra l h t sources safe edits bounded n S x labels ordered
    fresh hx hn nS oneS edgeS data r input currentWord anchorWords small editWords
  let index := correctedIndex t (TreeWordTemplate.predictedIndex labels x t data) x edits bounded
  let value := TreeWordClassData.extraClass t e index
  have hh := eval_emit l.acc value middle
  have hwhole := branch_eval (extraProgram l t sources)
    (fun q => emitProgram l.acc (extraClassValue l t e sources q)) _ _
    ⟨extraFinalState l t sources index,middle⟩ 6
    ⟨⟨value,0⟩,Function.update middle l.acc (classBits value++middle l.acc)⟩ he (by
      simpa only [extraClassValue_final,value] using hh)
  have hacc := hframe l.acc (h.protected_core 6 (by decide) (by decide))
  refine ⟨_,hwhole,?_,?_,?_⟩
  · exact WordBound.update S middle hsmall l.acc (classBits value++middle l.acc)
      (by simpa only [hacc,value,index] using space)
  · change Function.update middle l.acc (classBits value++middle l.acc) l.acc= _
    simp only [Function.update_self,hacc,value,index]
  · intro i hi ha
    change Function.update middle l.acc (classBits value++middle l.acc) i=r i
    rw [Function.update_of_ne ha]
    exact hframe i hi

end QuartetApprox.TreeWordClasses
