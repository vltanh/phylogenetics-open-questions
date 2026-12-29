module
public import QuartetApprox.TreeWordClassesPredict
@[expose] public section
namespace QuartetApprox.TreeWordClasses
open WordProgram
open TreeWordRelabel (unary)
set_option maxRecDepth 8000
set_option synthInstance.maxSize 30000

def SourcesProtected {K b : Nat} (l : Layout K b) (sources : List (TreeWordCorrection.EditSource K)) : Prop :=
  ∀ source∈sources,Protected l source.1 ∧ Protected l source.2

theorem sourceWords_frame {K b : Nat} (l : Layout K b) (sources : List (TreeWordCorrection.EditSource K))
    (edits : List (Nat×Nat)) (r final : RegisterFile K) (safe : SourcesProtected l sources)
    (data : TreeWordCorrection.SourceWords sources edits r) (frame : Frame l final r) :
    TreeWordCorrection.SourceWords sources edits final := by
  induction data with
  | nil => exact List.Forall₂.nil
  | @cons source edit sources edits hhead htail ih =>
    have hp := safe source (List.mem_cons_self)
    exact List.Forall₂.cons ⟨(frame source.1 hp.1).trans hhead.1,(frame source.2 hp.2).trans hhead.2⟩
      (ih (by intro s hs; exact safe s (List.mem_cons_of_mem _ hs)))

def correctedIndex (t : Tree Nat) (base : Fin (edgeNames t).length) (x : Nat)
    (edits : List (Nat×Nat)) (bounded : ∀ edit∈edits,edit.2<(edgeNames t).length) : Fin (edgeNames t).length :=
  ⟨TreeWordCorrection.result x base.val edits,
    TreeWordCorrection.result_lt x base.val (edgeNames t).length edits base.isLt bounded⟩
def extraProgram {K b : Nat} (l : Layout K b) (t : Tree Nat) (sources : List (TreeWordCorrection.EditSource K)) :=
  sequence (predictProgram l t) (sequence (TreeWordCorrection.program l.correction sources)
    (TreeWordFiniteDecode.program (edgeNames t).length l.location))
def extraClock (b : Nat) (t : Tree Nat) (count S : Nat) :=
  (2000*((edgeNames t).length+1)*((TreeWordTemplate.pairIndices b).length+1)+41*count+5)*(S+1)^4
def extraFinalState {K b : Nat} (l : Layout K b) (t : Tree Nat)
    (sources : List (TreeWordCorrection.EditSource K)) (i : Fin (edgeNames t).length) :
    Control (extraProgram l t sources) :=
  .second (.second (.done ⟨i.val,by omega⟩))
def extraClassValue {K b : Nat} (l : Layout K b) (t : Tree Nat) (e : Finset Nat)
    (sources : List (TreeWordCorrection.EditSource K)) (q : Control (extraProgram l t sources)) : Fin 3 :=
  let decoded := match q with | .second (.second (.done value)) => value.val | _ => 0
  TreeWordClassData.extraClass t e (if h : decoded<(edgeNames t).length then ⟨decoded,h⟩ else TreeWordTemplate.rootIndex t)

@[simp] theorem extraClassValue_final {K b : Nat} (l : Layout K b) (t : Tree Nat) (e : Finset Nat)
    (sources : List (TreeWordCorrection.EditSource K)) (i : Fin (edgeNames t).length) :
    extraClassValue l t e sources (extraFinalState l t sources i)=TreeWordClassData.extraClass t e i := by
  change TreeWordClassData.extraClass t e
    (if hh : i.val<(edgeNames t).length then ⟨i.val,hh⟩ else TreeWordTemplate.rootIndex t)=
      TreeWordClassData.extraClass t e i
  rw [dif_pos i.isLt]

theorem eval_extra {K b : Nat} (l : Layout K b) (h : WellFormed l)
    (t : Tree Nat) (sources : List (TreeWordCorrection.EditSource K)) (safe : SourcesProtected l sources)
    (edits : List (Nat×Nat)) (bounded : ∀ edit∈edits,edit.2<(edgeNames t).length)
    (n S x : Nat) (labels : Fin b → Nat) (ordered : StrictMono labels)
    (fresh : ∀ i,x≠labels i) (hx : x<n) (hn : ∀ i,labels i<n) (nS : n ≤ S)
    (oneS : 1 ≤ S) (edgeS : (edgeNames t).length ≤ S) (data : Profile) (r : RegisterFile K)
    (input : r l.profile=inputCode 3 n data) (currentWord : r l.current=unary x)
    (anchorWords : ∀ i,r (l.anchor i)=unary (labels i)) (small : WordBound S r)
    (editWords : TreeWordCorrection.SourceWords sources edits r) :
    ∃ final : RegisterFile K,(extraProgram l t sources).eval (extraClock b t sources.length S)
      ⟨(extraProgram l t sources).start,r⟩=
      some ⟨extraFinalState l t sources (correctedIndex t (TreeWordTemplate.predictedIndex labels x t data)
        x edits bounded),final⟩ ∧ WordBound S final ∧ Frame l final r ∧ final l.location=[] := by
  obtain ⟨pred,hpred,hpsmall,hploc,hpframe⟩ := predict_runs l h t n S x labels ordered fresh hx hn nS
    oneS edgeS data r input currentWord anchorWords small
  have valid := correction_valid l h sources (by
    intro source hs
    have hp := safe source hs
    exact ⟨hp.1.2.1,hp.2.2.1,hp.1.2.2,hp.2.2.2⟩)
  have hpquery : pred.registers l.current=unary x :=
    (hpframe l.current (h.protected_core 1 (by decide) (by decide))).trans currentWord
  have hpdata := sourceWords_frame l sources edits r pred.registers safe editWords hpframe
  obtain ⟨corr,hcorr,hcloc,hcquery,hcdata,hcframe,hcsmall⟩ := TreeWordCorrection.runs_program l.correction
    sources valid edits x (TreeWordTemplate.predictedIndex labels x t data).val S pred.registers hpsmall hpquery hpdata hploc
  let index := correctedIndex t (TreeWordTemplate.predictedIndex labels x t data) x edits bounded
  let value : Fin ((edgeNames t).length+1) := ⟨index.val,by have hb := index.isLt; omega⟩
  have hword : corr.registers l.location=unary value.val := hcloc
  have hd := TreeWordFiniteDecode.eval_decode (edgeNames t).length l.location value corr.registers hword
  have htDecode : value.val+2 ≤ S+2 := by have hb := index.isLt; dsimp only [value]; omega
  have hdp := (TreeWordFiniteDecode.program (edgeNames t).length l.location).eval_add_fuel _
    ((S+2)-(value.val+2)) _ _ hd
  have hd' : (TreeWordFiniteDecode.program (edgeNames t).length l.location).eval (S+2)
      ⟨(TreeWordFiniteDecode.program (edgeNames t).length l.location).start,corr.registers⟩=
      some ⟨.done value,Function.update corr.registers l.location []⟩ := by
    simpa only [Nat.add_sub_of_le htDecode] using hdp
  have htail := sequence_eval (TreeWordCorrection.program l.correction sources)
    (TreeWordFiniteDecode.program (edgeNames t).length l.location) _ _ _ _ _ hcorr hd'
  have hall := sequence_eval (predictProgram l t)
    (sequence (TreeWordCorrection.program l.correction sources)
      (TreeWordFiniteDecode.program (edgeNames t).length l.location)) _ _ _ _ _ hpred htail
  have clockBound : TreeWordPredict.clock b t S+((41*sources.length+1)*(S+1)+(S+2)+1)+1 ≤
      extraClock b t sources.length S := by
    unfold TreeWordPredict.clock extraClock
    have hpow : S+1 ≤ (S+1)^4 := by nlinarith [Nat.zero_le (S^2),Nat.zero_le (S^3),Nat.zero_le (S^4)]
    have h1 : 1 ≤ (S+1)^4 := by omega
    have hmul := Nat.mul_le_mul_left (41*sources.length+2) hpow
    nlinarith
  have hpad := (extraProgram l t sources).eval_add_fuel _
    (extraClock b t sources.length S-(TreeWordPredict.clock b t S+((41*sources.length+1)*(S+1)+(S+2)+1)+1)) _ _ hall
  refine ⟨Function.update corr.registers l.location [],?_,?_,?_,by simp⟩
  · rw [show (extraProgram l t sources).start=.first (predictProgram l t).start from rfl]
    simpa only [Nat.add_sub_of_le clockBound,extraProgram,extraFinalState,WordConfig.mapState,value,index] using hpad
  · exact WordBound.update S corr.registers hcsmall l.location [] (by simp)
  · have hcf := Frame.of_correction l corr.registers pred.registers hcframe
    intro i hi
    rw [Function.update_of_ne hi.2.1]
    exact (hcf i hi).trans (hpframe i hi)

theorem extraProgram_finite {K b : Nat} (l : Layout K b) (t : Tree Nat)
    (sources : List (TreeWordCorrection.EditSource K)) : Finite (Control (extraProgram l t sources)) := by
  letI := TreeWordCorrection.programFintype l.correction sources
  infer_instance

@[instance_reducible] noncomputable def extraProgramFintype {K b : Nat} (l : Layout K b) (t : Tree Nat)
    (sources : List (TreeWordCorrection.EditSource K)) : Fintype (Control (extraProgram l t sources)) := by
  letI : Finite (Control (extraProgram l t sources)) := extraProgram_finite l t sources
  exact Fintype.ofFinite _

end QuartetApprox.TreeWordClasses
