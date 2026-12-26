module
public import QuartetApprox.TreeWordClassesAnchor
@[expose] public section
namespace QuartetApprox.TreeWordClasses
open WordProgram
open TreeWordRelabel (unary)
set_option maxRecDepth 10000
set_option synthInstance.maxSize 30000

def indexFunction {b : Nat} (labels : Fin b → Nat) (t : Tree Nat) (data : Profile)
    (edits : List (Nat×Nat)) (bounded : ∀ edit∈edits,edit.2<(edgeNames t).length) (x : Nat) :=
  correctedIndex t (TreeWordTemplate.predictedIndex labels x t data) x edits bounded
def sourceClass {b : Nat} (n : Nat) (labels : Fin b → Nat) (t : Tree Nat) (data : Profile)
    (edits : List (Nat×Nat)) (bounded : ∀ edit∈edits,edit.2<(edgeNames t).length) (e : Finset Nat) (x : Nat) :=
  TreeWordRouteStream.computedLeafClass (TreeWordTemplate.rename (TreeWordTemplate.anchorLabel labels) t)
    (TreeWordClassData.extra n labels t)
    (TreeWordClassData.placement labels t (indexFunction labels t data edits bounded))
    (e.image (TreeWordTemplate.anchorLabel labels)) x
def anchorClassValue (value : Fin 4) : Fin 3 := if h : value.val<3 then ⟨value.val,h⟩ else 0
def leafFinish {K b : Nat} (l : Layout K b) (t : Tree Nat) (e : Finset Nat)
    (sources : List (TreeWordCorrection.EditSource K)) (q : Control (anchorProgram l e)) :=
  chooseProgram (extraEmitProgram l t e sources) (emitProgram l.acc (anchorClassValue (anchorDecoded l e q)))
    (decide ((anchorDecoded l e q).val=3))
def leafProgram {K b : Nat} (l : Layout K b) (t : Tree Nat) (e : Finset Nat)
    (sources : List (TreeWordCorrection.EditSource K)) :=
  branch (anchorProgram l e) (leafFinish l t e sources)
def leafClock (b : Nat) (t : Tree Nat) (count S : Nat) := anchorClock b S+extraClock b t count S+15
def LeafPost {K b : Nat} (l : Layout K b) (S : Nat) (value : Fin 3)
    (reference final : RegisterFile K) : Prop :=
  WordBound S final ∧ final l.acc=classBits value++reference l.acc ∧ FrameExceptAcc l final reference

theorem leaf_runs {K b : Nat} (l : Layout K b) (h : WellFormed l)
    (t : Tree Nat) (valid : onLabels b t) (e : Finset Nat) (he : e∈edgeNames t)
    (sources : List (TreeWordCorrection.EditSource K)) (safe : SourcesProtected l sources)
    (edits : List (Nat×Nat)) (bounded : ∀ edit∈edits,edit.2<(edgeNames t).length)
    (n S x : Nat) (labels : Fin b → Nat) (ordered : StrictMono labels)
    (hx : x<n) (hn : ∀ i,labels i<n) (nS : n ≤ S)
    (threeS : 3 ≤ S) (edgeS : (edgeNames t).length ≤ S) (data : Profile) (r : RegisterFile K)
    (input : r l.profile=inputCode 3 n data) (currentWord : r l.current=unary x)
    (anchorWords : ∀ i,r (l.anchor i)=unary (labels i)) (small : WordBound S r)
    (one : r l.one=unary 1) (two : r l.two=unary 2)
    (editWords : TreeWordCorrection.SourceWords sources edits r)
    (space : (classBits (sourceClass n labels t data edits bounded e x)++r l.acc).length ≤ S) :
    (leafProgram l t e sources).Runs (leafClock b t sources.length S) r
      (LeafPost l S (sourceClass n labels t data edits bounded e x) r) := by
  obtain ⟨middle,hanchor,hsmall,hframe,hloc⟩ := eval_anchor l h e labels x S threeS r small currentWord anchorWords one two
  have hacc := hframe l.acc (h.protected_core 6 (by decide) (by decide))
  let post := LeafPost l S (sourceClass n labels t data edits bounded e x) r
  have continuation : (leafFinish l t e sources (.second (.done (anchorValue labels e x)))).Runs
      (extraClock b t sources.length S+7) middle post := by
    by_cases hit : ∃ i,x=labels i
    · obtain ⟨i,rfl⟩ := hit
      have hv := anchorValue_at labels ordered.injective e i
      have hc : anchorClassValue (anchorValue labels e (labels i))=TreeWordClassData.anchorClass e i.val := by
        apply Fin.ext
        have hb := (TreeWordClassData.anchorClass e i.val).isLt
        simp only [anchorClassValue,hv,dif_pos hb]
      have hchoose : decide ((anchorValue labels e (labels i)).val=3)=false := by
        have hb := (TreeWordClassData.anchorClass e i.val).isLt
        simp only [hv,decide_eq_false_iff_not]
        omega
      have hsource : sourceClass n labels t data edits bounded e (labels i)=TreeWordClassData.anchorClass e i.val :=
        TreeWordClassData.anchor_computed labels ordered.injective t valid e he _ n i
      have hemit := eval_emit l.acc (TreeWordClassData.anchorClass e i.val) middle
      have hr : (emitProgram l.acc (TreeWordClassData.anchorClass e i.val)).Runs 6 middle post := by
        refine ⟨_,hemit,?_,?_,?_⟩
        · exact WordBound.update S middle hsmall l.acc _ (by simpa only [hacc,← hsource] using space)
        · change Function.update middle l.acc _ l.acc= _
          simp only [Function.update_self,hacc,hsource]
        · intro j hj ha
          change Function.update middle l.acc _ j=r j
          rw [Function.update_of_ne ha]
          exact hframe j hj
      have hno := runs_choose_no (extraEmitProgram l t e sources)
        (emitProgram l.acc (TreeWordClassData.anchorClass e i.val)) 6 middle post hr
      have hh : (leafFinish l t e sources (.second (.done (anchorValue labels e (labels i))))).Runs 6 middle post := by
        change (chooseProgram (extraEmitProgram l t e sources)
          (emitProgram l.acc (anchorClassValue (anchorValue labels e (labels i))))
          (decide ((anchorValue labels e (labels i)).val=3))).Runs 6 middle post
        rw [hchoose,hc]
        exact hno
      exact hh.mono (by omega)
    · have fresh : ∀ i,x≠labels i := by intro i he; exact hit ⟨i,he⟩
      have hfresh := anchorValue_fresh labels e x fresh
      have hp : middle l.profile=inputCode 3 n data :=
        (hframe l.profile (h.protected_core 0 (by decide) (by decide))).trans input
      have hxw : middle l.current=unary x :=
        (hframe l.current (h.protected_core 1 (by decide) (by decide))).trans currentWord
      have haw (i : Fin b) : middle (l.anchor i)=unary (labels i) :=
        (hframe (l.anchor i) (h.protected_anchor i)).trans (anchorWords i)
      have hedits := sourceWords_frame l sources edits r middle safe editWords hframe
      have hsource : sourceClass n labels t data edits bounded e x=TreeWordClassData.extraClass t e
          (indexFunction labels t data edits bounded x) :=
        TreeWordClassData.extra_computed labels ordered.injective t valid e he _ n x hx fresh
      have hemit := extra_emit_runs l h t e sources safe edits bounded n S x labels ordered fresh hx hn nS
        (by omega) edgeS data middle hp hxw haw hsmall hedits (by
          change (classBits (TreeWordClassData.extraClass t e (indexFunction labels t data edits bounded x))++middle l.acc).length ≤ S
          rw [← hsource,hacc]
          exact space)
      have hextra : (extraEmitProgram l t e sources).Runs (extraClock b t sources.length S+7) middle post :=
        hemit.post (by
          intro final hp
          refine ⟨hp.1,?_,?_⟩
          · simpa only [hsource,indexFunction,hacc] using hp.2.1
          · intro j hj ha
            exact (hp.2.2 j hj ha).trans (hframe j hj))
      have hyes := runs_choose_yes (extraEmitProgram l t e sources)
        (emitProgram l.acc (anchorClassValue 3)) _ middle post hextra
      simpa only [leafFinish,anchorDecoded,hfresh,show (3 : Fin 4).val=3 from rfl,
        decide_true] using hyes
  have hwhole := runs_branch (anchorProgram l e) (leafFinish l t e sources)
    (anchorClock b S) (extraClock b t sources.length S+7) r
    ⟨.second (.done (anchorValue labels e x)),middle⟩ post hanchor continuation
  exact hwhole.mono (by unfold leafClock; omega)

end QuartetApprox.TreeWordClasses
