module
public import QuartetApprox.TreeWordLocalPipeline
@[expose] public section
namespace QuartetApprox.TreeWordLocalCollection
open WordProgram TreeWordClasses
open TreeWordRelabel (unary)
set_option maxRecDepth 12000
set_option synthInstance.maxSize 60000

def GoodLocal (B : Tree Nat) (extra : Finset Nat) (loc : Nat → Finset Nat)
    (source : List (Request Nat)) (e : Finset Nat) (N : Tree Nat) : Prop :=
  (labels N).Perm (TreeWordLocalInput.vertices extra loc e) ∧
    MinCut.RecursiveMinCut (TreeWordLocalInput.requests B extra loc source e) N
def edgePrograms {K b : Nat} (l : TreeWordClasses.Layout K b) (loop : Fin 3 → Fin (K+1))
    (M : Machine) (t : Tree Nat) (sources : List (TreeWordCorrection.EditSource K)) (acc : Fin (K+1))
    (i : Fin (edgeNames t).length) := pipelineProgram l loop M t (TreeWordTemplate.edgeAt t i) sources acc
def edgeBody {K b : Nat} (l : TreeWordClasses.Layout K b) (loop : Fin 3 → Fin (K+1))
    (M : Machine) (t : Tree Nat) (sources : List (TreeWordCorrection.EditSource K)) (acc : Fin (K+1))
    (i : Fin (edgeNames t).length) := family (edgePrograms l loop M t sources acc) i
def program {K b : Nat} (l : TreeWordClasses.Layout K b) (loop : Fin 3 → Fin (K+1))
    (M : Machine) (t : Tree Nat) (sources : List (TreeWordCorrection.EditSource K)) (acc : Fin (K+1)) :=
  chain (edgeBody l loop M t sources acc) (List.finRange (edgeNames t).length).reverse
def clock (b : Nat) (t : Tree Nat) (count n C d S : Nat) :=
  (edgeNames t).length*(pipelineClock b t count n C d S+1)+1

theorem collection_runs {K b : Nat} (l : TreeWordClasses.Layout K b) (h : TreeWordClasses.WellFormed l)
    (loop : Fin 3 → Fin (K+1)) (g : LoopWellFormed l loop)
    (M : Machine) (C d : Nat) (backend : TreeWordLocalBackend.Spec M C d)
    (t : Tree Nat) (valid : onLabels b t)
    (sources : List (TreeWordCorrection.EditSource K)) (safe : LoopSources l loop sources)
    (edits : List (Nat×Nat)) (bounded : ∀ edit∈edits,edit.2<(edgeNames t).length)
    (n S : Nat) (anchors : Fin b → Nat) (ordered : StrictMono anchors) (hn : ∀ i,anchors i<n)
    (capacity : 5*n≤S) (threeS : 3≤S) (edgeS : (edgeNames t).length≤S) (data : Profile)
    (r : RegisterFile K) (small : WordBound S r) (input : r l.profile=inputCode 3 n data)
    (anchorWords : ∀ i,r (l.anchor i)=unary (anchors i)) (one : r l.one=unary 1) (two : r l.two=unary 2)
    (editWords : TreeWordCorrection.SourceWords sources edits r) (boundWord : r (loop 0)=unary n)
    (acc : Fin (K+1)) (accProtected : LoopProtected l loop acc)
    (outsideSaved : ∀ i,acc≠l.saved i) (outsideLoop : ∀ i,acc≠loop i)
    (sourcesAcc : ∀ source∈sources,source.1≠acc ∧ source.2≠acc) (empty : r acc=[])
    (wireSize : 100*((inputCode 3 n data).length+1)^2 ≤ S) (treeSize : 3*(n+2)^2 ≤ S)
    (collectionSpace : (edgeNames t).length*(2*(3*(n+2)^2)+1) ≤ S) :
    let B := TreeWordTemplate.rename (TreeWordTemplate.anchorLabel anchors) t
    let extra := TreeWordClassData.extra n anchors t
    let loc := TreeWordClassData.placement anchors t (indexFunction anchors t data edits bounded)
    (program l loop M t sources acc).Runs (clock b t sources.length n C d S) r (fun final =>
      ∃ N : Fin (edgeNames t).length → Tree Nat,
        (∀ i,GoodLocal B extra loc (completeRequests n data) (actualEdge anchors t i) (N i)) ∧
        final acc=storedWords (List.finRange (edgeNames t).length).reverse N ∧
        WordBound S final ∧ PipelineFrame l loop acc final r) := by
  let B := TreeWordTemplate.rename (TreeWordTemplate.anchorLabel anchors) t
  let extra := TreeWordClassData.extra n anchors t
  let loc := TreeWordClassData.placement anchors t (indexFunction anchors t data edits bounded)
  let property := GoodLocal B extra loc (completeRequests n data)
  let whole := (List.finRange (edgeNames t).length).reverse
  let Code (done : List (Fin (edgeNames t).length)) (f : RegisterFile K) : Prop :=
    WordBound S f ∧ PipelineFrame l loop acc f r ∧ ∃ N : Fin (edgeNames t).length → Tree Nat,
      (∀ i∈done,property (actualEdge anchors t i) (N i)) ∧ f acc=storedWords done N
  have sub : extra⊆Finset.range n := Finset.sdiff_subset
  have coreAcc (i : Fin 7) : l.core i≠acc := (outsideSaved (.inl i)).symm
  have anchorAcc (i : Fin b) : l.anchor i≠acc := (outsideSaved (.inr i)).symm
  have boundProtected : LoopProtected l loop (loop 0) :=
    ⟨g.protected 0,(g.current_ne 0).symm,(g.acc_ne 0).symm,g.injective.ne (by decide),g.injective.ne (by decide)⟩
  have step (done : List (Fin (edgeNames t).length)) (i : Fin (edgeNames t).length) (rest : List (Fin (edgeNames t).length))
      (eq : whole=done++i::rest) (f : RegisterFile K) (code : Code done f) :
      (edgeBody l loop M t sources acc i).Runs (pipelineClock b t sources.length n C d S) f (Code (done++[i])) := by
    obtain ⟨hsmall,hframe,N,hvalid,hstored⟩ := code
    have hinput : f l.profile=inputCode 3 n data :=
      (hframe l.profile (loopProtected_core h g 0 (by decide) (by decide) (by decide) (by decide)) (coreAcc 0)).trans input
    have hanchors (j : Fin b) : f (l.anchor j)=unary (anchors j) :=
      (hframe (l.anchor j) (loopProtected_anchor h g j) (anchorAcc j)).trans (anchorWords j)
    have hone : f l.one=unary 1 :=
      (hframe l.one (loopProtected_core h g 4 (by decide) (by decide) (by decide) (by decide)) (coreAcc 4)).trans one
    have htwo : f l.two=unary 2 :=
      (hframe l.two (loopProtected_core h g 5 (by decide) (by decide) (by decide) (by decide)) (coreAcc 5)).trans two
    have hbound : f (loop 0)=unary n :=
      (hframe (loop 0) boundProtected (outsideLoop 0).symm).trans boundWord
    have hedits := sourceWords_pipeline_frame l loop acc sources edits r f safe sourcesAcc editWords hframe
    have hprefix : done.length+1≤(edgeNames t).length := by
      have hh := congrArg List.length eq
      simp only [whole,List.length_reverse,List.length_finRange,List.length_append,List.length_cons] at hh
      omega
    have hlen : (f acc).length ≤ done.length*(2*(3*(n+2)^2)+1) := by
      rw [hstored]
      apply storedWords_length
      intro j hj
      exact TreeWordLocalBackend.output_size n extra sub loc (actualEdge anchors t j) (N j) (hvalid j hj).1
    have hroom : (f acc).length+(2*(3*(n+2)^2)+1) ≤ S := by
      have hm := (Nat.mul_le_mul_right (2*(3*(n+2)^2)+1) hprefix).trans collectionSpace
      simp only [Nat.add_mul,Nat.one_mul] at hm
      omega
    have fresh : i∉done := fresh_of_split done rest i (by
      rw [← eq]
      exact List.nodup_reverse.mpr (List.nodup_finRange (edgeNames t).length))
    have hr := pipeline_runs l h loop g M C d backend t valid (TreeWordTemplate.edgeAt t i)
      (TreeWordTemplate.edgeAt_mem t i) sources safe edits bounded n S anchors ordered hn capacity threeS edgeS data
      f hsmall hinput hanchors hone htwo hedits hbound acc accProtected wireSize treeSize hroom
    have hpost : (edgePrograms l loop M t sources acc i).Runs (pipelineClock b t sources.length n C d S) f
        (Code (done++[i])) := hr.post (by
      intro final hp
      obtain ⟨tree,htlabels,htrecursive,ha,hfinalSmall,hfinalFrame⟩ := hp
      refine ⟨hfinalSmall,hfinalFrame.trans hframe,Function.update N i tree,?_,?_⟩
      · exact updated_valid (fun j tree => property (actualEdge anchors t j) tree) done N i fresh tree hvalid ⟨htlabels,htrecursive⟩
      · rw [ha,hstored]
        exact (storedWords_update done N i fresh tree).symm)
    exact runs_family (edgePrograms l loop M t sources acc) i _ f _ hpost
  have initial : Code [] r := by
    refine ⟨small,PipelineFrame.refl l loop acc r,fun _ => .tip 0,?_,?_⟩
    · intro _ hm; cases hm
    · simpa only [storedWords_nil] using empty
  have hh := chain_runs_prefix (edgeBody l loop M t sources acc) whole Code
    (pipelineClock b t sources.length n C d S) step r initial
  have hpost := hh.post (next := fun final => ∃ N : Fin (edgeNames t).length → Tree Nat,
      (∀ i,property (actualEdge anchors t i) (N i)) ∧ final acc=storedWords whole N ∧
      WordBound S final ∧ PipelineFrame l loop acc final r) (by
    intro final hp
    obtain ⟨hsmall,hframe,N,hspec,hstored⟩ := hp
    refine ⟨N,?_,hstored,hsmall,hframe⟩
    intro i
    exact hspec i (List.mem_reverse.mpr (List.mem_finRange i)))
  simpa only [program,clock,whole,List.length_reverse,List.length_finRange] using hpost

end QuartetApprox.TreeWordLocalCollection
