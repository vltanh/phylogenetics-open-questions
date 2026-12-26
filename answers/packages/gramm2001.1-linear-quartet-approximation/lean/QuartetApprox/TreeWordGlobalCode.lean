module
public import QuartetApprox.TreeWordGlobalEnvironment
public import QuartetApprox.TreeWordGlobalLoopsDecode
public import QuartetApprox.TreeWordGlobalLoopsLayout
public import QuartetApprox.TreeWordCandidateSoundnessBound
@[expose] public section
namespace QuartetApprox.TreeWordGlobal
open WordProgram TreeWordClasses TreeWordLocalCollection
open TreeWordRelabel (unary)

/-- This history is a proof invariant; no history word is stored or
consulted by the actual finite instruction program. -/
structure Token where
  template : Tree Nat
  count : Nat
  tuple : List Nat
  deriving DecidableEq

def Certifies (b n : Nat) (data : Profile) (token : Token) (bound : ℚ) : Prop :=
  let anchors := Loops.tupleAnchors b token.tuple
  let edits := Loops.tupleEdits b token.count token.tuple
  StrictMono anchors ∧ ∃ bounded : ∀ edit∈edits,edit.2<(edgeNames token.template).length,
    ∀ N : Fin (edgeNames token.template).length → Tree Nat,
      (∀ i,GoodLocal (TreeWordTemplate.rename (TreeWordTemplate.anchorLabel anchors) token.template)
        (TreeWordClassData.extra n anchors token.template)
        (TreeWordClassData.placement anchors token.template (indexFunction anchors token.template data edits bounded))
        (completeRequests n data) (actualEdge anchors token.template i) (N i)) →
      (score 3 n data (TreeWordInstallerCall.result token.template anchors
        (localFamily anchors token.template N)):ℚ) ≤ bound

def reads (b R : Nat) : Finset (Fin (registers b R+1)) :=
  {minimumSlot b R 32,minimumSlot b R 33,(layout b R).profile,loop b R 0,
    (layout b R).one,(layout b R).two,edgeBound b R}

def Code (b R E n : Nat) (data : Profile) (baseline : ℚ) (visited : List Token)
    (r : RegisterFile (registers b R)) : Prop :=
  Env b R E n data r ∧ ∃ best : Tree Nat,onLabels n best ∧
    r (minimumSlot b R 32)=outputCode best ∧ r (minimumSlot b R 33)=unary (score 3 n data best) ∧
    (score 3 n data best:ℚ) ≤ baseline ∧
    ∀ token∈visited,∀ bound : ℚ,Certifies b n data token bound → (score 3 n data best:ℚ) ≤ bound

theorem Env.congr_reads {b R E n : Nat} {data : Profile} {r final : RegisterFile (registers b R)}
    (env : Env b R E n data r) (same : ∀ j∈reads b R,final j=r j) : Env b R E n data final :=
  ⟨(same _ (by simp [reads])).trans env.profile,(same _ (by simp [reads])).trans env.bound,
    (same _ (by simp [reads])).trans env.one,(same _ (by simp [reads])).trans env.two,
    (same _ (by simp [reads])).trans env.edges⟩

theorem Code.congr_reads {b R E n : Nat} {data : Profile} {baseline : ℚ} {visited : List Token}
    {r final : RegisterFile (registers b R)} (code : Code b R E n data baseline visited r)
    (same : ∀ j∈reads b R,final j=r j) : Code b R E n data baseline visited final := by
  obtain ⟨env,best,valid,word,score,bound,certified⟩ := code
  exact ⟨env.congr_reads same,best,valid,(same _ (by simp [reads])).trans word,
    (same _ (by simp [reads])).trans score,bound,certified⟩

theorem Code.update_work {b R E n : Nat} {data : Profile} {baseline : ℚ} {visited : List Token}
    (count : Nat) (countR : count ≤ R) (r : RegisterFile (registers b R)) (j : Fin (registers b R+1))
    (word : List Bool) (work : j∈TreeWordEnumerate.workRegisters (Loops.layers b R count countR))
    (code : Code b R E n data baseline visited r) :
    Code b R E n data baseline visited (Function.update r j word) := by
  apply code.congr_reads
  intro k hk
  apply Loops.work_update_saved b R count countR j work r word k
  simp only [reads,Finset.mem_insert,Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · left; change 32<56; decide
  · left; change 33<56; decide
  · left; change 44<56; decide
  · left; change 45<56; decide
  · left; change 49<56; decide
  · left; change 50<56; decide
  · exact Or.inr rfl

theorem Code.add_rejected {b R E n : Nat} {data : Profile} {baseline : ℚ} {visited : List Token}
    {r : RegisterFile (registers b R)} (code : Code b R E n data baseline visited r) (token : Token)
    (rejected : ¬StrictMono (Loops.tupleAnchors b token.tuple)) :
    Code b R E n data baseline (token::visited) r := by
  obtain ⟨env,best,valid,word,score,bound,certified⟩ := code
  refine ⟨env,best,valid,word,score,bound,?_⟩
  intro t ht q hq
  rcases List.mem_cons.mp ht with heq | hm
  · subst t; exact False.elim (rejected hq.1)
  · exact certified t hm q hq

end QuartetApprox.TreeWordGlobal
