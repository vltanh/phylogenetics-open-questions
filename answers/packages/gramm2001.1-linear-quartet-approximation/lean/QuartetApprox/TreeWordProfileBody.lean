module
public import QuartetApprox.TreeWordProfileMatch
@[expose] public section
namespace QuartetApprox.TreeWordProfileBody
open WordProgram TreeWordScoreGuard
set_option maxRecDepth 6000
set_option synthInstance.maxSize 20000

def program := branch (TreeWordTagRead.program (18 : Fin 32))
  (fun q => TreeWordProfileMatch.program (TreeWordTagRead.decoded q))

theorem update_source_good (S : Nat) (reference r : Registers) (h : Good S reference r) (tail : List Bool) :
    Good S (Function.update reference 18 tail) (Function.update r 18 tail) := by
  constructor
  · intro j h29 h30 h31
    by_cases h18 : j=18
    · subst j; simp
    · simpa only [Function.update_of_ne h18] using h.1 j h29 h30 h31
  · simpa only [WorkBound,Function.update_of_ne (show (29 : Fin 32)≠18 by decide),
      Function.update_of_ne (show (30 : Fin 32)≠18 by decide),
      Function.update_of_ne (show (31 : Fin 32)≠18 by decide)] using h.2

theorem body_runs (S : Nat) (values target : Fin 3 → Nat) (reference r : Registers)
    (env : TreeWordProfileMatch.Environment S values target reference) (h : Good S reference r)
    (value : Fin 3) (tail : List Bool) (source : reference 18=tagBits value++tail) :
    program.Runs (110*(S+1)) r (Result S reference tail
      ((TreeWordProfileData.emission (target 0) (target 1) (target 2)
        (values 0) (values 1) (values 2) value).reverse++reference 20)) := by
  let reference' := Function.update reference (18 : Fin 32) tail
  let r' := Function.update r (18 : Fin 32) tail
  have env' : TreeWordProfileMatch.Environment S values target reference' := by
    refine ⟨?_,?_,env.currentBound,env.targetBound⟩
    · intro i
      have hn : TreeWordProfileMatch.currentSlots i≠18 := by fin_cases i <;> decide
      simpa only [reference',Function.update_of_ne hn] using env.current i
    · intro i
      have hn : TreeWordProfileMatch.targetSlots i≠18 := by fin_cases i <;> decide
      simpa only [reference',Function.update_of_ne hn] using env.wanted i
  have hg' := update_source_good S reference r h tail
  have hm := TreeWordProfileMatch.match_runs S values target reference' r' env' hg' value
  let acc := (TreeWordProfileData.emission (target 0) (target 1) (target 2)
    (values 0) (values 1) (values 2) value).reverse++reference 20
  have hm' : (TreeWordProfileMatch.program value).Runs (100*(S+1)) r' (Result S reference tail acc) := by
    apply hm.post
    intro final hp
    by_cases he : values 0=target 0 ∧ values 1=target 1 ∧ values 2=target 2 <;>
      simpa [Result,Good,withIO,reference',TreeWordProfileData.emission,he,acc,Function.update_idem] using hp
  have hread := TreeWordTagRead.eval_tag (18 : Fin 32) value tail r
    ((h.1 18 (by decide) (by decide) (by decide)).trans source)
  have hr := runs_branch (TreeWordTagRead.program (18 : Fin 32))
    (fun q => TreeWordProfileMatch.program (TreeWordTagRead.decoded q)) 3 (100*(S+1)) r
      ⟨.inr value,r'⟩ (Result S reference tail acc) hread hm'
  exact hr.mono (by omega)

theorem program_finite : Finite (Control program) := by infer_instance

end QuartetApprox.TreeWordProfileBody
