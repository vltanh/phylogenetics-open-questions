module
public import QuartetApprox.TreeWordScore
@[expose] public section
namespace QuartetApprox.TreeWordMinimum
open WordProgram
open TreeWordRelabel (unary)
set_option maxRecDepth 4000
set_option synthInstance.maxSize 10000

def compareSlots : Fin 5 → Fin 44 := ![20,33,38,39,40]
def treeSlots : Fin 3 → Fin 44 := ![15,32,41]
def scoreSlots : Fin 3 → Fin 44 := ![20,33,42]
theorem slots_injective : Function.Injective compareSlots ∧ Function.Injective treeSlots ∧ Function.Injective scoreSlots := by decide

def treeCopy := copyProgram treeSlots
def scoreCopy := copyProgram scoreSlots
def improve := sequence treeCopy scoreCopy
def program := compareGuard compareSlots .lt improve (haltProgram 43)

def registers (candidate best : Nat) (r : RegisterFile 43) : RegisterFile 43 :=
  let compared := UnaryCompare.compareRegisters compareSlots candidate best r
  if candidate< best then copyRegisters scoreSlots (copyRegisters treeSlots compared) else compared

def reads : Finset (Fin 44) := {15,20,32,33,38,39,40,41,42}
def writes : Finset (Fin 44) := {32,33,38,39,40,41,42}
def clock (S : Nat) : Nat := 100*(S+1)

theorem eval_improve (r : RegisterFile 43) :
    improve.eval ((r 32).length+(r 41).length+7*(r 15).length+10+
      ((r 33).length+(r 42).length+7*(r 20).length+10)+1) ⟨improve.start,r⟩=
      some ⟨.second (.second (.second .halt)),copyRegisters scoreSlots (copyRegisters treeSlots r)⟩ := by
  have htree := copyProgram_eval treeSlots slots_injective.2.1 r
  have hscore := copyProgram_eval scoreSlots slots_injective.2.2 (copyRegisters treeSlots r)
  have hclock : ((copyRegisters treeSlots r) (scoreSlots 1)).length+
      ((copyRegisters treeSlots r) (scoreSlots 2)).length+
      7*((copyRegisters treeSlots r) (scoreSlots 0)).length+10=
      (r 33).length+(r 42).length+7*(r 20).length+10 := by
    simp [copyRegisters,treeSlots,scoreSlots,Function.update]
  rw [hclock] at hscore
  have h := sequence_eval treeCopy scoreCopy _ _ _ _ _ htree hscore
  rw [show improve.start=.first treeCopy.start from rfl]
  simpa only [improve,treeCopy,scoreCopy,treeSlots,Matrix.cons_val_one,Matrix.cons_val_zero,
    Matrix.cons_val,WordConfig.mapState] using h

/-- One actual minimum-update step compares the computed unary scores and
copies both candidate words exactly when its score is smaller. -/
theorem minimum_runs (candidate best S : Nat) (r : RegisterFile 43)
    (hscore : r 20=unary candidate) (hbest : r 33=unary best)
    (small : ∀ i∈reads,(r i).length≤ S) :
    program.Runs (clock S) r (fun final => final=registers candidate best r) := by
  let next := UnaryCompare.compareRegisters compareSlots candidate best r
  have hc : candidate≤ S := by simpa only [hscore,TreeWordRelabel.unary_length] using small 20 (by decide)
  have hb : best≤ S := by simpa only [hbest,TreeWordRelabel.unary_length] using small 33 (by decide)
  have hcompareClock := compareClock_local compareSlots candidate best S r
    (small 38 (by decide)) (small 39 (by decide)) (small 40 (by decide)) hc hb
  by_cases better : candidate< best
  · have himprove : improve.Runs (20*(S+1)+1) next
        (fun final => final=registers candidate best r) := by
      have he := eval_improve next
      have hresult : registers candidate best r=copyRegisters scoreSlots (copyRegisters treeSlots next) := by
        simp only [registers,better,ite_true,next]
      have hrun : improve.Runs ((next 32).length+(next 41).length+7*(next 15).length+10+
          ((next 33).length+(next 42).length+7*(next 20).length+10)+1) next
          (fun final => final=registers candidate best r) := ⟨_,he,hresult.symm⟩
      apply hrun.mono
      have h15 := small 15 (by decide)
      have h32 := small 32 (by decide)
      have h33 := small 33 (by decide)
      have h41 := small 41 (by decide)
      have h42 := small 42 (by decide)
      have h20 := small 20 (by decide)
      simp only [next,UnaryCompare.compareRegisters,compareSlots,Matrix.cons_val,
        Function.update_of_ne (show (32 : Fin 44)≠38 by decide),
        Function.update_of_ne (show (32 : Fin 44)≠39 by decide),
        Function.update_of_ne (show (32 : Fin 44)≠40 by decide),
        Function.update_of_ne (show (41 : Fin 44)≠38 by decide),
        Function.update_of_ne (show (41 : Fin 44)≠39 by decide),
        Function.update_of_ne (show (41 : Fin 44)≠40 by decide),
        Function.update_of_ne (show (15 : Fin 44)≠38 by decide),
        Function.update_of_ne (show (15 : Fin 44)≠39 by decide),
        Function.update_of_ne (show (15 : Fin 44)≠40 by decide),
        Function.update_of_ne (show (33 : Fin 44)≠38 by decide),
        Function.update_of_ne (show (33 : Fin 44)≠39 by decide),
        Function.update_of_ne (show (33 : Fin 44)≠40 by decide),
        Function.update_of_ne (show (42 : Fin 44)≠38 by decide),
        Function.update_of_ne (show (42 : Fin 44)≠39 by decide),
        Function.update_of_ne (show (42 : Fin 44)≠40 by decide),
        Function.update_of_ne (show (20 : Fin 44)≠38 by decide),
        Function.update_of_ne (show (20 : Fin 44)≠39 by decide),
        Function.update_of_ne (show (20 : Fin 44)≠40 by decide)]
      omega
    have hr := runs_compareGuard_yes compareSlots slots_injective.1 .lt improve (haltProgram 43)
      candidate best r (20*(S+1)+1) _ (by simpa [compareSlots,unary] using hscore)
      (by simpa [compareSlots,unary] using hbest) ((compareTerminal_lt _ candidate best).mpr better) himprove
    exact hr.mono (by unfold clock; omega)
  · have hhalt : (haltProgram 43).Runs 1 next (fun final => final=registers candidate best r) := by
      refine ⟨⟨(),next⟩,rfl,?_⟩
      simp only [registers,better,ite_false,next]
    have hr := runs_compareGuard_no compareSlots slots_injective.1 .lt improve (haltProgram 43)
      candidate best r 1 _ (by simpa [compareSlots,unary] using hscore) (by simpa [compareSlots,unary] using hbest)
      (fun h => better ((compareTerminal_lt _ candidate best).mp h)) hhalt
    exact hr.mono (by unfold clock; omega)

theorem selected_tree (candidate best : Nat) (r : RegisterFile 43) :
    registers candidate best r 32=if candidate< best then r 15 else r 32 := by
  by_cases h : candidate< best <;>
    simp [registers,h,copyRegisters,treeSlots,scoreSlots,UnaryCompare.compareRegisters,compareSlots,Function.update]

theorem selected_score (candidate best : Nat) (r : RegisterFile 43) :
    registers candidate best r 33=if candidate< best then r 20 else r 33 := by
  by_cases h : candidate< best <;>
    simp [registers,h,copyRegisters,treeSlots,scoreSlots,UnaryCompare.compareRegisters,compareSlots,Function.update]

theorem selected_score_min (candidate best : Nat) (r : RegisterFile 43)
    (hscore : r 20=unary candidate) (hbest : r 33=unary best) :
    registers candidate best r 33=unary (min candidate best) := by
  rw [selected_score]
  by_cases h : candidate< best
  · simp only [h,ite_true,hscore,min_eq_left (Nat.le_of_lt h)]
  · simp only [h,ite_false,hbest,min_eq_right (Nat.le_of_not_gt h)]

theorem small_preserved (candidate best S : Nat) (r : RegisterFile 43)
    (hc : candidate≤ S) (hb : best≤ S) (small : ∀ i∈reads,(r i).length≤ S) :
    ∀ i∈reads,(registers candidate best r i).length≤ S := by
  have h15 := small 15 (by decide)
  have h20 := small 20 (by decide)
  have h32 := small 32 (by decide)
  have h33 := small 33 (by decide)
  have h38 := small 38 (by decide)
  have h39 := small 39 (by decide)
  have h40 := small 40 (by decide)
  have h41 := small 41 (by decide)
  have h42 := small 42 (by decide)
  intro i hi
  simp only [reads,Finset.mem_insert,Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    by_cases h : candidate< best <;>
    simp [registers,h,copyRegisters,treeSlots,scoreSlots,UnaryCompare.compareRegisters,compareSlots,Function.update] <;> omega

theorem frame (candidate best : Nat) (r : RegisterFile 43) :
    StreamFrame writes (registers candidate best r) r := by
  intro j hj
  have hh : j≠32 ∧ j≠33 ∧ j≠38 ∧ j≠39 ∧ j≠40 ∧ j≠41 ∧ j≠42 := by
    simpa only [writes,Finset.mem_insert,Finset.mem_singleton,not_or] using hj
  by_cases h : candidate< best <;>
    simp [registers,h,copyRegisters,treeSlots,scoreSlots,UnaryCompare.compareRegisters,compareSlots,
      Function.update,hh.1,hh.2.1,hh.2.2.1,hh.2.2.2.1,hh.2.2.2.2.1,hh.2.2.2.2.2.1,hh.2.2.2.2.2.2]

theorem minimum_runs_saved {K : Nat} (slot : Fin 44 → Fin (K+1)) (hi : Function.Injective slot)
    (candidate best S : Nat) (r : RegisterFile K)
    (hscore : r (slot 20)=unary candidate) (hbest : r (slot 33)=unary best)
    (small : ∀ i∈reads,(r (slot i)).length≤ S) :
    (program.mapRegisters slot).Runs (clock S) r (fun final =>
      final (slot 32)=(if candidate< best then r (slot 15) else r (slot 32)) ∧
      final (slot 33)=unary (min candidate best) ∧
      (∀ j : Fin (K+1),(¬∃ i∈writes,slot i=j) → final j=r j) ∧
      ∀ i∈reads,(final (slot i)).length≤ S) := by
  let smallFile : RegisterFile 43 := fun i => r (slot i)
  obtain ⟨final,he,hr⟩ := minimum_runs candidate best S smallFile hscore hbest small
  have hembed : Function.extend slot smallFile r=r := extend_registerFile_self slot hi r
  have hh := eval_mapRegisters program slot hi r (clock S) ⟨program.start,smallFile⟩
  rw [he,Option.map_some] at hh
  have hc : candidate≤ S := by simpa only [hscore,TreeWordRelabel.unary_length] using small 20 (by decide)
  have hb : best≤ S := by simpa only [hbest,TreeWordRelabel.unary_length] using small 33 (by decide)
  refine ⟨final.mapRegisters slot r,?_,?_,?_,?_,?_⟩
  · simpa only [WordConfig.mapRegisters,hembed,WordProgram.mapRegisters] using hh
  · simpa only [WordConfig.mapRegisters,hi.extend_apply,hr,smallFile] using selected_tree candidate best smallFile
  · simpa only [WordConfig.mapRegisters,hi.extend_apply,hr] using selected_score_min candidate best smallFile hscore hbest
  · intro j hj
    by_cases hslot : ∃ i,slot i=j
    · obtain ⟨i,rfl⟩ := hslot
      have hout : i∉writes := fun hin => hj ⟨i,hin,rfl⟩
      simpa only [WordConfig.mapRegisters,hi.extend_apply,hr,smallFile] using frame candidate best smallFile i hout
    · exact Function.extend_apply' final.registers r j hslot
  · intro i hiRead
    simpa only [WordConfig.mapRegisters,hi.extend_apply,hr] using
      small_preserved candidate best S smallFile hc hb small i hiRead

theorem program_finite : Finite (Control program) := by infer_instance

end QuartetApprox.TreeWordMinimum
