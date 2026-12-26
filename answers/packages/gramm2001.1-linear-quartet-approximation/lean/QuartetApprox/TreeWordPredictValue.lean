module
public import QuartetApprox.TreeWordPredictQuery
@[expose] public section
namespace QuartetApprox.TreeWordPredictQuery
open WordProgram TreeWordScoreGuard
open TreeWordRelabel (unary)
set_option maxRecDepth 6000
set_option synthInstance.maxSize 20000

def valueFinish := branch TreeWordPredictOrder.program (fun _ => TreeWordTagRead.program (18 : Fin 32))
def valueProgram := sequence program valueFinish
def valueClock (S : Nat) := 900*(S+1)^4

def resultPosition : Control valueProgram → Fin 3
  | .second (.second orderState _) => TreeWordRouteProgram.decoded orderState
  | _ => 0
def resultValue : Control valueProgram → Fin 3
  | .second (.second _ (.inr value)) => value
  | _ => 0

/-- Return both the actual insertion position and the literal source tag
in finite control, with the saved labels intact and both IO words empty. -/
theorem eval_value (n S x a b : Nat) (hx : x<n) (ha : a<n) (hb : b<n)
    (hab : a<b) (hxa : x≠a) (hxb : x≠b) (nS : n ≤ S) (data : Profile) (r : Registers)
    (input : r 18=inputCode 3 n data)
    (saved : ∀ i,r (TreeWordProfileMatch.targetSlots i)=unary (![x,a,b] i))
    (small : StreamSmall S (18 : Fin 32) 20 r) (oldAcc : (r 20).length ≤ S) :
    ∃ final : Registers,valueProgram.eval (valueClock S) ⟨valueProgram.start,r⟩=
      some ⟨.second (.second (.second (.done (TreeWordPredictOrder.position x a b)))
        (.inr (data ([x,a,b].mergeSort (·≤·))))),final⟩ ∧
      StreamFrame TreeWordProfileLookup.writes final r ∧ StreamSmall S (18 : Fin 32) 20 final ∧
      final 18=[] ∧ final 20=[] := by
  let want := data ([x,a,b].mergeSort (·≤·))
  obtain ⟨queryFinal,hquery,qpost⟩ := query_runs n S x a b hx ha hb hab hxa hxb nS data r input saved small oldAcc
  have qsaved (i : Fin 3) : queryFinal.registers (TreeWordProfileMatch.targetSlots i)=unary (![x,a,b] i) :=
    (qpost.1 _ (by fin_cases i <;> decide)).trans (saved i)
  have env : TreeWordPredictOrder.Environment S x a b queryFinal.registers :=
    ⟨qsaved 0,qsaved 1,qsaved 2,(Nat.le_of_lt hx).trans nS,(Nat.le_of_lt ha).trans nS,(Nat.le_of_lt hb).trans nS⟩
  have hg : Good S queryFinal.registers queryFinal.registers := ⟨by intro j _ _ _; rfl,
    qpost.2.1 29 (by decide) (by decide),qpost.2.1 30 (by decide) (by decide),qpost.2.1 31 (by decide) (by decide)⟩
  have emptyQ : (queryFinal.registers 20).length ≤ S := by simp only [qpost.2.2.1,List.length_nil]; omega
  obtain ⟨middle,horder,mpost⟩ := TreeWordPredictOrder.eval_order S x a b queryFinal.registers queryFinal.registers env hg emptyQ
  have midSmall := TreeWordScoreLoops.result_small S queryFinal.registers middle (queryFinal.registers 18) [] qpost.2.1 mpost
  have midSource : middle 18=tagBits want := by
    have h := mpost.1 18 (by decide) (by decide) (by decide)
    simpa [withIO,want,qpost.2.2.2] using h
  have midEmpty : middle 20=[] := by
    simpa [withIO] using mpost.1 20 (by decide) (by decide) (by decide)
  have midFrame : StreamFrame TreeWordProfileLookup.writes middle queryFinal.registers := by
    intro j hj
    have h18 : j≠18 := by intro h; subst j; exact hj (by decide)
    have h20 : j≠20 := by intro h; subst j; exact hj (by decide)
    have h29 : j≠29 := by intro h; subst j; exact hj (by decide)
    have h30 : j≠30 := by intro h; subst j; exact hj (by decide)
    have h31 : j≠31 := by intro h; subst j; exact hj (by decide)
    simpa only [withIO,Function.update_of_ne h18,Function.update_of_ne h20] using mpost.1 j h29 h30 h31
  have htag := TreeWordTagRead.eval_tag (18 : Fin 32) want [] middle (by simpa only [List.append_nil] using midSource)
  have hfinish := branch_eval TreeWordPredictOrder.program (fun _ => TreeWordTagRead.program (18 : Fin 32))
    (70*(S+1)) ⟨TreeWordPredictOrder.program.start,queryFinal.registers⟩
    ⟨.second (.done (TreeWordPredictOrder.position x a b)),middle⟩ 3
    ⟨.inr want,Function.update middle (18 : Fin 32) []⟩ horder htag
  have hwhole := sequence_eval program valueFinish _ _ _ _ _ hquery hfinish
  have ht : clock S+(70*(S+1)+3+1)+1 ≤ valueClock S := by
    dsimp only [clock,valueClock]
    nlinarith [Nat.zero_le (S^2),Nat.zero_le (S^3),Nat.zero_le (S^4)]
  have hp := valueProgram.eval_add_fuel _ (valueClock S-(clock S+(70*(S+1)+3+1)+1)) _ _ hwhole
  refine ⟨Function.update middle 18 [],?_,?_,?_,by simp,?_⟩
  · rw [show valueProgram.start=.first program.start from rfl]
    simpa only [Nat.add_sub_of_le ht,valueProgram,WordConfig.mapState,want] using hp
  · intro j hj
    have h18 : j≠18 := by intro h; subst j; exact hj (by decide)
    rw [Function.update_of_ne h18]
    exact (midFrame j hj).trans (qpost.1 j hj)
  · intro j h18 h20
    simpa only [Function.update_of_ne h18] using midSmall j h18 h20
  · simpa only [Function.update_of_ne (show (20 : Fin 32)≠18 by decide)] using midEmpty

theorem valueProgram_finite : Finite (Control valueProgram) := by infer_instance

theorem eval_value_saved {K : Nat} (slot : Fin 32 → Fin (K+1)) (hi : Function.Injective slot)
    (n S x a b : Nat) (hx : x<n) (ha : a<n) (hb : b<n)
    (hab : a<b) (hxa : x≠a) (hxb : x≠b) (nS : n ≤ S) (data : Profile) (r : RegisterFile K)
    (input : r (slot 18)=inputCode 3 n data)
    (saved : ∀ i,r (slot (TreeWordProfileMatch.targetSlots i))=unary (![x,a,b] i))
    (small : StreamSmall S (18 : Fin 32) 20 (fun i => r (slot i))) (oldAcc : (r (slot 20)).length ≤ S) :
    ∃ final : RegisterFile K,(valueProgram.mapRegisters slot).eval (valueClock S)
      ⟨(valueProgram.mapRegisters slot).start,r⟩=
      some ⟨.second (.second (.second (.done (TreeWordPredictOrder.position x a b)))
        (.inr (data ([x,a,b].mergeSort (·≤·))))),final⟩ ∧
      StreamFrame TreeWordProfileLookup.writes (fun i => final (slot i)) (fun i => r (slot i)) ∧
      StreamSmall S (18 : Fin 32) 20 (fun i => final (slot i)) ∧
      final (slot 18)=[] ∧ final (slot 20)=[] ∧ ∀ j,(¬∃ i,slot i=j) → final j=r j := by
  let smallFile : Registers := fun i => r (slot i)
  obtain ⟨final,he,hframe,hsmall,h18,h20⟩ := eval_value n S x a b hx ha hb hab hxa hxb nS data smallFile input saved small oldAcc
  have hembed : Function.extend slot smallFile r=r := extend_registerFile_self slot hi r
  have hrestrict : (fun i => Function.extend slot final r (slot i))=final := by
    funext i; exact hi.extend_apply final r i
  have hh := eval_mapRegisters valueProgram slot hi r (valueClock S) ⟨valueProgram.start,smallFile⟩
  rw [he,Option.map_some] at hh
  refine ⟨Function.extend slot final r,?_,?_,?_,?_,?_,?_⟩
  · rw [show (valueProgram.mapRegisters slot).start=valueProgram.start from rfl]
    simpa only [WordConfig.mapRegisters,hembed] using hh
  · simpa only [hrestrict] using hframe
  · simpa only [hrestrict] using hsmall
  · simpa only [hi.extend_apply] using h18
  · simpa only [hi.extend_apply] using h20
  · intro j hj
    exact Function.extend_apply' _ _ _ hj

end QuartetApprox.TreeWordPredictQuery
