module
public import QuartetApprox.TreeWordPredictSetup
@[expose] public section
namespace QuartetApprox.TreeWordPredictPairQuery
open WordProgram
open TreeWordRelabel (unary)
set_option maxRecDepth 6000
set_option synthInstance.maxSize 20000

def program {K : Nat} (slot : Fin 32 → Fin (K+1)) (source : Fin 4 → Fin (K+1)) :=
  sequence (TreeWordPredictSetup.program slot source)
    (TreeWordPredictQuery.valueProgram.mapRegisters slot)
def clock (S : Nat) := 1000*(S+1)^4
def finalState (p value : Fin 3) : Control TreeWordPredictQuery.valueProgram :=
  .second (.second (.second (.done p)) (.inr value))

theorem eval_pair {K : Nat} (slot : Fin 32 → Fin (K+1))
    (hi : Function.Injective slot) (source : Fin 4 → Fin (K+1))
    (outside : ∀ i j,source i≠slot j) (n S x a b : Nat)
    (hx : x<n) (ha : a<n) (hb : b<n) (hab : a<b) (hxa : x≠a) (hxb : x≠b)
    (nS : n ≤ S) (data : Profile) (r : RegisterFile K)
    (input : r (source 0)=inputCode 3 n data)
    (labels : ∀ i : Fin 3,r (source ⟨i.val+1,by omega⟩)=unary (![x,a,b] i))
    (small : WordBound S r) :
    ∃ final : RegisterFile K,(program slot source).eval (clock S) ⟨(program slot source).start,r⟩=
      some ⟨.second (finalState (TreeWordPredictOrder.position x a b)
        (data ([x,a,b].mergeSort (·≤·)))),final⟩ ∧ WordBound S final ∧
      ∀ j,(¬∃ i,slot i=j) → final j=r j := by
  obtain ⟨prepared,hprep,hreg,hsmall⟩ := TreeWordPredictSetup.runs_setup slot hi source outside S r small
  have hp (i : Fin 4) : prepared.registers (slot (TreeWordPredictSetup.target i))=r (source i) := by
    rw [hreg]
    exact TreeWordPredictSetup.registers_target slot hi source outside r i
  have hpInput : prepared.registers (slot 18)=inputCode 3 n data := (hp 0).trans input
  have hpLabels (i : Fin 3) : prepared.registers (slot (TreeWordProfileMatch.targetSlots i))=unary (![x,a,b] i) := by
    fin_cases i
    · exact (hp 1).trans (labels 0)
    · exact (hp 2).trans (labels 1)
    · exact (hp 3).trans (labels 2)
  obtain ⟨final,he,hframe,hprivate,h18,h20,houtside⟩ :=
    TreeWordPredictQuery.eval_value_saved slot hi n S x a b hx ha hb hab hxa hxb nS data
      prepared.registers hpInput hpLabels (fun i _ _ => hsmall (slot i)) (hsmall (slot 20))
  have hwhole := sequence_eval (TreeWordPredictSetup.program slot source)
    (TreeWordPredictQuery.valueProgram.mapRegisters slot) _ _ _ _ _ hprep he
  have ht : 45*(S+1)+TreeWordPredictQuery.valueClock S+1 ≤ clock S := by
    unfold TreeWordPredictQuery.valueClock clock
    nlinarith [Nat.zero_le (S^2),Nat.zero_le (S^3),Nat.zero_le (S^4)]
  have hfinal := (program slot source).eval_add_fuel _
    (clock S-(45*(S+1)+TreeWordPredictQuery.valueClock S+1)) _ _ hwhole
  refine ⟨final,?_,?_,?_⟩
  · rw [show (program slot source).start=.first (TreeWordPredictSetup.program slot source).start from rfl]
    simpa only [Nat.add_sub_of_le ht,program,WordConfig.mapState,finalState] using hfinal
  · intro j
    by_cases hj : ∃ i,slot i=j
    · obtain ⟨i,rfl⟩ := hj
      by_cases h1 : i=18
      · subst i; simp only [h18,List.length_nil]; omega
      · by_cases h2 : i=20
        · subst i; simp only [h20,List.length_nil]; omega
        · exact hprivate i h1 h2
    · rw [houtside j hj]
      exact hsmall j
  · intro j hj
    rw [houtside j hj,hreg]
    apply TreeWordPredictSetup.registers_frame
    · intro h; exact hj ⟨0,h.symm⟩
    · intro i h; exact hj ⟨TreeWordPredictSetup.target i,h.symm⟩

end QuartetApprox.TreeWordPredictPairQuery
