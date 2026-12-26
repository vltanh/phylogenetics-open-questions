module
public import QuartetApprox.TreeWordPredictPairQuery
public import QuartetApprox.TreeWordTemplateLabels
@[expose] public section
namespace QuartetApprox.TreeWordPredictPair
open WordProgram
open TreeWordRelabel (unary)
set_option maxRecDepth 7000
set_option synthInstance.maxSize 20000

def keepFlag {K : Nat} (keep : Bool) (flag : Fin (K+1)) : WordProgram K Bool :=
  if keep then ⟨true,fun _ => .halt⟩ else clearProgram flag
def keepRegisters {K : Nat} (keep : Bool) (flag : Fin (K+1)) (r : RegisterFile K) :=
  if keep then r else Function.update r flag []

theorem eval_keepFlag {K : Nat} (keep : Bool) (flag : Fin (K+1))
    (S : Nat) (r : RegisterFile K) (hs : (r flag).length ≤ S) :
    (keepFlag keep flag).eval (S+2) ⟨(keepFlag keep flag).start,r⟩=
      some ⟨true,keepRegisters keep flag r⟩ := by
  cases keep
  · rw [show (keepFlag false flag).start=false from rfl]
    have h := eval_clearProgram flag r
    have hp := (clearProgram flag).eval_add_fuel _ (S-(r flag).length) _ _ h
    simpa only [keepFlag,Bool.false_eq_true,ite_false,keepRegisters,
      show (r flag).length+2+(S-(r flag).length)=S+2 by omega] using hp
  · rfl

def agree {K b : Nat} (slot : Fin 32 → Fin (K+1)) (source : Fin 4 → Fin (K+1))
    (t : Tree Nat) (e : Finset Nat) (i j : Fin b) : Control (TreeWordPredictPairQuery.program slot source) → Bool
  | .second q => TreeWordTemplate.expected t e i j (TreeWordPredictQuery.resultPosition q)==
      TreeWordPredictQuery.resultValue q
  | _ => false
def program {K b : Nat} (slot : Fin 32 → Fin (K+1)) (source : Fin 4 → Fin (K+1))
    (flag : Fin (K+1)) (t : Tree Nat) (e : Finset Nat) (i j : Fin b) :=
  branch (TreeWordPredictPairQuery.program slot source)
    (fun q => keepFlag (agree slot source t e i j q) flag)
def clock (S : Nat) := 1100*(S+1)^4

theorem eval_pair {K b : Nat} (slot : Fin 32 → Fin (K+1))
    (hi : Function.Injective slot) (source : Fin 4 → Fin (K+1))
    (outside : ∀ i j,source i≠slot j) (flag : Fin (K+1))
    (flagOutside : ∀ j,flag≠slot j) (t : Tree Nat) (e : Finset Nat) (i j : Fin b)
    (n S x a c : Nat) (hx : x<n) (ha : a<n) (hc : c<n) (hac : a<c) (hxa : x≠a) (hxc : x≠c)
    (nS : n ≤ S) (data : Profile) (r : RegisterFile K)
    (input : r (source 0)=inputCode 3 n data)
    (labels : ∀ k : Fin 3,r (source ⟨k.val+1,by omega⟩)=unary (![x,a,c] k))
    (small : WordBound S r) :
    (program slot source flag t e i j).Runs (clock S) r (fun final =>
      WordBound S final ∧
      final flag=(if TreeWordTemplate.expected t e i j (TreeWordPredictOrder.position x a c)==
        data ([x,a,c].mergeSort (·≤·)) then r flag else []) ∧
      ∀ k,k≠flag → (¬∃ a,slot a=k) → final k=r k) := by
  obtain ⟨middle,hquery,hsmall,hframe⟩ := TreeWordPredictPairQuery.eval_pair slot hi source outside
    n S x a c hx ha hc hac hxa hxc nS data r input labels small
  let accepts := TreeWordTemplate.expected t e i j (TreeWordPredictOrder.position x a c)==
    data ([x,a,c].mergeSort (·≤·))
  let q : Control (TreeWordPredictPairQuery.program slot source) := SequenceState.second (TreeWordPredictPairQuery.finalState
    (TreeWordPredictOrder.position x a c) (data ([x,a,c].mergeSort (·≤·))))
  have he := eval_keepFlag accepts flag S middle (hsmall flag)
  have hwhole := branch_eval (TreeWordPredictPairQuery.program slot source)
    (fun q => keepFlag (agree slot source t e i j q) flag)
    (TreeWordPredictPairQuery.clock S) _ ⟨q,middle⟩ (S+2)
    ⟨true,keepRegisters accepts flag middle⟩ hquery (by
      simpa only [agree,q,TreeWordPredictPairQuery.finalState,TreeWordPredictQuery.resultPosition,
        TreeWordPredictQuery.resultValue,TreeWordRouteProgram.decoded,accepts] using he)
  have hr : (program slot source flag t e i j).Runs
      (TreeWordPredictPairQuery.clock S+(S+2)+1) r (fun final =>
        WordBound S final ∧ final flag=(if accepts then r flag else []) ∧
        ∀ k,k≠flag → (¬∃ a,slot a=k) → final k=r k) := by
    refine ⟨_,hwhole,?_,?_,?_⟩
    · cases accepts <;> simp only [keepRegisters,Bool.false_eq_true,ite_false,ite_true]
      · exact WordBound.update S middle hsmall flag [] (by simp)
      · exact hsmall
    · have hf : middle flag=r flag := hframe flag (by
        rintro ⟨a,h⟩; exact flagOutside a h.symm)
      cases accepts <;> simp [WordConfig.mapState,keepRegisters,hf]
    · intro k hk hn
      cases accepts <;> simpa [WordConfig.mapState,keepRegisters,Function.update_of_ne hk] using hframe k hn
  exact hr.mono (by
    unfold TreeWordPredictPairQuery.clock clock
    nlinarith [Nat.zero_le (S^2),Nat.zero_le (S^3),Nat.zero_le (S^4)])

end QuartetApprox.TreeWordPredictPair
