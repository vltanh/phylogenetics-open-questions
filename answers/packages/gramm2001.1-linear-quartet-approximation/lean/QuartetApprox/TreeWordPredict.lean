module
public import QuartetApprox.TreeWordPredictEdges
@[expose] public section
namespace QuartetApprox.TreeWordPredict
open WordProgram
open TreeWordRelabel (unary)
set_option maxRecDepth 10000
set_option synthInstance.maxSize 30000

def program {K b : Nat} (slot : Fin 32 → Fin (K+1)) (profile current flag loc : Fin (K+1))
    (anchor : Fin b → Fin (K+1)) (t : Tree Nat) :=
  sequence (TreeWordWriteUnary.program (edgeNames t).length
      (TreeWordPredictEdges.value t (TreeWordTemplate.rootIndex t)) loc)
    (TreeWordPredictEdges.scanProgram slot profile current flag loc anchor t)
def clock (b : Nat) (t : Tree Nat) (S : Nat) :=
  2000*((edgeNames t).length+1)*((TreeWordTemplate.pairIndices b).length+1)*(S+1)^4

theorem runs_predict {K b : Nat} (slot : Fin 32 → Fin (K+1)) (hi : Function.Injective slot)
    (profile current flag loc : Fin (K+1)) (anchor : Fin b → Fin (K+1))
    (outsideProfile : ∀ j,profile≠slot j) (outsideCurrent : ∀ j,current≠slot j)
    (outsideAnchor : ∀ i j,anchor i≠slot j) (outsideFlag : ∀ j,flag≠slot j)
    (outsideLoc : ∀ j,loc≠slot j) (locFlag : loc≠flag)
    (flagProfile : profile≠flag) (flagCurrent : current≠flag) (flagAnchor : ∀ i,anchor i≠flag)
    (locProfile : profile≠loc) (locCurrent : current≠loc) (locAnchor : ∀ i,anchor i≠loc)
    (t : Tree Nat) (n S x : Nat) (labels : Fin b → Nat) (ordered : StrictMono labels)
    (fresh : ∀ i,x≠labels i) (hx : x<n) (hn : ∀ i,labels i<n) (nS : n ≤ S)
    (oneS : 1 ≤ S) (edgeS : (edgeNames t).length ≤ S) (data : Profile) (r : RegisterFile K)
    (input : r profile=inputCode 3 n data) (currentWord : r current=unary x)
    (anchorWords : ∀ i,r (anchor i)=unary (labels i)) (small : WordBound S r) :
    (program slot profile current flag loc anchor t).Runs (clock b t S) r (fun final =>
      WordBound S final ∧ final loc=unary (TreeWordTemplate.predictedIndex labels x t data).val ∧
      ∀ k,k≠flag → k≠loc → (¬∃ a,slot a=k) → final k=r k) := by
  obtain ⟨first,hfirst,hfirsteq,hsmall⟩ := TreeWordWriteUnary.runs_write (edgeNames t).length
    (TreeWordPredictEdges.value t (TreeWordTemplate.rootIndex t)) loc S edgeS r small
  have hp : first.registers profile=inputCode 3 n data := by
    simpa only [hfirsteq,Function.update_of_ne locProfile] using input
  have hxw : first.registers current=unary x := by
    simpa only [hfirsteq,Function.update_of_ne locCurrent] using currentWord
  have haw (i : Fin b) : first.registers (anchor i)=unary (labels i) := by
    simpa only [hfirsteq,Function.update_of_ne (locAnchor i)] using anchorWords i
  have hloc : first.registers loc=unary (TreeWordTemplate.rootIndex t).val := by
    simp only [hfirsteq,Function.update_self,TreeWordPredictEdges.value]
  have hr := TreeWordPredictEdges.runs_scan slot hi profile current flag loc anchor
    outsideProfile outsideCurrent outsideAnchor outsideFlag outsideLoc locFlag
    flagProfile flagCurrent flagAnchor locProfile locCurrent locAnchor t n S x labels ordered
    fresh hx hn nS oneS edgeS data first.registers hp hxw haw hloc hsmall
  have hs := runs_sequence (TreeWordWriteUnary.program (edgeNames t).length
      (TreeWordPredictEdges.value t (TreeWordTemplate.rootIndex t)) loc)
    (TreeWordPredictEdges.scanProgram slot profile current flag loc anchor t)
    (10*(S+1)) (TreeWordPredictEdges.scanClock b t S) r _
    ⟨first,hfirst,hr⟩
  have hpost := hs.post (next := fun final =>
    WordBound S final ∧ final loc=unary (TreeWordTemplate.predictedIndex labels x t data).val ∧
      ∀ k,k≠flag → k≠loc → (¬∃ a,slot a=k) → final k=r k) (by
    intro final hf
    refine ⟨hf.1,hf.2.1,?_⟩
    intro k hk hl ho
    simpa only [hfirsteq,Function.update_of_ne hl] using hf.2.2 k hk hl ho)
  exact hpost.mono (by
    unfold TreeWordPredictEdges.scanClock TreeWordPredictEdge.clock TreeWordPredictPair.clock clock
    have hpow : S+1 ≤ (S+1)^4 := by nlinarith [Nat.zero_le (S^2),Nat.zero_le (S^3),Nat.zero_le (S^4)]
    set E := (edgeNames t).length
    set P := (TreeWordTemplate.pairIndices b).length
    have h1 : 1 ≤ (S+1)^4 := by
      have h : 0<(S+1)^4 := by positivity
      omega
    calc
      10*(S+1)+(E*(P*(1100*(S+1)^4+1)+20*(S+1)+3+1)+1)+1
          = E*P*(1100*(S+1)^4)+E*P+E*(20*(S+1)+4)+10*(S+1)+2 := by ring
      _ ≤ E*P*(1100*(S+1)^4)+E*P*((S+1)^4)+E*(24*(S+1)^4)+10*((S+1)^4)+2*((S+1)^4) := by
        have hb : E*P ≤ E*P*((S+1)^4) := by
          simpa only [Nat.mul_one] using Nat.mul_le_mul_left (E*P) h1
        have hc : E*(20*(S+1)+4) ≤ E*(24*(S+1)^4) :=
          Nat.mul_le_mul_left E (by omega)
        have hd := Nat.mul_le_mul_left 10 hpow
        have he : 2 ≤ 2*((S+1)^4) := by
          simpa only [Nat.mul_one] using Nat.mul_le_mul_left 2 h1
        omega
      _ = (1101*E*P+24*E+12)*(S+1)^4 := by ring
      _ ≤ 2000*(E+1)*(P+1)*(S+1)^4 := by
        exact Nat.mul_le_mul_right _ (by nlinarith [Nat.zero_le (E*P)]))

theorem program_finite {K b : Nat} (slot : Fin 32 → Fin (K+1)) (profile current flag loc : Fin (K+1))
    (anchor : Fin b → Fin (K+1)) (t : Tree Nat) :
    Finite (Control (program slot profile current flag loc anchor t)) := by infer_instance

end QuartetApprox.TreeWordPredict
