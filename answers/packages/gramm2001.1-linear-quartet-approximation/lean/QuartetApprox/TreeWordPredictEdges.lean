module
public import QuartetApprox.TreeWordPredictEdge
public import QuartetApprox.TreeWordTemplateIndex
@[expose] public section
namespace QuartetApprox.TreeWordPredictEdges
open WordProgram
open TreeWordRelabel (unary)
set_option maxRecDepth 10000
set_option synthInstance.maxSize 30000

def value (t : Tree Nat) (i : Fin (edgeNames t).length) : Fin ((edgeNames t).length+1) :=
  ⟨i.val,by omega⟩
def body {K b : Nat} (slot : Fin 32 → Fin (K+1)) (profile current flag loc : Fin (K+1))
    (anchor : Fin b → Fin (K+1)) (t : Tree Nat) (i : Fin (edgeNames t).length) :=
  TreeWordPredictEdge.program slot profile current flag loc anchor t (TreeWordTemplate.edgeAt t i)
    (edgeNames t).length (value t i)
def scanProgram {K b : Nat} (slot : Fin 32 → Fin (K+1)) (profile current flag loc : Fin (K+1))
    (anchor : Fin b → Fin (K+1)) (t : Tree Nat) :=
  chain (body slot profile current flag loc anchor t) (List.finRange (edgeNames t).length).reverse
def scanClock (b : Nat) (t : Tree Nat) (S : Nat) :=
  (edgeNames t).length*(TreeWordPredictEdge.clock b S+1)+1

theorem runs_scan {K b : Nat} (slot : Fin 32 → Fin (K+1)) (hi : Function.Injective slot)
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
    (anchorWords : ∀ i,r (anchor i)=unary (labels i))
    (initialLoc : r loc=unary (TreeWordTemplate.rootIndex t).val) (small : WordBound S r) :
    (scanProgram slot profile current flag loc anchor t).Runs (scanClock b t S) r (fun final =>
      WordBound S final ∧
      final loc=unary (TreeWordTemplate.predictedIndex labels x t data).val ∧
      ∀ k,k≠flag → k≠loc → (¬∃ a,slot a=k) → final k=r k) := by
  let Code (index : Fin (edgeNames t).length) (f : RegisterFile K) : Prop :=
    WordBound S f ∧ f loc=unary index.val ∧
      ∀ k,k≠flag → k≠loc → (¬∃ a,slot a=k) → f k=r k
  let next (i old : Fin (edgeNames t).length) :=
    if TreeWordTemplate.matching labels x t (TreeWordTemplate.edgeAt t i) data then i else old
  have step (i index : Fin (edgeNames t).length) (f : RegisterFile K) (hf : Code index f) :
      (body slot profile current flag loc anchor t i).Runs (TreeWordPredictEdge.clock b S) f (Code (next i index)) := by
    have hp : f profile=inputCode 3 n data :=
      (hf.2.2 profile flagProfile locProfile (by rintro ⟨a,h⟩; exact outsideProfile a h.symm)).trans input
    have hxw : f current=unary x :=
      (hf.2.2 current flagCurrent locCurrent (by rintro ⟨a,h⟩; exact outsideCurrent a h.symm)).trans currentWord
    have haw (j : Fin b) : f (anchor j)=unary (labels j) :=
      (hf.2.2 (anchor j) (flagAnchor j) (locAnchor j)
        (by rintro ⟨a,h⟩; exact outsideAnchor j a h.symm)).trans (anchorWords j)
    have he := TreeWordPredictEdge.runs_edge slot hi profile current flag loc anchor
      outsideProfile outsideCurrent outsideAnchor outsideFlag outsideLoc locFlag
      flagProfile flagCurrent flagAnchor t (TreeWordTemplate.edgeAt t i) (edgeNames t).length (value t i)
      n S x labels ordered fresh hx hn nS oneS edgeS data f hp hxw haw hf.1
    exact he.post (by
      intro final hh
      refine ⟨hh.1,?_,?_⟩
      · rw [hh.2.1,hf.2.1]
        dsimp only [next,value]
        split <;> rfl
      · intro k hk hl ho
        exact (hh.2.2 k hk hl ho).trans (hf.2.2 k hk hl ho))
  have he := chain_runs (body slot profile current flag loc anchor t) next Code
    (TreeWordPredictEdge.clock b S) step (List.finRange (edgeNames t).length).reverse
    (TreeWordTemplate.rootIndex t) r ⟨small,initialLoc,by intro _ _ _ _; rfl⟩
  simpa only [scanProgram,scanClock,List.length_reverse,List.length_finRange,
    TreeWordTemplate.predictedIndex,next,Code] using he

end QuartetApprox.TreeWordPredictEdges
