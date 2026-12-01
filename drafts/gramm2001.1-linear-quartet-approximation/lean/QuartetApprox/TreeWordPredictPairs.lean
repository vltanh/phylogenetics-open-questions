module
public import QuartetApprox.TreeWordPredictPair
public import QuartetApprox.TreeWordTemplateMatching
@[expose] public section
namespace QuartetApprox.TreeWordPredictPairs
open WordProgram
open TreeWordRelabel (unary)
set_option maxRecDepth 8000
set_option synthInstance.maxSize 30000

def flagWord (ok : Bool) : List Bool := if ok then [true] else []
def sources {K b : Nat} (profile current : Fin (K+1)) (anchor : Fin b → Fin (K+1))
    (pair : Fin b × Fin b) : Fin 4 → Fin (K+1) := ![profile,current,anchor pair.1,anchor pair.2]
def body {K b : Nat} (slot : Fin 32 → Fin (K+1)) (profile current flag : Fin (K+1))
    (anchor : Fin b → Fin (K+1)) (t : Tree Nat) (e : Finset Nat) (pair : Fin b × Fin b) :=
  TreeWordPredictPair.program slot (sources profile current anchor pair) flag t e pair.1 pair.2
def program {K b : Nat} (slot : Fin 32 → Fin (K+1)) (profile current flag : Fin (K+1))
    (anchor : Fin b → Fin (K+1)) (t : Tree Nat) (e : Finset Nat) :=
  chain (body slot profile current flag anchor t e) (TreeWordTemplate.pairIndices b)

theorem fold_and {A : Type} (xs : List A) (f : A → Bool) (ok : Bool) :
    xs.foldl (fun ok a => ok && f a) ok=(ok && xs.all f) := by
  induction xs generalizing ok with
  | nil => simp
  | cons a xs ih => simp only [List.foldl_cons,List.all_cons,ih,Bool.and_assoc]

theorem runs_pairs {K b : Nat} (slot : Fin 32 → Fin (K+1)) (hi : Function.Injective slot)
    (profile current flag : Fin (K+1)) (anchor : Fin b → Fin (K+1))
    (outsideProfile : ∀ j,profile≠slot j) (outsideCurrent : ∀ j,current≠slot j)
    (outsideAnchor : ∀ i j,anchor i≠slot j) (outsideFlag : ∀ j,flag≠slot j)
    (flagProfile : profile≠flag) (flagCurrent : current≠flag) (flagAnchor : ∀ i,anchor i≠flag)
    (t : Tree Nat) (e : Finset Nat) (n S x : Nat) (labels : Fin b → Nat)
    (ordered : StrictMono labels) (fresh : ∀ i,x≠labels i)
    (hx : x<n) (hn : ∀ i,labels i<n) (nS : n ≤ S) (data : Profile)
    (r : RegisterFile K) (input : r profile=inputCode 3 n data)
    (currentWord : r current=unary x) (anchorWords : ∀ i,r (anchor i)=unary (labels i))
    (ok : Bool) (initialFlag : r flag=flagWord ok) (small : WordBound S r) :
    (program slot profile current flag anchor t e).Runs
      ((TreeWordTemplate.pairIndices b).length*(TreeWordPredictPair.clock S+1)+1) r
      (fun final => WordBound S final ∧
        final flag=flagWord (ok && TreeWordTemplate.matching labels x t e data) ∧
        ∀ k,k≠flag → (¬∃ a,slot a=k) → final k=r k) := by
  let accepts (pair : Fin b × Fin b) := TreeWordTemplate.expected t e pair.1 pair.2
    (TreeWordPredictOrder.position x (labels pair.1) (labels pair.2))==
      data ([x,labels pair.1,labels pair.2].mergeSort (·≤·))
  let Code (ok : Bool) (f : RegisterFile K) : Prop := WordBound S f ∧ f flag=flagWord ok ∧
    ∀ k,k≠flag → (¬∃ a,slot a=k) → f k=r k
  have step (pair : Fin b × Fin b) (hpair : pair∈TreeWordTemplate.pairIndices b)
      (passed : Bool) (f : RegisterFile K) (hf : Code passed f) :
      (body slot profile current flag anchor t e pair).Runs (TreeWordPredictPair.clock S) f
        (Code (passed && accepts pair)) := by
    have hlt := (TreeWordTemplate.mem_pairIndices pair.1 pair.2).mp hpair
    have hsource (i : Fin 4) (j : Fin 32) : sources profile current anchor pair i≠slot j := by
      fin_cases i
      · exact outsideProfile j
      · exact outsideCurrent j
      · exact outsideAnchor pair.1 j
      · exact outsideAnchor pair.2 j
    have hprofile : f profile=inputCode 3 n data :=
      (hf.2.2 profile flagProfile (by rintro ⟨a,h⟩; exact outsideProfile a h.symm)).trans input
    have hcurrent : f current=unary x :=
      (hf.2.2 current flagCurrent (by rintro ⟨a,h⟩; exact outsideCurrent a h.symm)).trans currentWord
    have hanchor (i : Fin b) : f (anchor i)=unary (labels i) :=
      (hf.2.2 (anchor i) (flagAnchor i) (by rintro ⟨a,h⟩; exact outsideAnchor i a h.symm)).trans (anchorWords i)
    have hlabels (i : Fin 3) : f (sources profile current anchor pair ⟨i.val+1,by omega⟩)=
        unary (![x,labels pair.1,labels pair.2] i) := by
      fin_cases i
      · exact hcurrent
      · exact hanchor pair.1
      · exact hanchor pair.2
    have hr := TreeWordPredictPair.eval_pair slot hi (sources profile current anchor pair) hsource
      flag outsideFlag t e pair.1 pair.2 n S x (labels pair.1) (labels pair.2) hx (hn _) (hn _)
      (ordered hlt) (fresh _) (fresh _) nS data f hprofile hlabels hf.1
    exact hr.post (by
      intro final hp
      refine ⟨hp.1,?_,?_⟩
      · rw [hp.2.1,hf.2.1]
        change (if accepts pair then flagWord passed else [])=flagWord (passed && accepts pair)
        cases passed <;> cases accepts pair <;> rfl
      · intro k hk ho
        exact (hp.2.2 k hk ho).trans (hf.2.2 k hk ho))
  have hchain := chain_runs_mem (body slot profile current flag anchor t e)
    (fun pair ok => ok && accepts pair) Code (TreeWordPredictPair.clock S)
    (TreeWordTemplate.pairIndices b) step ok r ⟨small,initialFlag,by intro _ _ _; rfl⟩
  simpa only [program,fold_and,TreeWordTemplate.matching,accepts,Code] using hchain

end QuartetApprox.TreeWordPredictPairs
