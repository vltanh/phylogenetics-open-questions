module
public import QuartetApprox.TreeWordChain
public import QuartetApprox.TreeWordPredictValue
public import QuartetApprox.TreeWordAnchorLayout
@[expose] public section
namespace QuartetApprox.TreeWordPredictSetup
open WordProgram
set_option maxRecDepth 6000
set_option synthInstance.maxSize 20000

def target : Fin 4 → Fin 32 := ![18,12,13,14]
def copySlots {K : Nat} (slot : Fin 32 → Fin (K+1))
    (source : Fin 4 → Fin (K+1)) (i : Fin 4) : Fin 3 → Fin (K+1) :=
  ![source i,slot (target i),slot 0]
def items : List (Fin 4) := [0,1,2,3]
def program {K : Nat} (slot : Fin 32 → Fin (K+1)) (source : Fin 4 → Fin (K+1)) :=
  chain (fun i => copyProgram (copySlots slot source i)) items
def registers {K : Nat} (slot : Fin 32 → Fin (K+1))
    (source : Fin 4 → Fin (K+1)) (r : RegisterFile K) :=
  items.foldl (fun r i => copyRegisters (copySlots slot source i) r) r

theorem copySlots_injective {K : Nat} (slot : Fin 32 → Fin (K+1))
    (hi : Function.Injective slot) (source : Fin 4 → Fin (K+1))
    (outside : ∀ i j,source i≠slot j) (i : Fin 4) :
    Function.Injective (copySlots slot source i) := by
  have h0 := outside i (target i)
  have h1 := outside i 0
  have h0' := Ne.symm h0
  have h1' := Ne.symm h1
  have h2 : slot (target i)≠slot 0 := hi.ne (by fin_cases i <;> decide)
  intro a b hab
  fin_cases a <;> fin_cases b <;> simp_all [copySlots]

theorem runs_setup {K : Nat} (slot : Fin 32 → Fin (K+1))
    (hi : Function.Injective slot) (source : Fin 4 → Fin (K+1))
    (outside : ∀ i j,source i≠slot j) (S : Nat) (r : RegisterFile K)
    (small : WordBound S r) :
    (program slot source).Runs (45*(S+1)) r
      (fun final => final=registers slot source r ∧ WordBound S final) := by
  have hh := chain_runs (fun i => copyProgram (copySlots slot source i))
    (fun i r => copyRegisters (copySlots slot source i) r)
    (fun expected actual => actual=expected ∧ WordBound S actual) (10*(S+1))
    (by
      intro i expected actual hp
      rcases hp with ⟨rfl,ha⟩
      exact (TreeWordAnchor.copy_runs (copySlots slot source i)
        (copySlots_injective slot hi source outside i) S actual ha))
    items r r ⟨rfl,small⟩
  exact hh.mono (by simp only [items,List.length_cons,List.length_nil]; omega)

theorem registers_source {K : Nat} (slot : Fin 32 → Fin (K+1))
    (source : Fin 4 → Fin (K+1)) (outside : ∀ i j,source i≠slot j)
    (r : RegisterFile K) (i : Fin 4) :
    registers slot source r (source i)=r (source i) := by
  simp [registers,items,copyRegisters,copySlots,Function.update,outside]

theorem registers_target {K : Nat} (slot : Fin 32 → Fin (K+1))
    (hi : Function.Injective slot) (source : Fin 4 → Fin (K+1))
    (outside : ∀ i j,source i≠slot j) (r : RegisterFile K) (i : Fin 4) :
    registers slot source r (slot (target i))=r (source i) := by
  have hs (i : Fin 4) (j : Fin 32) : source i≠slot j := outside i j
  have hne (i j : Fin 32) (h : i≠j) : slot i≠slot j := hi.ne h
  fin_cases i <;>
    simp [registers,items,copyRegisters,copySlots,target,Function.update,
      hs,Ne.symm (hs _ _),hne]

theorem registers_frame {K : Nat} (slot : Fin 32 → Fin (K+1))
    (source : Fin 4 → Fin (K+1)) (r : RegisterFile K) (j : Fin (K+1))
    (h0 : j≠slot 0) (ht : ∀ i,j≠slot (target i)) :
    registers slot source r j=r j := by
  simp only [registers,items,List.foldl_cons,List.foldl_nil]
  exact (copyRegisters_frame _ _ _ (ht 3) h0).trans
    ((copyRegisters_frame _ _ _ (ht 2) h0).trans
      ((copyRegisters_frame _ _ _ (ht 1) h0).trans
        (copyRegisters_frame _ _ _ (ht 0) h0)))

end QuartetApprox.TreeWordPredictSetup
