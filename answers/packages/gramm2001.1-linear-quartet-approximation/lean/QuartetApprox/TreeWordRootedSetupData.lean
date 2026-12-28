module
public import QuartetApprox.TreeWordClassesLoopData
public import QuartetApprox.TreeWordWriteUnary
public import QuartetApprox.TreeWordChain
public import QuartetApprox.TreeWordAnchorLayout
public import QuartetApprox.TreeWordLeaf
@[expose] public section
namespace QuartetApprox.TreeWordRootedSetup
open WordProgram TreeWordClasses
open TreeWordRelabel (unary)

structure ExtraSafe {K b : Nat} (l : Layout K b) (loop : Fin 3 → Fin (K+1)) (Ereg : Fin (K+1)) : Prop where
  outside_prefix : ∀ i,Ereg≠l.slot i
  outside_saved : ∀ i,Ereg≠l.saved i
  outside_loop : ∀ i,Ereg≠loop i

def profileSlots {K b : Nat} (l : Layout K b) : Fin 3 → Fin (K+1) := ![l.slot 0,l.profile,l.slot 12]
def headerCopySlots {K b : Nat} (l : Layout K b) : Fin 3 → Fin (K+1) := ![l.profile,l.slot 18,l.slot 13]
def headerSlots {K b : Nat} (l : Layout K b) (loop : Fin 3 → Fin (K+1)) : Fin 2 → Fin (K+1) :=
  ![l.slot 18,loop 0]

def seedProgram {K b : Nat} (l : Layout K b) :=
  chain (fun i : Fin b => TreeWordWriteUnary.program b ⟨i.val,by omega⟩ (l.anchor i)) (List.finRange b)
def seedRegisters {K b : Nat} (l : Layout K b) (xs : List (Fin b)) (r : RegisterFile K) :=
  xs.foldl (fun r i => Function.update r (l.anchor i) (unary i.val)) r

def prepare {K b : Nat} (l : Layout K b) (loop : Fin 3 → Fin (K+1)) :=
  sequence (copyProgram (profileSlots l))
    (sequence (copyProgram (headerCopySlots l))
      (sequence (clearProgram (loop 0)) (TreeWordLeaf.program.mapRegisters (headerSlots l loop))))
def constants {K b : Nat} (l : Layout K b) (Ereg : Fin (K+1)) (E : Nat) :=
  sequence (TreeWordWriteUnary.program 2 1 l.one)
    (sequence (TreeWordWriteUnary.program 2 2 l.two) (TreeWordWriteUnary.program E ⟨E,by omega⟩ Ereg))
def program {K b : Nat} (l : Layout K b) (loop : Fin 3 → Fin (K+1)) (Ereg : Fin (K+1)) (E : Nat) :=
  sequence (prepare l loop) (sequence (constants l Ereg E) (seedProgram l))

def preparedRegisters {K b : Nat} (l : Layout K b) (loop : Fin 3 → Fin (K+1))
    (r : RegisterFile K) (n : Nat) (data : Profile) :=
  let a := copyRegisters (profileSlots l) r
  let c := copyRegisters (headerCopySlots l) a
  Function.update (Function.update (Function.update c (loop 0) [])
    (l.slot 18) (tagStream ((choose 3 (List.range n)).map data))) (loop 0) (unary n)
def constantRegisters {K b : Nat} (l : Layout K b) (Ereg : Fin (K+1)) (E : Nat) (r : RegisterFile K) :=
  Function.update (Function.update (Function.update r l.one (unary 1)) l.two (unary 2)) Ereg (unary E)
def setupRegisters {K b : Nat} (l : Layout K b) (loop : Fin 3 → Fin (K+1)) (Ereg : Fin (K+1))
    (E n : Nat) (data : Profile) : RegisterFile K :=
  seedRegisters l (List.finRange b) (constantRegisters l Ereg E
    (preparedRegisters l loop (initialRegisters (inputCode 3 n data)) n data))

def prepareWrites {K b : Nat} (l : Layout K b) (loop : Fin 3 → Fin (K+1)) : Finset (Fin (K+1)) :=
  {l.profile,l.slot 12,l.slot 18,l.slot 13,loop 0}
def writes {K b : Nat} (l : Layout K b) (loop : Fin 3 → Fin (K+1)) (Ereg : Fin (K+1)) : Finset (Fin (K+1)) :=
  prepareWrites l loop ∪ {l.one,l.two,Ereg} ∪ Finset.univ.image l.anchor

def clock (b S : Nat) : Nat := (80+11*b)*(S+1)+5

end QuartetApprox.TreeWordRootedSetup
