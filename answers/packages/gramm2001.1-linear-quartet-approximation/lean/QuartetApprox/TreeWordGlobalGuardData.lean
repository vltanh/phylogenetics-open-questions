module
public import QuartetApprox.TreeWordClassesLayout
public import QuartetApprox.MachineWordRuns
@[expose] public section
namespace QuartetApprox.TreeWordGlobalGuard
open WordProgram TreeWordClasses
open TreeWordRelabel (unary)

abbrev CompareControl := Control (UnaryCompare.preserveProgram (K := 0) (fun _ : Fin 5 => 0))
def GuardControl : Nat → Type
  | 0 => Unit
  | n+1 => BranchState CompareControl (GuardControl n ⊕ Unit)

theorem guardControl_finite (n : Nat) : Finite (GuardControl n) := by
  induction n with
  | zero => exact inferInstanceAs (Finite Unit)
  | succ n ih =>
    let : Finite (GuardControl n) := ih
    let : Fintype (GuardControl n) := Fintype.ofFinite _
    exact inferInstanceAs (Finite (BranchState CompareControl (GuardControl n ⊕ Unit)))
instance (n : Nat) : Finite (GuardControl n) := guardControl_finite n
noncomputable instance (n : Nat) : Fintype (GuardControl n) := Fintype.ofFinite _

def compareSlots {K b : Nat} (l : Layout K b) (pair : Fin b×Fin b) : Fin 5 → Fin (K+1) :=
  ![l.anchor pair.1,l.anchor pair.2,l.slot 29,l.slot 30,l.slot 31]
def writes {K b : Nat} (l : Layout K b) : Finset (Fin (K+1)) := {l.slot 29,l.slot 30,l.slot 31}

def guardProgram {K b : Nat} (l : Layout K b) : (pairs : List (Fin b×Fin b)) → WordProgram K (GuardControl pairs.length)
  | [] => haltProgram K
  | pair::pairs => compareGuard (compareSlots l pair) .lt (guardProgram l pairs) (haltProgram K)

def guardAccepted : (n : Nat) → GuardControl n → Bool
  | 0,_ => true
  | _+1,.second _ (.inl q) => guardAccepted _ q
  | _+1,_ => false

def pairs (b : Nat) : List (Fin b×Fin b) :=
  (List.finRange (b-1)).map (fun i => (⟨i.val,by have hi := i.isLt; omega⟩,⟨i.val+1,by have hi := i.isLt; omega⟩))
def program {K b : Nat} (l : Layout K b) := guardProgram l (pairs b)
def accepted {K b : Nat} (l : Layout K b) (q : Control (program l)) := guardAccepted (pairs b).length q

def budget (count S : Nat) := count*(25*(S+1)+2)+1
def clock (b S : Nat) := (30*b+1)*(S+1)

theorem pair_distinct (b : Nat) : ∀ pair∈pairs b,pair.1≠pair.2 := by
  intro pair hp
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hp
  intro he
  have hv := congrArg Fin.val he
  dsimp only at hv
  omega

theorem pair_order_iff (b : Nat) (anchor : Fin b → Nat) :
    (∀ pair∈pairs b,anchor pair.1<anchor pair.2) ↔ StrictMono anchor := by
  constructor
  · intro adjacent
    have step (j : Nat) (hj : j+1<b) : anchor ⟨j,by omega⟩<anchor ⟨j+1,hj⟩ := by
      exact adjacent _ (List.mem_map.mpr ⟨⟨j,by omega⟩,List.mem_finRange _,rfl⟩)
    have interval : ∀ j : Nat,∀ hj : j<b,∀ i : Nat,∀ hi : i<j,
        anchor ⟨i,by omega⟩<anchor ⟨j,hj⟩ := by
      intro j
      induction j with
      | zero => intro hj i hi; omega
      | succ j ih =>
        intro hj i hi
        by_cases same : i=j
        · subst i; exact step j hj
        · exact lt_trans (ih (by omega) i (by omega)) (step j hj)
    intro i j hij
    exact interval j.val j.isLt i.val hij
  · intro ordered pair hp
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hp
    apply ordered
    change i.val < i.val + 1
    omega

end QuartetApprox.TreeWordGlobalGuard
