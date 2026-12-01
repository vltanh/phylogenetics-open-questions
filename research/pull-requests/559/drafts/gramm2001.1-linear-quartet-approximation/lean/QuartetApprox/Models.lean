module
public import QuartetApprox.Defs
@[expose] public section
namespace QuartetApprox

def labels {α} : Tree α → List α
  | .tip x => [x]
  | .fork a b => labels a ++ labels b

def choose : Nat → List Nat → List (List Nat)
  | 0, _ => [[]]
  | _+1, [] => []
  | k+1, x::xs => (choose k xs).map (x::·) ++ choose (k+1) xs

def rootTag (t : Tree Nat) (a b c : Nat) : Fin 3 :=
  match summarize (fun x => if x=a then .one 0 else if x=b then .one 1 else
      if x=c then .one 2 else .empty) t with
  | .resolved i => i
  | _ => 0

/-- 0 denotes ab|cd, 1 denotes ac|bd, and 2 denotes ad|bc. -/
def quartetTag (t : Tree Nat) (a b c d : Nat) : Fin 3 :=
  let cherry x y z w := rootTag t x y z == 2 && rootTag t x y w == 2
  if cherry a b c d || cherry c d a b then 0
  else if cherry a c b d || cherry b d a c then 1 else 2

def tag (t : Tree Nat) : List Nat → Fin 3
  | [a,b,c] => rootTag t a b c
  | [a,b,c,d] => quartetTag t a b c d
  | _ => 0

abbrev Profile := List Nat → Fin 3

def score (arity n : Nat) (data : Profile) (t : Tree Nat) :=
  ((choose arity (List.range n)).filter (fun q => tag t q != data q)).length

def onLabels (n : Nat) (t : Tree Nat) := (labels t).Perm (List.range n)

def inputCode (arity n : Nat) (data : Profile) : List Bool :=
  List.replicate n true ++ [false] ++ (choose arity (List.range n)).flatMap
    (fun q => [decide (data q = 1),decide (data q = 2)])

def outputCode : Tree Nat → List Bool
  | .tip x => true :: (List.replicate x true ++ [false])
  | .fork a b => false :: (outputCode a ++ outputCode b)

inductive Symbol where | blank | bit (x : Bool)
  deriving DecidableEq
structure Machine where
  states : Nat
  transition : Fin (states+1) → Symbol → Option (Fin (states+1) × Symbol × Bool)

structure Config (M : Machine) where
  state : Fin (M.states+1)
  left : List Symbol
  here : Symbol
  right : List Symbol

def bits : List Symbol → List Bool
  | [] | .blank::_ => []
  | .bit b::s => b::bits s

def run (M : Machine) : Nat → Config M → Option (List Bool)
  | 0, _ => none
  | fuel+1, c =>
    match M.transition c.state c.here with
    | none => some (bits (c.here::c.right))
    | some (next,written,true) =>
      run M fuel ⟨next,written::c.left,c.right.headD .blank,c.right.tail⟩
    | some (next,written,false) =>
      run M fuel ⟨next,c.left.tail,c.left.headD .blank,written::c.right⟩

def executes (M : Machine) (input output : List Bool) (steps : Nat) : Prop :=
  let tape := input.map Symbol.bit
  run M steps ⟨0,[],tape.headD .blank,tape.tail⟩ = some output

/-- Uniform deterministic polynomial time measured on the explicit finite input.
Only nonempty leaf sets are requested, since a binary tree has at least one leaf. -/
def polyApprox (arity : Nat) (factor : Nat → ℚ) : Prop :=
  ∃ (M : Machine) (C d : Nat), ∀ (n : Nat), 0 < n → ∀ data : Profile,
    ∃ t : Tree Nat, onLabels n t ∧
      executes M (inputCode arity n data) (outputCode t) (C*((inputCode arity n data).length+1)^d) ∧
      ∀ u : Tree Nat, onLabels n u → (score arity n data t : ℚ) ≤ factor n * score arity n data u

def prune {α} (keep : α → Bool) : Tree α → Option (Tree α)
  | .tip x => if keep x then some (.tip x) else none
  | .fork a b => match prune keep a,prune keep b with
    | some l,some r => some (.fork l r)
    | some l,none => some l
    | none,r => r

def clade (t : Tree Nat) : Finset Nat := (labels t).toFinset

def edgeNames : Tree Nat → List (Finset Nat)
  | .tip x => [{x}]
  | .fork a b => clade (.fork a b)::(edgeNames a++edgeNames b)

def truePlace (A : Finset Nat) (x : Nat) : Tree Nat → Finset Nat
  | .tip y => A ∩ {y}
  | .fork a b =>
    if x∈clade a ∧ (A∩clade a).Nonempty then truePlace A x a
    else if x∈clade b ∧ (A∩clade b).Nonempty then truePlace A x b
    else A∩clade (.fork a b)

def graftAt (e : Finset Nat) (x : Nat) : Tree Nat → Tree Nat
  | .tip y => if e={y} then .fork (.tip x) (.tip y) else .tip y
  | .fork a b => if e=clade (.fork a b) then .fork (.tip x) (.fork a b)
    else .fork (graftAt e x a) (graftAt e x b)

def predict (data : Profile) (B : Tree Nat) (x : Nat) : Finset Nat :=
  let pairs := choose 2 ((clade B).sort (·≤·))
  let matches := fun e => pairs.all (fun pair =>
    let q := (x::pair).mergeSort (·≤·)
    tag (graftAt e x B) q == data q)
  ((edgeNames B).find? matches).getD (clade B)

def install (localTrees : Finset Nat → Tree (Option Nat)) : Tree Nat → Tree Nat
  | .tip y => substitute (fun x => .tip (x.getD y)) (localTrees {y})
  | .fork a b =>
    let below := Tree.fork (install localTrees a) (install localTrees b)
    substitute (fun x => match x with | none => below | some y => .tip y)
      (localTrees (clade (.fork a b)))

structure Request (α : Type*) where
  close₁ : α
  close₂ : α
  far : α
  weight : Nat

def tripleLoss {α} [DecidableEq α] (t : Tree α) (requests : List (Request α)) : Nat :=
  (requests.map (fun r =>
    if summarize (fun x => if x=r.close₁ then .one 0 else if x=r.close₂ then .one 1 else
        if x=r.far then .one 2 else .empty) t = .resolved 2 then 0 else r.weight)).sum

end QuartetApprox
