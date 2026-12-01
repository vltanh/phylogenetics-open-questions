module
public import Mathlib
@[expose] public section
namespace QuartetApprox

inductive Tree (α : Type*) where
  | tip (x : α)
  | fork (left right : Tree α)
  deriving DecidableEq

/-- Prune a subtree to its colored leaves in a query of arity three. -/
inductive Fragment where
  | empty | one (x : Fin 3) | pair (x y : Fin 3) | resolved (out : Fin 3) | invalid
  deriving DecidableEq

def combine : Fragment → Fragment → Fragment
  | .empty, y => y
  | x, .empty => x
  | .one x, .one y => .pair (min x y) (max x y)
  | .one x, .pair _ _ => .resolved x
  | .pair _ _, .one x => .resolved x
  | _, _ => .invalid

def summarize {α} (f : α → Fragment) : Tree α → Fragment
  | .tip x => f x
  | .fork a b => combine (summarize f a) (summarize f b)

def substitute {α β} (g : α → Tree β) : Tree α → Tree β
  | .tip x => g x
  | .fork a b => .fork (substitute g a) (substitute g b)

def pieces {α} (f : α → Fragment) : Tree α → List Fragment
  | .tip x => if f x = .empty then [] else [f x]
  | .fork a b => pieces f a ++ pieces f b

def reduce (xs : List Fragment) := xs.foldr combine .empty

/-- Explicit rooted restrictions on four named leaves. Each row stores the
outgroup of the three-subset omitting 0,1,2,3 respectively. Rows are grouped
in fives by their induced unrooted split. -/
def outTable : List (List Nat) :=
  [[1,0,0,0],[1,0,1,1],[1,0,3,2],[2,2,3,2],[3,3,3,2],[1,3,1,1],[2,0,0,0],[2,2,0,2],[2,3,0,1],[3,3,3,1],[1,2,1,1],[2,2,1,2],[3,0,0,0],[3,2,1,0],[3,3,3,0]]

def omitted (t : Fin 15) (j : Fin 4) : Nat := (outTable[t.val]!).getD j.val 4

def split (t : Fin 15) : Nat := t.val / 5

end QuartetApprox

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
  let isMatching := fun e => pairs.all (fun pair =>
    let q := (x::pair).mergeSort (·≤·)
    tag (graftAt e x B) q == data q)
  ((edgeNames B).find? isMatching).getD (clade B)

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

namespace QuartetApproxChallenge
open QuartetApprox

theorem quartet_witness (t u : Fin 15) (different : split t ≠ split u) :
    ∃ j : Fin 4, omitted t j ≠ omitted u j := by
  sorry

theorem cover_bound {A B} [DecidableEq A] [DecidableEq B]
    (left : Finset A) (right : Finset B) (members : B → Finset A) (d : ℕ)
    (cover : left ⊆ right.biUnion members) (deg : ∀ j∈right,(members j).card≤d) :
    left.card ≤ right.card*d := by
  sorry

theorem low_anchor {A} [DecidableEq A] (anchors : Finset A) (ne : anchors.Nonempty)
    (err : A → ℕ) (k : ℕ) (incidence : ∑ a∈anchors,err a = 4*k) :
    ∃ a∈anchors, anchors.card*err a≤4*k := by
  sorry

theorem transfer (n k e B f : ℚ) (hn : 4≤n) (hf : 1≤f)
    (anchor : n*e ≤ 4*k) (lifted : B≤k+(n-3)*(1+f)*e) :
    n*B ≤ (n+4*(n-3)*(1+f))*k := by
  sorry

theorem edge_interval (l p q r w : ℕ) (lp : l≤p) (pq : p≤q) (qr : q≤r)
    (left : p-l ≤ 2*w) (right : r-q ≤ 2*w) :
    ((Finset.Ico l r) \ (Finset.Ico p q)).card ≤ 4*w := by
  sorry

theorem pair_samples (b q : ℕ) (i j : Fin b) (diff : i≠j) (x y : Fin q) :
    (Finset.univ.filter (fun f : Fin b → Fin q => f i=x ∧ f j=y)).card =
      q^(b-2) := by
  sorry

theorem repair_sample {A} [DecidableEq A] (samples : Finset A) (ne : samples.Nonempty)
    (bad : A → ℕ) (k m b q : ℕ)
    (half : m≤2*b*q)
    (witnessed : q^2 * (∑ a∈samples,bad a) ≤ samples.card*3*k) :
    ∃ a∈samples, m^2*bad a≤12*b^2*k := by
  sorry

theorem substitution {α β} (f : β → Fragment) (g : α → QuartetApprox.Tree β) (t : QuartetApprox.Tree α) :
    summarize f (substitute g t) = summarize (summarize f ∘ g) t := by
  sorry

theorem edge_stability {α β} (a : QuartetApprox.Tree α) (b : QuartetApprox.Tree β) (f : α → Fragment) (g : β → Fragment)
    (same : (pieces f a).Perm (pieces g b)) (few : (pieces f a).length≤2) :
    summarize f a = summarize g b := by
  sorry

theorem chain_charge {A B} [DecidableEq A] [DecidableEq B]
    (nodes : Finset A) (errors : Finset B) (weight : B → ℕ) (cost : A → ℕ)
    (visits : B → Finset A) (d : ℕ)
    (per : ∀ v∈nodes, cost v ≤ ∑ t∈errors, if v∈visits t then weight t else 0)
    (depth : ∀ t∈errors,(visits t).card≤d) :
    ∑ v∈nodes,cost v ≤ d * ∑ t∈errors,weight t := by
  sorry

theorem local_sum {A} (edges : Finset A) (alg opt : A → ℕ) (fixed f : ℕ) (hf : 1≤f)
    (per : ∀ e∈edges, alg e ≤ f*opt e) :
    fixed + ∑ e∈edges,alg e ≤ f*(fixed+∑ e∈edges,opt e) := by
  sorry

theorem literal_factor (n : ℚ) (hn : 7≤n) :
    n+4*(n-3)*(1+(n-1)/6)≤n^2 := by
  sorry

theorem anchored_approx (f : Nat → ℚ) (hf : ∀ n,1≤f n) (rooted : polyApprox 3 f) :
    polyApprox 4 (fun n => if n<4 then 1 else
      1+4*((n:ℚ)-3)*(1+f (n-1))/n) := by
  sorry

theorem good_backbone (m b : Nat) (hb : 2≤b) (hm : 2*b≤ m) (t : QuartetApprox.Tree Nat)
    (valid : onLabels m t) (data : Profile) :
    ∃ A ⊆ Finset.range m, A.card=b ∧ ∃ B : QuartetApprox.Tree Nat,
      prune (fun x => decide (x∈A)) t=some B ∧
      (∀ e∈edgeNames B, ((Finset.range m \ A).filter (fun x => truePlace A x t=e)).card
        ≤ 4*((m+b-1)/b)) ∧
      m^2*((Finset.range m \ A).filter (fun x => predict data B x ≠ truePlace A x t)).card
        ≤ 12*b^2*score 3 m data t := by
  sorry

theorem weighted_decomposition (B : QuartetApprox.Tree Nat) (extra : Finset Nat) (loc : Nat → Finset Nat)
    (unique : (labels B).Nodup) (apart : Disjoint extra (clade B))
    (inEdges : ∀ x∈extra, loc x∈edgeNames B) (requests : List (Request Nat))
    (proper : ∀ r∈requests, [r.close₁,r.close₂,r.far].Nodup ∧
      ∀ x∈[r.close₁,r.close₂,r.far], x∈extra∪clade B) :
    ∃ (C : Nat) (objective : Finset Nat → List (Request (Option Nat))),
      ∀ U : Finset Nat → QuartetApprox.Tree (Option Nat),
      (∀ e∈edgeNames B,(labels (U e)).Perm
        (none::((extra.filter (fun x => loc x=e)).toList.map some))) →
      tripleLoss (install U B) requests =
        C + ((edgeNames B).map (fun e => tripleLoss (U e) (objective e))).sum := by
  sorry

theorem dense_rooted (ε : ℚ) (pos : 0<ε) :
    polyApprox 3 (fun m => max 1 (ε*m)) := by
  sorry

theorem quartet_linear (c : ℚ) (pos : 0<c) :
    polyApprox 4 (fun n => max 1 (c*n)) := by
  sorry

end QuartetApproxChallenge
