import Mathlib

/-! Concrete finite scaffold and probability-table definitions. -/

noncomputable section
open scoped BigOperators

namespace PooledQuartets

abbrev Pairing := Fin 3
abbrev Profile (g : ℕ) := Fin g → Pairing

inductive Vertex (b g : ℕ)
  | base (index : Fin b)
  | graft (block : Fin g)
  | cherry (block : Fin g) (side : Fin 2)
  | leaf (block : Fin g) (tip : Fin 4)
  deriving DecidableEq, Fintype

/-- The 0-side contains leaf 0 and the leaf with index pairing + 1. -/
def leafSide (pairing : Pairing) (tip : Fin 4) : Fin 2 :=
  if tip.val = 0 ∨ tip.val = pairing.val + 1 then 0 else 1

def sideLeaf (pairing : Pairing) (side slot : Fin 2) : Fin 4 :=
  match pairing.val, side.val, slot.val with
  | 0, 0, 0 => 0
  | 0, 0, _ => 1
  | 0, _, 0 => 2
  | 0, _, _ => 3
  | 1, 0, 0 => 0
  | 1, 0, _ => 2
  | 1, _, 0 => 1
  | 1, _, _ => 3
  | _, 0, 0 => 0
  | _, 0, _ => 3
  | _, _, 0 => 1
  | _, _, _ => 2

structure Scaffold (b g : ℕ) where
  root : Fin b
  baseParent : Fin b → Fin b
  root_fixed : baseParent root = root
  reaches_root : ∀ v, ∃ n : ℕ, (baseParent^[n]) v = root
  port : Fin g ↪ Fin b
  binary : ∀ v,
    (Finset.univ.filter (fun w => w ≠ root ∧ baseParent w = v)).card +
      (Finset.univ.filter (fun i => port i = v)).card ≤ 2

def parent {b g : ℕ} (S : Scaffold b g) (truth : Profile g) :
    Vertex b g → Vertex b g
  | .base i => .base (S.baseParent i)
  | .graft i => .base (S.port i)
  | .cherry i _ => .graft i
  | .leaf i j => .cherry i (leafSide (truth i) j)

def IsTaxon {b g : ℕ} (S : Scaffold b g) : Vertex b g → Prop
  | .leaf _ _ => True
  | .base v => (∀ w, w ≠ S.root → S.baseParent w ≠ v) ∧ ∀ i, S.port i ≠ v
  | _ => False

structure MarkovLaw {b g : ℕ} (S : Scaffold b g) (r : ℕ) where
  prior : Fin r → ℝ
  prior_pos : ∀ s, 0 < prior s
  prior_total : (∑ s, prior s) = 1
  transition : Vertex b g → Matrix (Fin r) (Fin r) ℝ
  transition_pos : ∀ v, v ≠ .base S.root → ∀ s t, 0 < transition v s t
  transition_total : ∀ v, v ≠ .base S.root → ∀ s, (∑ t, transition v s t) = 1
  transition_nonsingular : ∀ v, v ≠ .base S.root → (transition v).det ≠ 0

def stateWeight {b g r : ℕ} {S : Scaffold b g} (M : MarkovLaw S r)
    (truth : Profile g) (a : Vertex b g → Fin r) : ℝ :=
  M.prior (a (.base S.root)) *
    ∏ v, if v = .base S.root then 1 else M.transition v (a (parent S truth v)) (a v)

def colorCost {b g : ℕ} (S : Scaffold b g) (truth : Profile g)
    (color : Vertex b g → Bool) : ℕ :=
  (Finset.univ.filter (fun v => v ≠ .base S.root ∧
    color v ≠ color (parent S truth v))).card

def ExtendsColors {b g : ℕ} (labels : Vertex b g → Option Bool)
    (color : Vertex b g → Bool) : Prop :=
  ∀ v c, labels v = some c → color v = c

def IsScore {b g : ℕ} (S : Scaffold b g) (truth : Profile g)
    (labels : Vertex b g → Option Bool) (n : ℕ) : Prop :=
  (∃ color, ExtendsColors labels color ∧ colorCost S truth color = n) ∧
    ∀ color, ExtendsColors labels color → n ≤ colorCost S truth color

def pooledTaxon {b g j : ℕ} (pool : Fin j ↪ Fin g) (proposal : Profile j)
    (side : Fin 2) (slot : Fin j × Fin 2) : Vertex b g :=
  .leaf (pool slot.1) (sideLeaf (proposal slot.1) side slot.2)

def pooledLabels {b g j : ℕ} (pool : Fin j ↪ Fin g)
    (proposal : Profile j) : Vertex b g → Option Bool := by
  classical
  exact fun v =>
    if ∃ slot, pooledTaxon pool proposal 0 slot = v then some false
    else if ∃ slot, pooledTaxon pool proposal 1 slot = v then some true
    else none

def poolErrors {g j : ℕ} (pool : Fin j ↪ Fin g)
    (truth : Profile g) (proposal : Profile j) : ℕ :=
  (Finset.univ.filter (fun i => truth (pool i) ≠ proposal i)).card

def fullFlattening {b g r j : ℕ} {S : Scaffold b g}
    (M : MarkovLaw S r) (truth : Profile g) (pool : Fin j ↪ Fin g)
    (proposal : Profile j) :
    Matrix ((Fin j × Fin 2) → Fin r) ((Fin j × Fin 2) → Fin r) ℝ := by
  classical
  exact fun row col => ∑ a : Vertex b g → Fin r,
    if (∀ i, a (pooledTaxon pool proposal 0 i) = row i) ∧
       (∀ i, a (pooledTaxon pool proposal 1 i) = col i) then stateWeight M truth a else 0

abbrev Feature (j r : ℕ) := Option ((Fin j × Fin 2) × Fin (r-1))

def featureValue {b g r j : ℕ} (pool : Fin j ↪ Fin g) (proposal : Profile j)
    (side : Fin 2) (a : Vertex b g → Fin r) : Feature j r → ℝ
  | none => 1
  | some (slot, state) =>
    if (a (pooledTaxon pool proposal side slot)).val = state.val then 1 else 0

def compactMatrix {b g r j : ℕ} {S : Scaffold b g}
    (M : MarkovLaw S r) (truth : Profile g) (pool : Fin j ↪ Fin g) (proposal : Profile j) :
    Matrix (Feature j r) (Feature j r) ℝ :=
  fun row col => ∑ a : Vertex b g → Fin r, stateWeight M truth a *
    featureValue pool proposal 0 a row * featureValue pool proposal 1 a col

structure MarginalQuery {b g : ℕ} (S : Scaffold b g) where
  color : Vertex b g → Option Bool
  taxa_only : ∀ v, color v ≠ none → IsTaxon S v
  has_false : ∃ v, color v = some false
  has_true : ∃ v, color v = some true

def splitBit {b g : ℕ} {S : Scaffold b g} (truth : Profile g)
    (query : MarginalQuery S) : Bool := by
  classical
  exact if IsScore S truth query.color 1 then true else false

inductive Decision (Q O : Type)
  | answer (output : O)
  | ask (query : Q) (falseCase trueCase : Decision Q O)

def Decision.run {Q O : Type} (reply : Q → Bool) : Decision Q O → O × ℕ
  | .answer result => (result, 0)
  | .ask query no yes =>
    let result := if reply query then Decision.run reply yes else Decision.run reply no
    (result.1, result.2 + 1)

abbrev Trial (g : ℕ) := List (Fin g × Pairing)
abbrev RankOracle (g : ℕ) := Trial g → ℕ

def errors {g : ℕ} (truth : Profile g) (trial : Trial g) : ℕ :=
  trial.countP (fun proposal => truth proposal.1 != proposal.2)

def exactRank {g : ℕ} (r : ℕ) (truth : Profile g) (trial : Trial g) : ℕ :=
  1 + (r-1) * (trial.length + errors truth trial)

def pilotTrials {g : ℕ} (pilot : Profile g) (blocks : List (Fin g)) : Trial g :=
  blocks.map (fun i => (i, pilot i))

def countFromRank {g : ℕ} (r : ℕ) (oracle : RankOracle g) (trial : Trial g) : Option ℕ :=
  let k := oracle trial - 1
  let score := k / (r-1)
  if oracle trial > 0 ∧ k % (r-1) = 0 ∧ trial.length ≤ score ∧
      score ≤ 2 * trial.length then some (score - trial.length) else none

def locate {g : ℕ} (r : ℕ) (pilot : Profile g) (oracle : RankOracle g) :
    ℕ → List (Fin g) → ℕ → Option (List (Fin g) × ℕ)
  | 0, _, _ => none
  | fuel + 1, blocks, wrong => do
    if wrong = 0 then return ([], 0)
    if wrong = blocks.length then return (blocks, 0)
    let first := blocks.take (blocks.length / 2)
    let second := blocks.drop (blocks.length / 2)
    let firstWrong ← countFromRank r oracle (pilotTrials pilot first)
    if firstWrong > wrong ∨ wrong - firstWrong > second.length then
      none
    else
      let (left, leftCalls) ← locate r pilot oracle fuel first firstWrong
      let (right, rightCalls) ← locate r pilot oracle fuel second (wrong - firstWrong)
      return (left ++ right, 1 + leftCalls + rightCalls)

def firstAlternative (p : Pairing) : Pairing := if p = 0 then 1 else 0
def secondAlternative (p : Pairing) : Pairing := if p = 2 then 1 else 2

def refine {g : ℕ} (r : ℕ) (pilot : Profile g) (oracle : RankOracle g)
    (state : Profile g × ℕ) (block : Fin g) : Option (Profile g × ℕ) := do
  let tested := firstAlternative (pilot block)
  let wrong ← countFromRank r oracle [(block, tested)]
  let corrected := if wrong = 0 then tested else secondAlternative (pilot block)
  return (Function.update state.1 block corrected, state.2 + 1)

def decode {g : ℕ} (r : ℕ) (pilot : Profile g)
    (oracle : RankOracle g) : Option (Profile g × ℕ) := do
  let blocks := List.ofFn (fun i : Fin g => i)
  let total ← countFromRank r oracle (pilotTrials pilot blocks)
  let (bad, queries) ← locate r pilot oracle (g+1) blocks total
  bad.foldlM (refine r pilot oracle) (pilot, queries + 1)

def ceilLogTwo (g : ℕ) : ℕ :=
  if g ≤ 1 then 0 else (g-1).log2 + 1

def aboveThreshold {d : ℕ} (spectrum : Fin d → ℝ) (threshold : ℝ) : ℕ := by
  classical
  exact (Finset.univ.filter (fun i => threshold < spectrum i)).card

end PooledQuartets
