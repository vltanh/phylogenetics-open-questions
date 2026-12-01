import PPMSubset.CyclicDefs

open scoped BigOperators
namespace PPMSubset.Profile
noncomputable section

local instance (P : Prop) : Decidable P := Classical.propDecidable P

variable {α β γ σ : Type*} [Fintype α] [Fintype β] [Fintype γ]
  [DecidableEq α] [DecidableEq β] [DecidableEq γ]

def RootedMap (p : α → Option α) : Prop :=
  ∀ x, Cyclic.Reaches p (some x)

def LocalSC (f : Option α → σ → ℚ) (p : α → Option α) : Prop :=
  ∀ v s, (∑ x, if p x = v then f (some x) s else 0) ≤ f v s

def Feasible (f : Option α → σ → ℚ) (p : α → Option α) : Prop :=
  RootedMap p ∧ LocalSC f p

abbrev Trees (f : Option α → σ → ℚ) :=
  {p : α → Option α // Feasible f p}

/-- A genuine finite directed chain: every vertex reaches the sink and no
vertex, including the sink, has two children. -/
abbrev Chains (α : Type*) [Fintype α] :=
  {p : α → Option α // RootedMap p ∧ Function.Injective p}

def terminal (p : α → Option α) : Option α :=
  Classical.epsilon (fun v => ∀ x, p x ≠ v)

def Roots (p : β → Option β) : Finset β :=
  Finset.univ.filter (fun b => p b = none)

/-- The sink may have several children; each ordinary vertex has at most one.
Root reachability excludes directed cycles, so the components are paths. -/
def BundleShape (p : β → Option β) : Prop :=
  RootedMap p ∧ ∀ b c d, p b = some d → p c = some d → b = c

def RootCapacity (u v : σ → ℚ) (p : β → Option β) : Prop :=
  ∀ s, (∑ b ∈ Roots p, v s) ≤ u s

abbrev Bundles (u v : σ → ℚ) :=
  {p : β → Option β // BundleShape p ∧ RootCapacity u v p}

def embedTop : Option α → Option (α ⊕ β)
  | none => none
  | some a => some (.inl a)

def topProj : Option (α ⊕ β) → Option α
  | none => none
  | some (.inl a) => some a
  | some (.inr _) => none

def bottomProj : Option (α ⊕ β) → Option β
  | none => none
  | some (.inl _) => none
  | some (.inr b) => some b

def topPart (p : α ⊕ β → Option (α ⊕ β)) (a : α) : Option α :=
  topProj (p (.inl a))

def bottomPart (p : α ⊕ β → Option (α ⊕ β)) (b : β) : Option β :=
  bottomProj (p (.inr b))

def assemble (f : α → Option α) (g : β → Option β) : α ⊕ β → Option (α ⊕ β)
  | .inl a => embedTop (f a)
  | .inr b => match g b with
    | none => embedTop (terminal f)
    | some c => some (.inr c)

def twoFreq (u v : σ → ℚ) : Option (α ⊕ β) → σ → ℚ
  | none => u
  | some (.inl _) => u
  | some (.inr _) => v

/-- The hypotheses distinguish positive profiles, with u dominating v. -/
structure TwoProfiles (u v : σ → ℚ) : Prop where
  lower_nonnegative : ∀ s, 0 ≤ v s
  dominates : ∀ s, v s ≤ u s
  lower_positive : ∃ s, 0 < v s
  distinct : ∃ s, v s < u s

def zeroExtension (f : Option α → σ → ℚ) : Option (α ⊕ β) → σ → ℚ
  | none => f none
  | some (.inl a) => f (some a)
  | some (.inr _) => fun _ => 0

/-- Actual zero-vertex parents retain the identity of every positive endpoint.
Collapsing the positive core to one sink must produce root-reaching paths. -/
abbrev ZeroForests (α β : Type*) :=
  {g : β → Option (α ⊕ β) // RootedMap (fun b => bottomProj (g b))}

def joinZero (f : α → Option α) (g : β → Option (α ⊕ β)) :
    α ⊕ β → Option (α ⊕ β)
  | .inl a => embedTop (f a)
  | .inr b => g b

end
end PPMSubset.Profile
