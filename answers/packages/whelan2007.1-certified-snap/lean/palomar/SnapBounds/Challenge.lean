import Mathlib

/-! Draft targets for exact larger-radius SNAP optimization. -/

noncomputable section

namespace SnapBounds

-- BEGIN SHARED DEFINITIONS

abbrev Rows (S X : Type*) := S → X → ℝ

def Dominated {S X : Type*} (v w : Rows S X) : Prop :=
  ∀ s x, v s x ≤ w s x

def Nonnegative {S X : Type*} (v : Rows S X) : Prop :=
  ∀ s x, 0 ≤ v s x

def Covers {S X : Type*} (retained full : Set (Rows S X)) : Prop :=
  retained ⊆ full ∧ ∀ v ∈ full, ∃ w ∈ retained, Dominated v w

def propagate {S X : Type*} [Fintype X] (kernel : X → X → ℝ) (v : Rows S X) :
    Rows S X := fun s x => ∑ y, kernel x y * v s y

def turn {S X : Type*} (a b : Rows S X) : Rows S X :=
  fun s x => a s x * b s x

def blockValue {S X : Type*} [Fintype X] (sites : Finset S) (root : X → ℝ) (v : Rows S X) :
    ℝ := ∏ s ∈ sites, ∑ x, root x * v s x

def joins {S X : Type*} (left right : Set (Rows S X)) : Set (Rows S X) :=
  {v | ∃ a ∈ left, ∃ b ∈ right, v = turn a b}

def propagated {S X : Type*} [Fintype X]
    (kernels : Set (X → X → ℝ)) (inputs : Set (Rows S X)) : Set (Rows S X) :=
  {v | ∃ k ∈ kernels, ∃ b ∈ inputs, v = propagate k b}

def siteLikelihood {S Θ : Type*} (sites : Finset S) (ell : S → Θ → ℝ) (theta : Θ) : ℝ :=
  ∏ s ∈ sites, ell s theta

def expectation {Ω : Type*} [Fintype Ω] (mass random : Ω → ℝ) : ℝ :=
  ∑ x, mass x * random x

def indicator {Ω : Type*} (event : Ω → Prop) (x : Ω) : ℝ :=
  by
    classical
    exact if event x then 1 else 0

def fullSuccess {Ω I : Type*} [Fintype Ω] [Fintype I]
    (mass : Ω → ℝ) (fails : I → Ω → Prop) : ℝ :=
  expectation mass (indicator (fun x => ∀ i, ¬ fails i x))

def pairMass {Ω I : Type*} [Fintype Ω]
    (mass : Ω → ℝ) (fails : I → Ω → Prop) (i j : I) : ℝ :=
  expectation mass (indicator (fun x => fails i x ∧ fails j x))

def cappedMoment {I : Type*} [Fintype I] (w : I → ℝ) (cap : I → I → ℝ) : ℝ :=
  ∑ i, ∑ j, w i * w j * cap i j

/-- A core is rooted next to the designated port 0, which is implicit. -/
inductive Core where
  | tip (label : ℕ)
  | branch (left right : Core)
  deriving DecidableEq

def arms : Core → List ℕ
  | .tip i => [i]
  | .branch a b => arms a ++ arms b

def stems : Core → List (List ℕ)
  | .tip _ => []
  | .branch a b => arms (.branch a b) :: (stems a ++ stems b)

def OddResolvingEdges (marked : Finset ℕ) (tree : Core) : ℕ :=
  (((stems tree).drop 1).filter fun edge =>
    decide ((edge.toFinset ∩ marked).card % 2 = 1)).length

def HasPorts (d : ℕ) (tree : Core) : Prop :=
  (0 :: arms tree).Nodup ∧ (0 :: arms tree).toFinset = Finset.range d

def MaximumOdd (d r : ℕ) : ℕ :=
  if r = 0 then 0 else d - 2 - r / 2

def LocalOptimum {Θ : Type*} (score : Θ → ℝ) (neighbors : Θ → Set Θ) (θ : Θ) : Prop :=
  ∀ other ∈ neighbors θ, score other ≤ score θ

-- END SHARED DEFINITIONS

end SnapBounds
