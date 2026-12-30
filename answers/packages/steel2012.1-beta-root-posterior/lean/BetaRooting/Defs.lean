import Mathlib

noncomputable section

namespace BetaRooting

/-- Labels are preserved by every root move. Planar order is only an encoding. -/
inductive Tree (α : Type) where
  | leaf : α → Tree α
  | fork : Tree α → Tree α → Tree α
  deriving DecidableEq, Repr

namespace Tree

def leaves {α : Type} : Tree α → ℕ
  | leaf _ => 1
  | fork l r => l.leaves + r.leaves

/-- Likelihood of one labelled rooted tree for a Gibbs splitting rule. -/
def mass {α : Type} (w z : ℕ → ℝ) : Tree α → ℝ
  | leaf _ => 1
  | fork l r => w l.leaves * w r.leaves / z (l.leaves + r.leaves) *
      mass w z l * mass w z r

/-- The root-dependent part of the Gibbs likelihood. -/
def score {α : Type} (psi : ℕ → ℝ) : Tree α → ℝ
  | leaf _ => 1
  | fork l r => psi (l.leaves + r.leaves) * score psi l * score psi r

/-- The edge adjacent to `side` and all edges below it, once each.
This preserves distinct edge positions even when rooted shapes coincide. -/
def branchRootings {α : Type} : Tree α → Tree α → List (Tree α)
  | leaf a, other => [fork (leaf a) other]
  | fork l r, other =>
      [fork (fork l r) other] ++
      branchRootings l (fork r other) ++ branchRootings r (fork l other)

/-- All edges after suppressing the original degree-two root. -/
def allRootings {α : Type} (l r : Tree α) : List (Tree α) :=
  branchRootings l r ++ (branchRootings r l).tail

/-- Carry a relative score while traversing the same edge positions. -/
def branchScores {α : Type} (psi : ℕ → ℝ) : Tree α → Tree α → ℝ → List ℝ
  | leaf _, _, current => [current]
  | fork l r, other, current =>
      [current] ++
      branchScores psi l (fork r other)
        (current * psi (r.leaves + other.leaves) / psi (l.leaves + r.leaves)) ++
      branchScores psi r (fork l other)
        (current * psi (l.leaves + other.leaves) / psi (l.leaves + r.leaves))

def allScores {α : Type} (psi : ℕ → ℝ) (l r : Tree α) : List ℝ :=
  branchScores psi l r 1 ++ (branchScores psi r l 1).tail

/-- Being rooted on a pendant edge is a literal constructor property. -/
def Pendant {α : Type} : Tree α → Prop
  | leaf _ => False
  | fork (leaf _) _ => True
  | fork _ (leaf _) => True
  | _ => False

end Tree

/-- `psiIndex b k = psi_(k+2)` for `b = beta+2>0`.
The recurrence follows from the normalized beta-splitting weights. -/
def psiIndex (b : ℝ) : ℕ → ℝ
  | 0 => b
  | k + 1 => (b + k + 1) * psiIndex b k / (2 * b + k + psiIndex b k)

def psi (b : ℝ) (n : ℕ) : ℝ :=
  if n < 2 then 1 else psiIndex b (n - 2)

/-- Rising factorial, with no gamma-function singularities. -/
def rising (b : ℝ) : ℕ → ℝ
  | 0 => 1
  | k + 1 => rising b k * (b + k)

/-- Rising factorial weight, w_n = (b)_(n-1); n=0 is unused. -/
def weight (b : ℝ) (n : ℕ) : ℝ := rising b (n - 1)

/-- The normalizer at size k+2. -/
def normalizerIndex (b : ℝ) (k : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (k + 1),
    ((k + 1).choose i : ℝ) * rising b i * rising b (k - i)

/-- A zero endpoint makes Pascal convolution uniform. -/
def truncated (b : ℝ) (i j : ℕ) : ℝ :=
  if j = 0 then 0 else rising b i * rising b (j - 1)

/-- Unordered, labelled root-split normalizer. -/
def normalizer (b : ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (n - 1),
    ((n - 1).choose k : ℝ) * weight b (k + 1) * weight b (n - k - 1)

/-- Probability of a particular unordered labelled split. -/
def split (b : ℝ) (i j : ℕ) : ℝ :=
  weight b i * weight b j / normalizer b (i + j)

/-- Scalar transition used when moving a root through one degree-three vertex. -/
def step (b : ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  (b + k + 1) * x / (2 * b + k + x)

/-- Posterior for an arbitrary finite list of actual candidate-edge likelihoods. -/
def posterior {ι : Type*} [Fintype ι] (s : ι → ℝ) (i : ι) : ℝ :=
  s i / ∑ j, s j

/-- A randomized decision rule; deterministic MAP is its special case. -/
def success {ι : Type*} [Fintype ι] (s choice : ι → ℝ) : ℝ :=
  ∑ i, choice i * posterior s i

end BetaRooting
