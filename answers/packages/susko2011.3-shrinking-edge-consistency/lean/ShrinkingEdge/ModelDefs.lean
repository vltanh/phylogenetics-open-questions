import ShrinkingEdge.Defs

namespace ShrinkingEdge
open scoped BigOperators
noncomputable section

-- BEGIN SHARED MODEL DEFINITIONS
abbrev Pattern (r : ℕ) := Fin r × Fin r × Fin r × Fin r

/-- Symmetric equal-input transition with retention `a`. -/
def kernel (r : ℕ) (a : ℝ) (i j : Fin r) : ℝ :=
  (if i = j then a else 0) + (1 - a) / r

def tensor4 {α : Type*} (f₀ f₁ f₂ f₃ : α → ℝ) (x : α × α × α × α) : ℝ :=
  f₀ x.1 * f₁ x.2.1 * f₂ x.2.2.1 * f₃ x.2.2.2

/-- Actual joint law of the two internal states. -/
def hiddenLaw (r : ℕ) (y : ℝ) (h : Fin r × Fin r) : ℝ :=
  (r : ℝ)⁻¹ * kernel r y h.1 h.2

/-- Hidden-state sum on the five-edge quartet `01|23`; edge order is a,b,y,c,d. -/
def quartetLaw (r : ℕ) (a b y c d : ℝ) (x : Pattern r) : ℝ :=
  ∑ h : Fin r × Fin r, hiddenLaw r y h *
    tensor4 (kernel r a h.1) (kernel r b h.1)
      (kernel r c h.2) (kernel r d h.2) x

def ValidEdges (a b y c d : ℝ) : Prop :=
  a ∈ Set.Icc (0 : ℝ) 1 ∧ b ∈ Set.Icc (0 : ℝ) 1 ∧
  y ∈ Set.Icc (0 : ℝ) 1 ∧ c ∈ Set.Icc (0 : ℝ) 1 ∧ d ∈ Set.Icc (0 : ℝ) 1

def leaf {r : ℕ} (x : Pattern r) (i : Fin 4) : Fin r :=
  ![x.1, x.2.1, x.2.2.1, x.2.2.2] i

def corr (r : ℕ) (p : Pattern r → ℝ) (i j : Fin 4) : ℝ :=
  ((r : ℝ) * (∑ x, if leaf x i = leaf x j then p x else 0) - 1) / (r - 1 : ℝ)

def swap12 (r : ℕ) : Pattern r ≃ Pattern r where
  toFun x := (x.1, x.2.2.1, x.2.1, x.2.2.2)
  invFun x := (x.1, x.2.2.1, x.2.1, x.2.2.2)
  left_inv x := by rcases x with ⟨a,b,c,d⟩; rfl
  right_inv x := by rcases x with ⟨a,b,c,d⟩; rfl

def swap13 (r : ℕ) : Pattern r ≃ Pattern r where
  toFun x := (x.1, x.2.2.2, x.2.2.1, x.2.1)
  invFun x := (x.1, x.2.2.2, x.2.2.1, x.2.1)
  left_inv x := by rcases x with ⟨a,b,c,d⟩; rfl
  right_inv x := by rcases x with ⟨a,b,c,d⟩; rfl

/-- Topology index 0,1,2 denotes 01|23, 02|13, 03|12. Pendant parameters retain
their leaf labels under each permutation. All five fitted parameters are free. -/
def topologyLaw (r : ℕ) (τ : Fin 3) (a b y c d : ℝ) : Pattern r → ℝ :=
  if τ = 0 then quartetLaw r a b y c d
  else if τ = 1 then fun x => quartetLaw r a c y b d (swap12 r x)
  else fun x => quartetLaw r a d y c b (swap13 r x)

def gap2 (r : ℕ) (p : Pattern r → ℝ) : ℝ :=
  corr r p 0 1 * corr r p 2 3 - corr r p 0 3 * corr r p 1 2

def gap3 (r : ℕ) (p : Pattern r → ℝ) : ℝ :=
  corr r p 0 1 * corr r p 2 3 - corr r p 0 2 * corr r p 1 3
-- END SHARED MODEL DEFINITIONS

end
end ShrinkingEdge
