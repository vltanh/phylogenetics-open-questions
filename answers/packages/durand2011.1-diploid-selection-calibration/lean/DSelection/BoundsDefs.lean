module

public import DSelection.LinkedDefs

@[expose] public section
noncomputable section
namespace DSelection

def plusShare (c : PatternCounts) : ℝ := (c.1 : ℝ) / (c.1 + c.2 : ℝ)
def minusShare (c : PatternCounts) : ℝ := (c.2 : ℝ) / (c.1 + c.2 : ℝ)

def feasible (n : ℕ) (a b Z r : ℝ) : Prop :=
  0 < Z ∧ Z ≤ 1 ∧ 0 ≤ r ∧ r ≤ Z ∧ r ≤ a ∧ a ≤ n * r ∧
    Z - r ≤ b ∧ b ≤ n * (Z-r)

def panelMoments {S : Type*} [Fintype S] (n : ℕ) (a b Z r : ℝ)
    (p : S → ℝ) (C : S → PatternCounts) : Prop :=
  Law p ∧ (∀ x, (C x).1 + (C x).2 ≤ n) ∧ avg p (fun x => (C x).1) = a ∧
    avg p (fun x => (C x).2) = b ∧ avg p (observed ∘ C) = Z ∧ avg p (plusShare ∘ C) = r

def endpoints (n : ℕ) (i : Fin 5) : PatternCounts :=
  if i = 0 then (0,0) else if i = 1 then (1,0) else if i = 2 then (n,0)
  else if i = 3 then (0,1) else (0,n)

def endpointMass (n : ℕ) (a b Z r : ℝ) (i : Fin 5) : ℝ :=
  if i = 0 then 1-Z
  else if i = 1 then r - (a-r)/(n-1:ℝ)
  else if i = 2 then (a-r)/(n-1:ℝ)
  else if i = 3 then (Z-r) - (b-(Z-r))/(n-1:ℝ)
  else (b-(Z-r))/(n-1:ℝ)

end DSelection
