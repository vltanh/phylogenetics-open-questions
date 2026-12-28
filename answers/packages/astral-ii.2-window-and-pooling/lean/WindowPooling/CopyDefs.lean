module
public import WindowPooling.PackDefs

@[expose] public section
namespace WindowPooling
open Finset

noncomputable def response (r : ℝ) (g k : Vote) : ℝ :=
  if k = g then (1+2*r)/3 else (1-r)/3

noncomputable def bothCall (r z : ℝ) (g h k : Vote) : ℝ :=
  if g = h then response r g k else if k = g ∨ k = h then (1-z)/2 else z

noncomputable def labels (θ ρ : ℝ) (g h : Vote) : ℝ :=
  (1-ρ) * response θ 0 g * response θ 0 h +
    (if h = g then ρ * response θ 0 g else 0)

noncomputable def separateLaw (θ ρ r : ℝ) (i j : Vote) : ℝ :=
  ∑ g, ∑ h, labels θ ρ g h * response r g i * response r h j

noncomputable def poolLaw (θ ρ r z : ℝ) (i : Vote) : ℝ :=
  ∑ g, ∑ h, labels θ ρ g h * bothCall r z g h i

noncomputable def copySlope (ρ r z : ℝ) : ℝ :=
  (1-ρ) * ((2*r+1)/3 - z) + ρ*r

noncomputable def advantage (ρ a b c : ℝ) : ℝ :=
  ((1-ρ)*b+ρ*c)^2 * (1+ρ*a^2) - 2*a^2

noncomputable def referenceAdvantage (L : ℕ) (ρ : ℝ) : ℝ :=
  advantage ρ (gamma L) (poolSlope L) (gamma (2*L))

end WindowPooling
