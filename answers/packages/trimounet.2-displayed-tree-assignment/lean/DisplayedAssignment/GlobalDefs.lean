module

public import DisplayedAssignment.Defs

open scoped Classical Topology

@[expose] public noncomputable section

namespace DisplayedAssignment

open Finset Filter Matrix

def locusFit {I D : Type} {H : D → Type} [∀ d, Fintype (H d)]
    [∀ d, Nonempty (H d)] (fit : I → (d : D) → H d → ℝ) (i : I) (d : D) : ℝ :=
  univ.sup' univ_nonempty (fit i d)

def orientationFit {I D : Type} [Fintype I] {H : D → Type}
    [∀ d, Fintype (H d)] [∀ d, Nonempty (H d)]
    (fit : I → (d : D) → H d → ℝ) (d : D) : ℝ :=
  ∑ i, locusFit fit i d

def GlobalBest {I D : Type} [Fintype I] {H : D → Type}
    (fit : I → (d : D) → H d → ℝ) (d : D) (s : I → H d) : Prop :=
  ∀ e (t : I → H e), ∑ i, fit i e (t i) ≤ ∑ i, fit i d (s i)

def alignment {I F U : Type} [Fintype I] [Fintype F] [Fintype U]
    (allowed : I → U → Prop) (weight : U → F → ℝ) : ℝ :=
  ∏ i, ∑ u, if allowed i u then ∏ f, weight u f else 0

def gridRow {A : Type} [Fintype A] (m : ℕ) (q : A → ℝ) : Prop :=
  ∃ n : A → ℕ, (∑ a, n a) = m ∧ (∀ a, 0 < n a) ∧ ∀ a, q a = n a / (m : ℝ)

end DisplayedAssignment
