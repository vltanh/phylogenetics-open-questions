module

public import FixedTierMixing.ProductDefs

set_option autoImplicit false

@[expose] public section

namespace FixedTierMixing

open Finset
open scoped Classical

variable {V : Type*}

/-- Each point outside T has many allowed successors in T, with a bounded ratio
of incoming to outgoing multiplicities. The successive sets need not be nested. -/
def StepCover (N : V → Finset V) (R : ℕ) (S T : Finset V) : Prop :=
  ∃ k : ℕ, 1 ≤ k ∧ ∃ a : V → Finset V,
    (∀ x ∈ S \ T, k ≤ (a x).card ∧ a x ⊆ N x ∧ a x ⊆ T) ∧
    ∀ y ∈ T, ((S \ T).filter fun x => y ∈ a x).card ≤ R*k

inductive Layers (N : V → Finset V) (R : ℕ) : ℕ → Finset V → Finset V → Prop
  | done {S T} (sub : S ⊆ T) : Layers N R 0 S T
  | step {l S T U} (next : StepCover N R S T) (rest : Layers N R l T U) :
      Layers N R (l+1) S U

/-- Growth coordinates and pendant slots. Each topology has at most M descriptions. -/
def Display3 {m : ℕ} {A : Fin m → Type*} [∀ i, Fintype (A i)] [Fintype V]
    (N : V → Finset V) (M : ℕ) (J : Codes A → V) : Prop :=
  (∀ v, (univ.filter fun x => J x = v).card ≤ M) ∧
    ∀ x y, OneEdit x y → Reach N univ 3 (J x) (J y)

noncomputable def layerFactor (d R L m M : ℕ) (high floor : ℝ) : ℝ :=
  high * (4 + 2 * (R : ℝ))^L * (1 + 6 * m * M * ballBound d 1) / floor

end FixedTierMixing
