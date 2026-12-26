module
public import ParityTree.Lift
public section

namespace ParityTreeChallenge
open ParityTree Finset

theorem chain_output (s : Bool × Bool) (steps : List (Bool × Bool)) :
    chain s steps = (steps.map Prod.snd,s.2 ^^ parity steps) :=
  ParityTree.chain_output s steps

theorem predictor {α : Type} [Fintype α] (f : α → Bool) (p : α → ℝ)
    (a : ℝ) (q : α × Bool → ℝ) :
    (1-2*a) * mistakes p f (chooseLabel q) ≤ error (noiseMass f p a) q :=
  ParityTree.predictor f p a q

theorem clean_risk {α : Type} [Fintype α] (f : α → Bool) (p : α → ℝ)
    (a ε : ℝ) (h : a < 1/2) (q : α × Bool → ℝ)
    (e : error (noiseMass f p a) q ≤ (1-2*a)*ε) :
    mistakes p f (chooseLabel q) ≤ ε :=
  ParityTree.clean_risk f p a ε h q e

theorem face_test (q : Table) (h : Three q) : ∃ s, oddAt s = true ∧ Face q s :=
  ParityTree.face_test q h

theorem cube_bound (ρ : ℝ) (p : 0 ≤ ρ) (q : Table) (m : (∑ s, q s) = 1)
    (h : Three q) : ρ ≤ error (noisy ρ) q ^ 2 + 2 * error (noisy ρ) q :=
  ParityTree.cube_bound ρ p q m h

theorem projected_bound {α : Type} [Fintype α] (ρ : ℝ) (hρ : 0 ≤ ρ) (p q : α → ℝ)
    (m : (∑ s, q s) = 1) (f : α → Cube) (a : projection f p = noisy ρ)
    (b : Three (projection f q)) : ρ ≤ error p q ^ 2 + 2 * error p q :=
  ParityTree.projected_bound ρ hρ p q m f a b

theorem near_three (ρ r : ℝ) (h : 0 ≤ r) (e : ρ = 4*r + 4*r^2) (u : ρ ≤ 1) :
    Three (near ρ r) :=
  ParityTree.near_three ρ r h e u

theorem near_total (ρ r : ℝ) : (∑ s, near ρ r s) = 1 :=
  ParityTree.near_total ρ r

theorem near_error (ρ r : ℝ) (h : 0 ≤ r) : error (noisy ρ) (near ρ r) = 2*r :=
  ParityTree.near_error ρ r h

theorem sharp (ρ : ℝ) (l : 0 ≤ ρ) (u : ρ ≤ 1) :
    (∃ q : Table, Three q ∧ (∑ t, q t) = 1 ∧ error (noisy ρ) q = Real.sqrt (1+ρ) - 1) ∧
    (∀ q : Table, Three q → (∑ t, q t) = 1 → Real.sqrt (1+ρ) - 1 ≤ error (noisy ρ) q) :=
  ParityTree.sharp ρ l u

theorem project_three {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
    (f : A → Bool) (g : B → Bool) (h : C → Bool)
    (q : A × B × C → ℝ) (m : branches q) : Three (projection (block f g h) q) :=
  ParityTree.project_three f g h q m

theorem project_target {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
    (ρ : ℝ) (f : A → Bool) (g : B → Bool) (h : C → Bool)
    (x : A → ℝ) (y : B → ℝ) (z : C → ℝ)
    (u : ∀ i, fibre f x i = 1/2) (v : ∀ i, fibre g y i = 1/2) (w : ∀ i, fibre h z i = 1/2) :
    projection (block f g h) (target ρ f g h x y z) = noisy ρ :=
  ParityTree.project_target ρ f g h x y z u v w

theorem branch_bound {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
    (ρ : ℝ) (l : 0 ≤ ρ) (f : A → Bool) (g : B → Bool) (h : C → Bool)
    (x : A → ℝ) (y : B → ℝ) (z : C → ℝ)
    (u : ∀ i, fibre f x i = 1/2) (v : ∀ i, fibre g y i = 1/2) (w : ∀ i, fibre h z i = 1/2)
    (q : A × B × C → ℝ) (m : (∑ a, q a) = 1) (t : branches q) :
    Real.sqrt (1+ρ) - 1 ≤ error (target ρ f g h x y z) q :=
  ParityTree.branch_bound ρ l f g h x y z u v w q m t

theorem lift_error {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
    (f : A → Bool) (g : B → Bool) (h : C → Bool)
    (x : A → ℝ) (y : B → ℝ) (z : C → ℝ)
    (X : ∀ a, 0 ≤ x a) (Y : ∀ b, 0 ≤ y b) (Z : ∀ c, 0 ≤ z c)
    (u : ∀ i, fibre f x i = 1/2) (v : ∀ i, fibre g y i = 1/2) (w : ∀ i, fibre h z i = 1/2)
    (p q : Table) :
    error (liftTable f g h x y z p) (liftTable f g h x y z q) = error p q :=
  ParityTree.lift_error f g h x y z X Y Z u v w p q

theorem branch_attain {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
    (ρ : ℝ) (l : 0 ≤ ρ) (r : ρ ≤ 1)
    (f : A → Bool) (g : B → Bool) (h : C → Bool)
    (x : A → ℝ) (y : B → ℝ) (z : C → ℝ)
    (X : ∀ a, 0 ≤ x a) (Y : ∀ b, 0 ≤ y b) (Z : ∀ c, 0 ≤ z c)
    (u : ∀ i, fibre f x i = 1/2) (v : ∀ i, fibre g y i = 1/2) (w : ∀ i, fibre h z i = 1/2) :
    ∃ q : A × B × C → ℝ, branches q ∧ (∑ a, q a) = 1 ∧
      error (target ρ f g h x y z) q = Real.sqrt (1+ρ) - 1 :=
  ParityTree.branch_attain ρ l r f g h x y z X Y Z u v w

end ParityTreeChallenge
