module

public import WholeGeneML.Search

set_option autoImplicit false

@[expose] public section

namespace WholeGeneML
noncomputable section
open Finset
open scoped Classical

abbrev Slots {I : Type} (S : I → Type) (A : Type) := ∀ i, S i → A

structure History {I : Type} (S : I → Type) (P : Type) where
  populations : Slots S (List ℕ)
  choices : List (P × Bool)

structure Term {I : Type} (S : I → Type) (P : Type) where
  charge : Slots S ℕ
  routing : Circuit P

abbrev Data {I : Type} (S : I → Type) (P : Type) := List (List (List (History S P)))

variable {I P : Type} {S : I → Type}

def decision (b : P × Bool) : Circuit P :=
  if b.2 then .draw b.1 (.num 1) (.num 0) else .draw b.1 (.num 0) (.num 1)

def chance (x : P → ℝ) (b : P × Bool) := if b.2 then x b.1 else 1 - x b.1

def History.hazard (h : History S P) : Slots S ℕ := fun i j =>
  ((h.populations i j).map (fun n => n.choose 2)).sum

def History.code (h : History S P) : Term S P where
  charge := h.hazard
  routing := multiply (h.choices.map decision)

def Term.mul (a b : Term S P) : Term S P where
  charge i j := a.charge i j + b.charge i j
  routing := .times a.routing b.routing

def entries (l : List (List (History S P))) :=
  l.flatten.map fun h =>
    {h.code with routing := .div h.code.routing l.length}

def joined : Data S P → List (Term S P)
  | [] => [⟨fun _ _ => 0,.num 1⟩]
  | l::d => (entries l).flatMap fun a => (joined d).map a.mul

variable [Fintype I] [∀ i, Fintype (S i)]

def exposure (q : Slots S ℕ) (t : Slots S ℝ) :=
  ∑ i, ∑ j, (q i j : ℝ)*t i j

def History.density (x : P → ℝ) (t : Slots S ℝ) (h : History S P) :=
  (∏ i, ∏ j, Real.exp (-(h.hazard i j : ℝ) * t i j)) * (h.choices.map (chance x)).prod

def dated (d : Data S P) (x : P → ℝ) (t : Slots S ℝ) :=
  (d.map fun l =>
    (l.map fun G => (G.map (History.density x t)).sum).sum / (l.length:ℝ)).prod

def Term.eval (x : P → ℝ) (t : Slots S ℝ) (a : Term S P) :=
  Real.exp (-exposure a.charge t) * a.routing.value x

def total (d : List (Term S P)) (x : P → ℝ) (t : Slots S ℝ) :=
  (d.map (Term.eval x t)).sum

def corner (c : I → ℝ) (q : ∀ i, S i) : Slots S ℝ := fun i j =>
  if j = q i then c i else 0

def divides (c : I → ℝ) (t : Slots S ℝ) :=
  (∀ i j, 0 ≤ t i j) ∧ ∀ i, ∑ j, t i j = c i

def mass (c : I → ℝ) (t : Slots S ℝ) (q : ∀ i, S i) :=
  ∏ i, t i (q i) / c i

def perturbed (s t : Slots S ℝ) (δ : ℝ) : Slots S ℝ := fun i j =>
  (1-δ)*s i j + δ*t i j

def limitDepth (d : List (Term S P)) := (d.map fun a => a.routing.depth).foldr max 0

def limitTime (d : List (Term S P)) (t : Slots S ℝ) :=
  (d.map fun a => exposure a.charge t).foldr max 0

def cost {A : Type} (a : Term S P → A) [Max A] [Zero A] (L : List (Term S P)) :=
  (L.map a).foldr max 0

def estimate {A : Type} [Max A] [Zero A] [Add A] (a : Term S P → A) (d : Data S P) :=
  (d.map fun l => cost a (entries l)).sum

end
end WholeGeneML
