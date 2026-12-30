module

public import JointAncestry.Defs

@[expose] public section
noncomputable section
open scoped Classical
namespace JointAncestry

/-- The reference routing keeps the marked slots in the marked set. -/
def keeps {S : Type*} [Fintype S] (V : Set S) (r : Law (Routing S)) : Prop :=
  ∀ u, 0 < r.prob u → ∀ x ∈ V, ∃ z ∈ V, u x = some z

def massAt {S : Type*} [Fintype S] (r : Law (Routing S)) (x y : S) :
    Law (Option S × Option S) := push r fun u => (u x,u y)

def covers {S : Type*} [Fintype S] (V : Set S) (c : ℝ)
    (r a : Law (Routing S)) : Prop :=
  ∀ x ∈ V, ∀ y ∈ V, ∀ z, c * (massAt r x y).prob z ≤ (massAt a x y).prob z

def faithful {S : Type*} [Fintype S] (V : Set S) (c : ℝ)
    (r a : List (Law (Routing S))) : Prop :=
  List.Forall₂ (fun p q => keeps V p ∧ covers V c p q) r a

def betweenOn {S : Type*} (V : Set S) (c : ℝ) (R A : S → S → ℝ) : Prop :=
  ∀ x ∈ V, ∀ y ∈ V, c * R x y ≤ A x y ∧ A x y ≤ c * R x y + (1-c)

def waitProb (ρ : ℝ) (d : ℕ) : ℝ := if d = 0 then ρ else 0

def hit {S : Type*} (x y : S) (u : Routing S) : ℝ := if u x = u y then 1 else 0

/-- d is the number of generations before a meeting is possible. -/
def schedule {S : Type*} [Fintype S] (ρ : ℝ) :
    List (Law (Routing S)) → S → S → ℕ → Prop
  | [], x, y, _ => x ≠ y
  | r :: t, x, y, d =>
    x ≠ y ∧ avg r (hit x y) = waitProb ρ d ∧
      ∀ u, 0 < r.prob u → ∀ a b, u x = some a → u y = some b → a ≠ b →
        schedule ρ t a b (d-1)

def founder {S : Type*} (V : Set S) (M : S → S → ℝ) : Prop :=
  ∀ x ∈ V, ∀ y ∈ V, M x y = if x = y then 1 else 0

def reference (q ρ : ℝ) : ℕ → ℕ → ℝ
  | 0, _ => 0
  | n+1, d => q * (waitProb ρ d + (1 - waitProb ρ d) * reference q ρ n (d-1))

def gap (q ρ c : ℝ) (n d : ℕ) : ℝ :=
  c^n * (q^(d+1)*ρ*(1-q)) - (1-c^n)


end JointAncestry
end
