module

public import JointAncestry.Defs

@[expose] public section
noncomputable section
open scoped Classical
namespace JointAncestry

def independent {X : Type*} [Fintype X] (p : Law X) (n : ℕ) : Law (Fin n → X) where
  prob f := ∏ i, p.prob (f i)
  positive f := Finset.prod_nonneg fun _ _ => p.positive _
  total := by
    rw [← Fintype.prod_sum (fun _ : Fin n => p.prob)]
    simp [p.total]

def risk {X : Type*} [Fintype X] (p : Law X) (event : X → Prop) : ℝ :=
  avg p (fun x => if event x then 1 else 0)

def underestimate {X : Type*} (f : X → ℝ) (n : ℕ) (xs : Fin n → X) : Prop :=
  ∑ i, f (xs i) ≤ 0

def contrast {S : Type*} (x y z : S) (g : Genome S) : ℝ :=
  spin (g x) * spin (g y) - spin (g x) * spin (g z)

def evidence {T X : Type*} [Fintype T] [Fintype X] (prior : Law T)
    (sample : T → Law X) (n : ℕ) (xs : Fin n → X) : ℝ :=
  avg prior fun t => (independent (sample t) n).prob xs

def posterior {T X : Type*} [Fintype T] [Fintype X] (prior : Law T)
    (sample : T → Law X) (n : ℕ) (xs : Fin n → X) (t : T) : ℝ :=
  prior.prob t * (independent (sample t) n).prob xs / evidence prior sample n xs


end JointAncestry
end
