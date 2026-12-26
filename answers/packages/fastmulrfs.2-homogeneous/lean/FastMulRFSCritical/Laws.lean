module
public import FastMulRFSCritical.Defs

@[expose] public noncomputable section
open Filter Topology
namespace FastMulRFSCritical

structure Law (Ω : Type) [Fintype Ω] where
  mass : Ω → ℝ
  nonneg : ∀ x, 0 ≤ mass x
  total : ∑ x, mass x = 1

variable {Ω : Type} [Fintype Ω]

def avg (μ : Law Ω) (f : Ω → ℝ) : ℝ := ∑ x, μ.mass x * f x

def iid (μ : Law Ω) : ℕ → (List Ω → ℝ) → ℝ
  | 0, f => f []
  | n+1, f => iid μ n (fun xs => avg μ fun x => f (x :: xs))

def total (f : Ω → ℝ) (xs : List Ω) : ℝ := (xs.map f).sum

def ind (P : Prop) : ℝ := by
  classical
  exact if P then 1 else 0

def chance (μ : Law Ω) (n : ℕ) (p : List Ω → Prop) :=
  iid μ n (fun xs => ind (p xs))

def variance (μ : Law Ω) (f : Ω → ℝ) := avg μ (fun x => (f x - avg μ f)^2)

/-- A full witness makes the candidate admissible, so the chosen score is
at least the score of this candidate whenever it occurs. -/
def Available {T : Type} (u : T → Ω → ℝ) (select : List Ω → T) (t : T)
    (w : Ω → Prop) : Prop :=
  ∀ xs, (∃ x ∈ xs, w x) → total (u t) xs ≤ total (u (select xs)) xs

def meanGap {T : Type} (μ : Law Ω) (u : T → Ω → ℝ) (t r : T) :=
  avg μ (fun x => u t x - u r x)

def Consistent {T : Type} (μ : Law Ω) (select : List Ω → T) (t : T) : Prop :=
  Tendsto (fun n => chance μ n (fun xs => select xs = t)) atTop (𝓝 1)

end FastMulRFSCritical
