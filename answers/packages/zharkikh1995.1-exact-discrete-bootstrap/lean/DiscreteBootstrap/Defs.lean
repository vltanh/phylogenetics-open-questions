import Mathlib

noncomputable section
open scoped BigOperators

-- BEGIN SHARED DEFINITIONS
namespace DiscreteBootstrap

/-- The outer variable counts rival observations; the inner variable counts tied rivals. -/
abbrev Poly2 := Polynomial (Polynomial ℝ)

def atom (j a : ℕ) (q : ℝ) : Poly2 :=
  Polynomial.monomial a
    (Polynomial.monomial (if a = j then 1 else 0) (q ^ a / (a.factorial : ℝ)))

def cap (j : ℕ) (q : ℝ) : Poly2 :=
  ∑ a : Fin (j + 1), atom j a.val q

def rivals (j : ℕ) (q : List ℝ) : Poly2 := (q.map (cap j)).prod

def coeff2 (P : Poly2) (s h : ℕ) : ℝ := (P.coeff s).coeff h

/-- An explicit finite multinomial count sum, independent of the dynamic program. -/
def enumeration (j : ℕ) (q : List ℝ) (s h : ℕ) : ℝ :=
  ∑ a : Fin q.length → Fin (j + 1),
    if (∑ i, (a i).val) = s ∧
        (∑ i, if (a i).val = j then 1 else 0) = h then
      ∏ i, q.get i ^ (a i).val / ((a i).val.factorial : ℝ)
    else 0

def convolution (f g : ℕ → ℕ → ℝ) (s h : ℕ) : ℝ :=
  ∑ ab ∈ Finset.HasAntidiagonal.antidiagonal s, ∑ cd ∈ Finset.HasAntidiagonal.antidiagonal h,
    f ab.1 cd.1 * g ab.2 cd.2

def atomTable (j : ℕ) (q : ℝ) (s h : ℕ) : ℝ :=
  if s ≤ j ∧ h = (if s = j then 1 else 0) then
    q ^ s / (s.factorial : ℝ) else 0

def dynamic (j : ℕ) : List ℝ → ℕ → ℕ → ℝ
  | [] => fun s h => if s = 0 ∧ h = 0 then 1 else 0
  | q :: qs => convolution (atomTable j q) (dynamic j qs)

/-- Uniform random resolution among the target and all tied rivals, for positive sample size. -/
def response (m : ℕ) (p : ℝ) (q : List ℝ) : ℝ :=
  (m.factorial : ℝ) * ∑ k ∈ Finset.range m,
    p ^ (k + 1) / ((k + 1).factorial : ℝ) *
      ∑ h ∈ Finset.range (m - (k + 1) + 1),
        enumeration (k + 1) q (m - (k + 1)) h / (h + 1 : ℝ)

def algorithm (m : ℕ) (p : ℝ) (q : List ℝ) : ℝ :=
  (m.factorial : ℝ) * ∑ k ∈ Finset.range m,
    p ^ (k + 1) / ((k + 1).factorial : ℝ) *
      ∑ h ∈ Finset.range (m - (k + 1) + 1),
        dynamic (k + 1) q (m - (k + 1)) h / (h + 1 : ℝ)

def elementary : List ℝ → ℕ → ℝ
  | [], k => if k = 0 then 1 else 0
  | x :: xs, k => elementary xs k + if k = 0 then 0 else x * elementary xs (k - 1)

def powerSum (k : ℕ) (q : List ℝ) : ℝ := (q.map (fun x => x ^ k)).sum

def moment3 (p s2 : ℝ) : ℝ := p * (1 + p - p ^ 2 - s2)

def moment4 (p s2 s3 : ℝ) : ℝ :=
  p + 3 * p ^ 2 - 5 * p ^ 3 + 2 * p ^ 4 - 3 * p * s2 + 2 * p * s3

def collisionA : List ℝ := [1 / 12, 5 / 24, 5 / 24]
def collisionB : List ℝ := [1 / 4, 1 / 8, 1 / 8]

/-- A uniform bound on the candidate transitions used by the sparse cap tables. -/
def transitionBound (r M : ℕ) : ℕ :=
  r * ∑ k ∈ Finset.range M,
    (M - (k + 1) + 1) * ((M - (k + 1)) / (k + 1) + 1) * (k + 2)

end DiscreteBootstrap
-- END SHARED DEFINITIONS
