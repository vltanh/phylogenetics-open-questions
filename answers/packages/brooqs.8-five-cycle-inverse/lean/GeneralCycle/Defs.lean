import Mathlib

-- BEGIN GENERAL-CYCLE DEFINITIONS
noncomputable section
namespace GeneralCycle

def crossLeft (u v : ℝ) : ℝ := u * (1-v) / (1-u)
def crossRight (u v : ℝ) : ℝ := v * (1-u) / (1-v)
def middleThird (p q : ℝ) : ℝ := p * (1+q) / (1+p)
def middleFourth (p q : ℝ) : ℝ := q * (1+p) / (1+q)
def sevenScalar (u : ℝ) : ℝ := (1-u)^2/u
def sevenPolynomial (K u : ℝ) : ℝ := u^2-(2+K)*u+1
def gap (t u : ℝ) : ℝ := 1-(2*t+u)/3
def coefficient (N SL SR : ℝ) : ℝ := N-(2*SL+SR)/3
def f01 (g xLeft xRight N SL SR SE : ℝ) : ℝ :=
  g*(N - 2*xLeft*SL/3) + (1-g)*(SR - (1-xRight)*SE)/3
def recoverG (F N SL SR SE a b : ℝ) : ℝ :=
  (F-SR/3-2*a*SL/3+b*SE/3)/coefficient N SL SR
def recoverLeft (a g : ℝ) : ℝ := 1-a/g
def recoverRight (b g : ℝ) : ℝ := 1-b/(1-g)
def mixWeight (g i j d : ℝ) : ℝ :=
  g*i*(d-j-2)+(1-g)*(i-1)*(d-j-1)
def generalDelta (g i j d P xi xj : ℝ) : ℝ :=
  mixWeight g i j d * P * (1-xi)*(1-xj)/3
def weightedStep (ratio pref x : ℝ) : ℝ :=
  1-pref*ratio*(1-x)/x

def seg (z : ℕ → ℝ) (i j : ℕ) := ∏ t ∈ Finset.Ico i j, z t

/-- The first pair is ascending. The remaining pair may be in either order. -/
def pairCF (z : ℕ → ℝ) (a b c d : ℕ) : ℝ :=
  let u := min c d
  let v := max c d
  if b < u then 1 - 2 * seg z b u / 3
  else if v < a then 1 - 2 * seg z v a / 3
  else seg z (max a u) (min b v) / 3

def others (N a b c d : ℕ) : Finset ℕ :=
  (Finset.range N).filter fun x => x ≠ a ∧ x ≠ b ∧ x ≠ c ∧ x ≠ d

def pairs (s : Finset ℕ) : Finset (ℕ × ℕ) := (s ×ˢ s).filter fun p => p.1 < p.2

def singles (z : ℕ → ℝ) (a b c d x : ℕ) : ℝ :=
  pairCF z a b c x + pairCF z a b d x

def aggregate (z : ℕ → ℝ) (s : Finset ℕ) (a b c d : ℕ) : ℝ :=
  pairCF z a b c d + (∑ x ∈ s, singles z a b c d x) +
    ∑ p ∈ pairs s, pairCF z a b p.1 p.2

def interior (z : ℕ → ℝ) (N a c : ℕ) : ℝ :=
  let b := a+1
  let d := c+1
  let s := others N a b c d
  aggregate z s a d b c + aggregate z s b c a d -
    aggregate z s a c b d - aggregate z s b d a c

def wrap (z : ℕ → ℝ) (b m : ℕ) : ℝ :=
  let c := b+1
  let s := others (m+1) 0 b c m
  aggregate z s 0 b c m + aggregate z s c m 0 b -
    aggregate z s 0 c b m - aggregate z s b m 0 c

def diff (F : ℕ → ℕ → ℝ) (i j : ℕ) : ℝ :=
  F i (j+1) + F (i+1) j - F i j - F (i+1) (j+1)

def Margins (F : ℕ → ℕ → ℝ) (N : ℕ) (δ : ℝ) : Prop :=
  (∀ i, i < N → F i N = F 0 i) ∧
  (∀ i j, i+1 < j → j < N → (0 < i ∨ j+1 < N) →
    0 ≤ diff F i j ∧ (i = 0 ∨ j+1 = N → δ ≤ diff F i j))

end GeneralCycle
-- END GENERAL-CYCLE DEFINITIONS
