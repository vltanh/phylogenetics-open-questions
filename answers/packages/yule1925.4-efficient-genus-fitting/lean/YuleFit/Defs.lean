module
public import Mathlib
@[expose] public noncomputable section
namespace YuleFit
open scoped BigOperators Interval

/-- Index k counts species beyond the first, so that observed size is k+1. -/
def prob (a θ : ℝ) (k : ℕ) : ℝ :=
  a^(θ+1) * (1-a)^k + θ * ∫ u in a..1, u^θ * (1-u)^k
def partialA (a θ : ℝ) (k : ℕ) : ℝ :=
  a^θ * (1-a)^k / (1-a) * (1-(k+1:ℝ)*a)
def partialShape (a θ : ℝ) (k : ℕ) : ℝ :=
  a^(θ+1) * Real.log a * (1-a)^k +
    ∫ u in a..1, u^θ * (1+θ*Real.log u) * (1-u)^k
def dirScore (a θ x y : ℝ) (k : ℕ) : ℝ :=
  (x*partialA a θ k + y*partialShape a θ k) / prob a θ k
def H (a θ : ℝ) := θ*(1-a)/a
def dH (a θ x y : ℝ) := -θ*x/a^2 + (1-a)*y/a
def dC3 (a θ x y : ℝ) := -2*H a θ*dH a θ x y +
  3*(H a θ)^2*dH a θ x y*(1/3-1/θ) + (H a θ)^3*y/θ^2

def weight (θ u : ℝ) := -u^θ * Real.log u
def meanJac (a θ : ℝ) :=
  a^θ * (∫ u in a..1, weight θ u * (1/a^2-1/u^2))

def singleton (a θ : ℝ) := (θ+a^(θ+1))/(1+θ)
def meanSize (a θ : ℝ) := if θ=1 then 1-Real.log a else (θ-a^(θ-1))/(θ-1)
def isMoment (f M : ℝ) (p : ℝ × ℝ) :=
  0<p.1 ∧ p.1<1 ∧ 0<p.2 ∧ singleton p.1 p.2=f ∧ meanSize p.1 p.2=M

def fc (a θ o b c x y : ℝ) (k : ℕ) :=
  dirScore a θ x y k - (o + b*(k+1:ℝ) + if k=0 then c else 0)

/-- One Fisher scoring update performed in log time and log mutation ratio. -/
def oneStep (t ρ I11 I12 I22 s1 s2 : ℝ) : ℝ × ℝ :=
  (t*Real.exp ((I22*s1-I12*s2)/(I11*I22-I12^2)/t),
   ρ*Real.exp ((I11*s2-I12*s1)/(I11*I22-I12^2)/ρ))


abbrev Vec := Fin 2 → ℝ
abbrev Mat := Matrix (Fin 2) (Fin 2) ℝ
def cutoff (t : ℝ) := (2:ℝ)^(-t)
def rateScore (t ρ : ℝ) (k : ℕ) : Vec :=
  ![-Real.log 2 * cutoff t * partialA (cutoff t) (1/ρ) k / prob (cutoff t) (1/ρ) k,
    -partialShape (cutoff t) (1/ρ) k / ρ^2 / prob (cutoff t) (1/ρ) k]
def summary (k : ℕ) : Vec := ![if k=0 then 1 else 0,(k+1:ℝ)]
def means (t ρ : ℝ) : Vec := ![singleton (cutoff t) (1/ρ),meanSize (cutoff t) (1/ρ)]
def information (t ρ : ℝ) : Mat := fun i j =>
  ∑' k, prob (cutoff t) (1/ρ) k * rateScore t ρ k i * rateScore t ρ k j
def summaryCov (t ρ : ℝ) : Mat := fun i j =>
  ∑' k, prob (cutoff t) (1/ρ) k * (summary k i-means t ρ i) * (summary k j-means t ρ j)
def response (t ρ : ℝ) : Mat := fun i j =>
  ∑' k, prob (cutoff t) (1/ρ) k * (summary k i-means t ρ i) * rateScore t ρ k j
def oldCov (t ρ : ℝ) : Mat :=
  (response t ρ)⁻¹ * summaryCov t ρ * ((response t ρ)⁻¹).transpose

def emp {n : ℕ} (w : Fin n → ℕ) (g : ℕ → ℝ) := (∑ i, g (w i))/n
def isStart {n : ℕ} (w : Fin n → ℕ) (p : ℝ × ℝ) :=
  0<p.1 ∧ 0<p.2 ∧ ∀ i, means p.1 p.2 i = emp w (fun k => summary k i)
def start {n : ℕ} (w : Fin n → ℕ) : ℝ × ℝ := by
  classical
  exact if h : ∃ p, isStart w p then Classical.choose h else (1,1)
def estimate {n : ℕ} (w : Fin n → ℕ) : ℝ × ℝ :=
  let p := start w
  let I := information p.1 p.2
  oneStep p.1 p.2 (I 0 0) (I 0 1) (I 1 1)
    (emp w fun k => rateScore p.1 p.2 k 0) (emp w fun k => rateScore p.1 p.2 k 1)
def likelihood {n : ℕ} (t ρ : ℝ) (w : Fin n → ℕ) :=
  ∏ i, prob (cutoff t) (1/ρ) (w i)
def contrastError {n : ℕ} (t ρ : ℝ) (v : Vec) (w : Fin n → ℕ) :=
  Real.sqrt n * (v 0 * ((estimate w).1-t) + v 1 * ((estimate w).2-ρ))
def linearScore {n : ℕ} (t ρ : ℝ) (v : Vec) (w : Fin n → ℕ) :=
  (∑ i, ∑ j, ∑ l, v j * ((information t ρ)⁻¹ j l) * rateScore t ρ (w i) l) / Real.sqrt n
def limitChar (t ρ : ℝ) (v : Vec) :=
  Real.exp (-(∑ i, ∑ j, v i * ((information t ρ)⁻¹ i j) * v j)/2)

end YuleFit
