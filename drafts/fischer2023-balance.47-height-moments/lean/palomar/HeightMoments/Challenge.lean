module
/- Plane-history model adapted under Apache-2.0 from fischer2023-balance.29
(b44b99f2716f7c7cb2ee98424b0a6da4a2a9b6ce). -/
public import Mathlib
public noncomputable section
namespace HeightMoments
open scoped BigOperators
inductive Model where | uniform | yule
deriving DecidableEq

inductive Tree where | leaf | fork (left right : Tree)
deriving DecidableEq

def Tree.size : Tree → ℕ
  | .leaf => 1
  | .fork l r => l.size+r.size

def allTrees : ℕ → Finset Tree
  | 0 => ∅
  | 1 => {.leaf}
  | n+2 => Finset.univ.biUnion fun i : Fin (n+1) =>
      ((allTrees (i.val+1)).product (allTrees (n+1-i.val))).image
        (fun p => Tree.fork p.1 p.2)
termination_by n => n
decreasing_by all_goals omega

def branchWeight (M : Model) (s i : ℕ) : ℕ :=
  match M with
  | .uniform => 1
  | .yule => Nat.choose (s-2) (i-1)

def Tree.weight (M : Model) : Tree → ℕ
  | .leaf => 1
  | .fork l r => branchWeight M (l.size+r.size) l.size * l.weight M * r.weight M

def total (M : Model) (n : ℕ) : ℕ := ∑ t ∈ allTrees n, t.weight M

def Tree.height : Tree → ℕ
  | .leaf => 0
  | .fork l r => 1+max l.height r.height

def average (M : Model) (n : ℕ) (f : Tree → ℚ) : ℚ :=
  (∑ t ∈ allTrees n, (t.weight M : ℚ)*f t)/total M n

def pgf (M : Model) (n : ℕ) (z : ℚ) := average M n (fun t => z^t.height)
def mean (M : Model) (n : ℕ) := average M n (fun t => (t.height : ℚ))
def variance (M : Model) (n : ℕ) := average M n (fun t => ((t.height : ℚ)-mean M n)^2)
def cdf (M : Model) (n h : ℕ) := average M n (fun t => if t.height ≤ h then 1 else 0)
def cat (n : ℕ) := (2*n).choose n / (n+1)

def split (M : Model) (n i : ℕ) : ℚ :=
  match M with
  | .yule => (1 : ℚ) / (n-1 : ℕ)
  | .uniform => (cat (i-1) : ℚ)*cat (n-i-1)/cat (n-1)

abbrev Profile (n : ℕ) := Fin n → Fin (n+1)
def transient (n : ℕ) (v : Profile n) : Prop :=
  (∑ i, (i.val+1)*(v i).val) = n ∧ ∃ j, 0 < j.val ∧ 0 < (v j).val
abbrev State (n : ℕ) := {v : Profile n // transient n v}

noncomputable instance (n : ℕ) : Fintype (State n) := Fintype.ofFinite _
noncomputable instance (n : ℕ) : DecidableEq (State n) := Classical.decEq _

def exponents {n : ℕ} (v : State n) : ℕ →₀ ℕ :=
  ∑ i : Fin n, Finsupp.single (i.val+1) (v.val i).val

def factor (M : Model) (s : ℕ) : MvPolynomial ℕ ℚ :=
  if s=1 then MvPolynomial.X 1 else ∑ i ∈ Finset.Ico 1 s,
    MvPolynomial.C (split M s i)*MvPolynomial.X i*MvPolynomial.X (s-i)

def Q (M : Model) (n : ℕ) : Matrix (State n) (State n) ℚ :=
  fun v w => MvPolynomial.coeff (exponents w)
    (∏ i : Fin n, (factor M (i.val+1))^(v.val i).val)

def initial {n : ℕ} (v : State n) : ℚ := by
  classical
  exact if ∀ i, (v.val i).val = (if i.val+1=n then 1 else 0) then 1 else 0

def rowSum {n : ℕ} (A : Matrix (State n) (State n) ℚ) : ℚ :=
  ∑ s, initial s * ∑ t, A s t

def R (M : Model) (n : ℕ) : Matrix (State n) (State n) ℚ :=
  (1-Q M n).adjugate

def border (M : Model) (n : ℕ) (z : ℚ) :
    Matrix (Option (State n)) (Option (State n)) ℚ
  | some s, some t => (1-z • Q M n) s t
  | some _, none => 1
  | none, some t => (1-z)*initial t
  | none, none => 1

def cutoff (M : Model) (h k : ℕ) : ℚ :=
  (if M = .uniform then (cat k : ℚ) else 1) * cdf M (k+1) h

end HeightMoments

namespace HeightMomentsChallenge
open HeightMoments Filter Topology
open scoped BigOperators

theorem nilpotence (M : Model) (n : ℕ) (hn : 2 ≤ n) : (Q M n)^(n-1) = 0 := by
  sorry

theorem partition_tail (M : Model) (n h : ℕ) (hn : 2 ≤ n) :
    1-cdf M n h = rowSum (Q M n ^ h) := by
  sorry

theorem height_determinant (M : Model) (n : ℕ) (hn : 1 ≤ n) (z : ℚ) :
    pgf M n z = (border M n z).det := by
  sorry

theorem adjugate_mean (M : Model) (n : ℕ) (hn : 1 ≤ n) :
    mean M n = rowSum (R M n) := by
  sorry

theorem adjugate_variance (M : Model) (n : ℕ) (hn : 1 ≤ n) :
    variance M n = rowSum (2 • (R M n)^2 - R M n) - (rowSum (R M n))^2 := by
  sorry

theorem factorial_moments (M : Model) (n r : ℕ) (hn : 1 ≤ n) :
    (average M n (fun t => (t.height.descFactorial r : ℚ)) : ℝ) =
      iteratedDeriv r (fun z : ℝ => ∑ t ∈ allTrees n, (t.weight M : ℝ) * z^t.height / (total M n : ℝ)) 1 := by
  sorry

theorem published_cutoff (M : Model) (h k : ℕ) :
    cutoff M (h+1) (k+1) =
      (∑ i ∈ Finset.range (k+1), cutoff M h i * cutoff M h (k-i)) /
      (if M = .yule then (k+1 : ℚ) else 1) := by
  sorry

theorem common_denominator (N k h : ℕ) (hk : k < N) :
    ∃ a : ℕ, (a : ℚ) = (N-1).factorial * cutoff .yule h k := by
  sorry

theorem uniform_variance_asymptotic :
    Tendsto (fun n : ℕ => (variance .uniform n : ℝ) / n) atTop
      (𝓝 (4*Real.pi^2/3-4*Real.pi)) := by
  sorry

theorem yule_variance_bounded : ∃ C : ℝ, ∀ n : ℕ, (variance .yule n : ℝ) ≤ C := by
  sorry
end HeightMomentsChallenge
