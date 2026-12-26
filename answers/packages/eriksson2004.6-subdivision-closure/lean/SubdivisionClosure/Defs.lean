import Mathlib

-- BEGIN SHARED DEFINITIONS
namespace SubdivisionClosure

open Filter Set
open scoped Topology

noncomputable section

/-- A binary row-sum-one kernel, represented by its two off-diagonal entries. -/
@[ext] structure Kernel where
  a : ℝ
  b : ℝ
  deriving DecidableEq

namespace Kernel

def Stochastic (A : Kernel) : Prop :=
  0 ≤ A.a ∧ A.a ≤ 1 ∧ 0 ≤ A.b ∧ A.b ≤ 1

def entry (A : Kernel) : Bool → Bool → ℝ
  | false, false => 1 - A.a
  | false, true => A.a
  | true, false => A.b
  | true, true => 1 - A.b

def matrix (A : Kernel) : Matrix Bool Bool ℝ := A.entry

def ident : Kernel := ⟨0, 0⟩

def mul (A B : Kernel) : Kernel :=
  ⟨(1 - A.a) * B.a + A.a * (1 - B.b),
    A.b * (1 - B.a) + (1 - A.b) * B.b⟩

def power (A : Kernel) : ℕ → Kernel
  | 0 => ident
  | n + 1 => (power A n).mul A

def det (A : Kernel) : ℝ := 1 - A.a - A.b

def Stationary (p : ℝ) (A : Kernel) : Prop := (1 - p) * A.a = p * A.b

def Close (ε : ℝ) (A B : Kernel) : Prop :=
  |A.a - B.a| < ε ∧ |A.b - B.b| < ε

end Kernel

def spectral (p t : ℝ) : Kernel := ⟨p * (1 - t), (1 - p) * (1 - t)⟩

def Admissible (p t : ℝ) : Prop :=
  0 ≤ p ∧ p ≤ 1 ∧ -1 ≤ t ∧ t ≤ 1 ∧
    p * (1 - t) ≤ 1 ∧ (1 - p) * (1 - t) ≤ 1

/-- Uniform coordinate approximation by positive integer powers of one stochastic kernel. -/
def Approximable {E : Type*} (M : E → Kernel) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ A : Kernel, A.Stochastic ∧
    ∃ m : E → ℕ, (∀ e, 1 ≤ m e) ∧ ∀ e, Kernel.Close ε (A.power (m e)) (M e)

def SpectralCases {E : Type*} (p : ℝ) (t : E → ℝ) : Prop :=
  (∀ e, 0 ≤ t e ∧ t e ≤ 1) ∨
  (p = 1 / 2 ∧ ∀ e, -1 ≤ t e ∧ t e ≤ 1) ∨
  ∃ lam : ℝ, Admissible p lam ∧ -1 < lam ∧ lam < 0 ∧
    ∀ e, t e = 0 ∨ ∃ m : ℕ, 1 ≤ m ∧ t e = lam ^ m

def Classified {E : Type*} (M : E → Kernel) : Prop :=
  ∃ p : ℝ, 0 ≤ p ∧ p ≤ 1 ∧ ∃ t : E → ℝ,
    (∀ e, M e = spectral p (t e)) ∧ SpectralCases p t

def obstruction : Bool → Kernel
  | false => spectral (1 / 3) (-1 / 4)
  | true => spectral (1 / 3) (1 / 2)

/-- Literal summation over the successive hidden labels of one path. -/
def pathSum (A : Kernel) : ℕ → Bool → Bool → ℝ
  | 0, i, j => if i = j then 1 else 0
  | n + 1, i, j => ∑ s : Bool, pathSum A n i s * A.entry s j

/-- Histories list observed states in the order that vertices are added. -/
def History : ℕ → Type
  | 0 => PUnit
  | n + 1 => History n × Bool

instance historyFintype : (n : ℕ) → Fintype (History n)
  | 0 => inferInstanceAs (Fintype PUnit)
  | n + 1 => by
      letI : Fintype (History n) := historyFintype n
      exact inferInstanceAs (Fintype (History n × Bool))

def state : {n : ℕ} → History n → Fin n → Bool
  | 0, _, i => Fin.elim0 i
  | n + 1, h, i => Fin.lastCases h.2 (state h.1) i

/-- Every finite rooted tree admits such a parent-before-child construction. -/
inductive Tree : ℕ → Type
  | root : Tree 0
  | add {n : ℕ} (tree : Tree n) (parent : Fin (n + 1)) : Tree (n + 1)

def joint : {n : ℕ} → Tree n → (Fin n → Kernel) →
    (Bool → ℝ) → History (n + 1) → ℝ
  | 0, .root, _, ρ, h => ρ h.2
  | n + 1, .add T p, M, ρ, h =>
      joint T (fun e => M e.castSucc) ρ h.1 *
        (M (Fin.last n)).entry (state h.1 p) h.2

/-- The marginal on original vertices, explicitly summing each hidden subdivision path. -/
def subdividedMarginal : {n : ℕ} → Tree n → Kernel →
    (Fin n → ℕ) → (Bool → ℝ) → History (n + 1) → ℝ
  | 0, .root, _, _, ρ, h => ρ h.2
  | n + 1, .add T p, A, m, ρ, h =>
      subdividedMarginal T A (fun e => m e.castSucc) ρ h.1 *
        pathSum A (m (Fin.last n)) (state h.1 p) h.2

def totalVariation {X : Type*} [Fintype X] (P Q : X → ℝ) : ℝ :=
  (∑ x, |P x - Q x|) / 2

def marginal {X Y : Type*} [Fintype X] [DecidableEq Y]
    (f : X → Y) (P : X → ℝ) (y : Y) : ℝ :=
  ∑ x, if f x = y then P x else 0

def RootLaw (ρ : Bool → ℝ) : Prop :=
  (∀ b, 0 ≤ ρ b) ∧ ∑ b, ρ b = 1

def edgeObservation : {n : ℕ} → Tree n → Fin n → History (n + 1) → Bool × Bool
  | 0, .root, e, _ => Fin.elim0 e
  | n + 1, .add T p, e, h =>
      Fin.lastCases (state h.1 p, h.2) (fun i => edgeObservation T i h.1) e

def eventMass {X : Type*} [Fintype X] (P : X → ℝ) (f : X → Bool) (b : Bool) : ℝ :=
  ∑ x, if f x = b then P x else 0

def parentMass {n : ℕ} (T : Tree n) (M : Fin n → Kernel) (ρ : Bool → ℝ)
    (e : Fin n) (i : Bool) : ℝ :=
  eventMass (joint T M ρ) (fun h => (edgeObservation T e h).1) i

def pairMass {n : ℕ} (T : Tree n) (M : Fin n → Kernel) (ρ : Bool → ℝ)
    (e : Fin n) (i j : Bool) : ℝ :=
  ∑ h, if edgeObservation T e h = (i, j) then joint T M ρ h else 0

def Nondegenerate {n : ℕ} (T : Tree n) (M : Fin n → Kernel) (ρ : Bool → ℝ) : Prop :=
  ∃ γ : ℝ, 0 < γ ∧ ∀ e i, γ ≤ parentMass T M ρ e i

def DistributionApproximable {n : ℕ} (T : Tree n) (M : Fin n → Kernel)
    (ρ : Bool → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ A : Kernel, A.Stochastic ∧
    ∃ m : Fin n → ℕ, (∀ e, 1 ≤ m e) ∧
      totalVariation (subdividedMarginal T A m ρ) (joint T M ρ) < ε

def star : Tree 2 := .add (.add .root 0) 0

def starKernels (e : Fin 2) : Kernel :=
  if e = 0 then obstruction false else obstruction true

def uniformRoot (_ : Bool) : ℝ := 1 / 2

end
end SubdivisionClosure
-- END SHARED DEFINITIONS
