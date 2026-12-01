module
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Matrix.Mul

@[expose] public noncomputable section
namespace Fusion
open scoped BigOperators

/-- First child / next sibling represents trees of unrestricted finite degree. -/
inductive Forest where
  | empty
  | branch (children siblings : Forest)

def Address : Forest → Type
  | .empty => Empty
  | .branch a b => Unit ⊕ (Address a ⊕ Address b)

def Config (K : Type) : Forest → Type
  | .empty => Unit
  | .branch a b => K × Config K a × Config K b

@[instance_reducible] def configFintype (K : Type) [Fintype K] : (t : Forest) → Fintype (Config K t)
  | .empty => inferInstanceAs (Fintype Unit)
  | .branch a b => by
    letI := configFintype K a
    letI := configFintype K b
    exact inferInstanceAs (Fintype (K × Config K a × Config K b))

instance (K : Type) [Fintype K] (t : Forest) : Fintype (Config K t) := configFintype K t

def read {K : Type} : (t : Forest) → Config K t → Address t → K
  | .empty, _, i => nomatch i
  | .branch a b, (x,xc,xs), addr =>
    Sum.elim (fun _ => x) (Sum.elim (read a xc) (read b xs)) addr

abbrev Kernel (t : Forest) (K : Type) := Address t → K → K → ℝ

def child {A B : Type} (a : A) : Unit ⊕ (A ⊕ B) := .inr (.inl a)
def sibling {A B : Type} (b : B) : Unit ⊕ (A ⊕ B) := .inr (.inr b)

def weight {K : Type} : (t : Forest) → Kernel t K → K → Config K t → ℝ
  | .empty, _, _, _ => 1
  | .branch a b, f, p, (x,xc,xs) =>
    f (.inl ()) p x * weight a (fun i => f (child i)) x xc *
      weight b (fun j => f (sibling j)) p xs

/-- The child passes a message to this state; the sibling forest retains the
original parent. Tables in the reference program evaluate each such message once. -/
def prune {K : Type} [Fintype K] : (t : Forest) → Kernel t K → K → ℝ
  | .empty, _, _ => 1
  | .branch a b, f, p =>
    (∑ x, f (.inl ()) p x * prune a (fun i => f (child i)) x) *
      prune b (fun j => f (sibling j)) p

def masked {t : Forest} {K : Type} (f : Kernel t K) (ok : Address t → K → Prop)
    : Kernel t K := by
  classical
  exact fun i p x => if ok i x then f i p x else 0

def covers {V H : Type*} (parents : H → V × V) (s : Set V) :=
  ∀ h, (parents h).1 ∈ s ∨ (parents h).2 ∈ s

def squareRootPulse (w a b : ℝ) := Real.sqrt (w*a^2 + (1-w)*b^2)
/-- Expected evidence under independent binary source choices for founded copies. -/
def average : List ℝ → (List Bool → ℝ) → ℝ
  | [], f => f []
  | p :: ps, f => p * average ps (fun b => f (true::b)) +
      (1-p)*average ps (fun b => f (false::b))

end Fusion

namespace FusionChallenge
open Fusion
open scoped BigOperators

theorem pulse_squared (w a b : ℝ) (hw : 0 ≤ w) (hw' : w ≤ 1) :
    squareRootPulse w a b ^ 2 = w*a^2 + (1-w)*b^2 := by
  sorry

theorem pulse_unit {I : Type*} [Fintype I] (w : ℝ) (hw : 0 ≤ w) (hw' : w ≤ 1)
    (a b : I → ℝ) (ha : ∑ i, a i ^ 2 = 1) (hb : ∑ i, b i ^ 2 = 1) :
    ∑ i, squareRootPulse w (a i) (b i) ^ 2 = 1 := by
  sorry

theorem pulse_eq_chord (w a b : ℝ) (hw : 0 < w) (hw' : w < 1) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    squareRootPulse w a b = w*a + (1-w)*b ↔ a = b := by
  sorry

theorem two_copy_example :
    let heterozygous := fun p : ℝ => 2*p*(1-p)
    heterozygous ((0+1)/2) = 1/2 ∧ (heterozygous 0 + heterozygous 1)/2 = 0 := by
  sorry

theorem donor_cover {V H : Type*} (parents : H → V × V) (s : Set V) :
    covers parents s ↔ ∃ donor : H → V, (∀ h, donor h ∈ s) ∧
      ∀ h, donor h = (parents h).1 ∨ donor h = (parents h).2 := by
  sorry

theorem two_shared {V : Type*} [DecidableEq V] (a b c d : V) :
    (∃ s : Finset V, s.card ≤ 1 ∧ (a ∈ s ∨ b ∈ s) ∧ (c ∈ s ∨ d ∈ s)) ↔
      (a = c ∨ a = d ∨ b = c ∨ b = d) := by
  sorry

theorem prune_eq {K : Type} [Fintype K] (t : Forest) (f : Kernel t K) (p : K) :
    prune t f p = ∑ x : Config K t, weight t f p x := by
  sorry

theorem mask_weight {K : Type} (t : Forest) (f : Kernel t K) (p : K) (x : Config K t)
    (ok : Address t → K → Prop) :
    letI := Classical.propDecidable
    weight t (masked f ok) p x =
      if ∀ i, ok i (read t x i) then weight t f p x else 0 := by
  sorry

theorem fusion_likelihood {D K : Type} [Fintype D] [Fintype K] (t : Forest)
    (donor : D → Address t) (f : (D → K) → Kernel t K) (rootParent : K) :
    letI := Classical.propDecidable
    (∑ x : Config K t, weight t (f (fun d => read t x (donor d))) rootParent x) =
      ∑ env : D → K, prune t
        (masked (f env) (fun i s => ∀ d, donor d = i → env d = s)) rootParent := by
  sorry

theorem covariance_entry {I E W : Type*} [Fintype E] [DecidableEq E] [Fintype W]
    (A : Matrix I E ℝ) (Z : Matrix E W ℝ) (C : Matrix W W ℝ) (v : E → ℝ)
    (h : Z * C * Z.transpose = Matrix.diagonal v) (i j : I) :
    ((A * Z) * C * (A * Z).transpose) i j = ∑ e, A i e * v e * A j e := by
  sorry

theorem weight_lipschitz (pq : List (ℝ × ℝ))
    (hu : ∀ b ∈ pq, (0 ≤ b.1 ∧ b.1 ≤ 1) ∧ (0 ≤ b.2 ∧ b.2 ≤ 1))
    (f : List Bool → ℝ) (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) :
    |average (pq.map Prod.fst) f - average (pq.map Prod.snd) f| ≤
      (pq.map (fun b => |b.1-b.2|)).sum := by
  sorry

theorem uniform_mesh_error (pq : List (ℝ × ℝ)) (radius : ℝ)
    (hu : ∀ b ∈ pq, (0 ≤ b.1 ∧ b.1 ≤ 1) ∧ (0 ≤ b.2 ∧ b.2 ≤ 1))
    (hgrid : ∀ b ∈ pq, |b.1-b.2| ≤ radius)
    (f : List Bool → ℝ) (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) :
    average (pq.map Prod.fst) f ≤ average (pq.map Prod.snd) f + pq.length * radius := by
  sorry

end FusionChallenge
