import Mathlib

/-! Independent theorem interface. Only the designated targets are intentionally unproved. -/

-- BEGIN SHARED DEFINITIONS
namespace UnknownThresholds

def bit (s : Bool) : ℝ := if s then 1 else 0

def change (s t : Bool) : ℝ := if s = t then 0 else 1

def directedCost («λ» : ℝ) (s t : Bool) : ℝ :=
  if s = t then 0 else if s then «λ» else 1

def normalizedCost (θ : ℝ) (s t : Bool) : ℝ :=
  change s t + θ * (bit s - bit t)

def clamp (x : ℝ) : ℝ := max (-1) (min 1 x)

/-- A rooted core tree.  Each vertex has unary cost `(a + b*θ)*state`. -/
inductive CoreTree where
  | node (a b : ℝ) (arity : ℕ) (children : Fin arity → CoreTree) : CoreTree

def Labels : CoreTree → Type
  | .node _ _ n children => Bool × ((i : Fin n) → Labels (children i))

def rootLabel : (t : CoreTree) → Labels t → Bool
  | .node _ _ _ _, x => x.1

def energy : (t : CoreTree) → Labels t → ℝ → ℝ
  | .node a b n children, x, θ =>
      bit x.1 * (a + b * θ) +
        ∑ i : Fin n, (energy (children i) (x.2 i) θ +
          change x.1 (rootLabel (children i) (x.2 i)))

def dp : CoreTree → ℝ → Bool → ℝ
  | .node a b n children, θ, s =>
      bit s * (a + b * θ) +
        ∑ i : Fin n, min (dp (children i) θ false + change s false)
          (dp (children i) θ true + change s true)

def message : CoreTree → ℝ → ℝ
  | .node a b n children, θ =>
      a + b * θ + ∑ i : Fin n, clamp (message (children i) θ)

def count : CoreTree → ℕ
  | .node _ _ n children => 1 + ∑ i : Fin n, count (children i)

def Nonnegative : CoreTree → Prop
  | .node _ b _ children => 0 ≤ b ∧ ∀ i, Nonnegative (children i)

def Optimal (t : CoreTree) (θ : ℝ) (x : Labels t) : Prop :=
  ∀ y : Labels t, energy t x θ ≤ energy t y θ

def Possible (t : CoreTree) (θ : ℝ) (s : Bool) : Prop :=
  ∃ x : Labels t, rootLabel t x = s ∧ Optimal t θ x

/-- `K` contains all possible knots: every closed interval with no interior knot is affine. -/
def AffineOff (f : ℝ → ℝ) (K : Finset ℝ) : Prop :=
  ∀ l r : ℝ, l ≤ r → (∀ z ∈ K, ¬ (l < z ∧ z < r)) →
    ∃ a b : ℝ, ∀ x : ℝ, l ≤ x → x ≤ r → f x = a + b * x

def componentWork (m e : ℕ) : ℕ :=
  (4 * e + m) * (4 * m + 1) + 2 * e * (2 * m + 1) + m * (2 * m + 1)

section FiniteInput
variable {V : Type*} [Fintype V] [DecidableEq V]

def fill (unknown fixed x : V → Bool) (v : V) : Bool :=
  if unknown v then x v else fixed v

def Valid (unknown fixed x : V → Bool) : Prop :=
  ∀ v, unknown v = false → x v = fixed v

def edgeConstant (unknown fixed : V → Bool) (θ : ℝ) (e : V × V) : ℝ :=
  (if unknown e.1 then (if unknown e.2 then 0 else bit (fixed e.2))
   else (if unknown e.2 then bit (fixed e.1) else change (fixed e.1) (fixed e.2))) +
  θ * ((if unknown e.1 then 0 else bit (fixed e.1)) -
       (if unknown e.2 then 0 else bit (fixed e.2)))

def edgeCoefficient (unknown fixed : V → Bool) (θ : ℝ) (e : V × V) (v : V) : ℝ :=
  (if v = e.1 then
    (if unknown e.1 then (if unknown e.2 then θ else (1 - 2*bit (fixed e.2)) + θ)
     else 0) else 0) +
  (if v = e.2 then
    (if unknown e.2 then (if unknown e.1 then -θ else (1 - 2*bit (fixed e.1)) - θ)
     else 0) else 0)

def edgeInternal (unknown x : V → Bool) (e : V × V) : ℝ :=
  if unknown e.1 && unknown e.2 then change (x e.1) (x e.2) else 0

def originalEnergy (E : Finset (V × V)) («λ» : ℝ) (x : V → Bool) : ℝ :=
  ∑ e ∈ E, directedCost «λ» (x e.1) (x e.2)

def kernelEnergy (E : Finset (V × V)) (unknown fixed : V → Bool)
    (θ : ℝ) (x : V → Bool) : ℝ :=
  (∑ e ∈ E, edgeConstant unknown fixed θ e) +
  (∑ v : V, (∑ e ∈ E, edgeCoefficient unknown fixed θ e v) * bit (x v)) +
  (∑ e ∈ E, edgeInternal unknown x e)

def OriginalOptimal (E : Finset (V × V)) (unknown fixed : V → Bool)
    («λ» : ℝ) (x : V → Bool) : Prop :=
  Valid unknown fixed x ∧
  ∀ y : V → Bool, Valid unknown fixed y → originalEnergy E «λ» x ≤ originalEnergy E «λ» y

def KernelOptimal (E : Finset (V × V)) (unknown fixed : V → Bool)
    (θ : ℝ) (x : V → Bool) : Prop :=
  ∀ y : V → Bool, kernelEnergy E unknown fixed θ x ≤ kernelEnergy E unknown fixed θ y

end FiniteInput

end UnknownThresholds
-- END SHARED DEFINITIONS

namespace UnknownThresholdsChallenge

open UnknownThresholds
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem normalized_edge («λ» : ℝ) (hRatio : 0 < «λ») (s t : Bool) :
    (1 + «λ») * normalizedCost ((«λ» - 1) / («λ» + 1)) s t =
      2 * directedCost «λ» s t := by
  sorry

theorem pendant_optimal_iff {α : Type*} (base : α → ℝ) (parent : α → Bool)
    (x : α) (s : Bool) («λ» : ℝ) (hRatio : 0 < «λ») :
    (∀ y t, base x + directedCost «λ» (parent x) s ≤
      base y + directedCost «λ» (parent y) t) ↔
      (∀ y, base x ≤ base y) ∧ s = parent x := by
  sorry

theorem normalized_kernel (E : Finset (V × V)) (unknown fixed x : V → Bool) (θ : ℝ) :
    (∑ e ∈ E, normalizedCost θ (fill unknown fixed x e.1) (fill unknown fixed x e.2)) =
      kernelEnergy E unknown fixed θ x := by
  sorry

theorem kernel_optimal_iff (E : Finset (V × V)) (unknown fixed x : V → Bool)
    («λ» : ℝ) (hRatio : 0 < «λ») :
    KernelOptimal E unknown fixed ((«λ»-1)/(«λ»+1)) x ↔
      OriginalOptimal E unknown fixed «λ» (fill unknown fixed x) := by
  sorry

theorem original_optimal_lift (E : Finset (V × V)) (unknown fixed x : V → Bool)
    («λ» : ℝ) (hRatio : 0 < «λ») (hx : OriginalOptimal E unknown fixed «λ» x) :
    ∃ y : V → Bool, KernelOptimal E unknown fixed ((«λ»-1)/(«λ»+1)) y ∧
      fill unknown fixed y = x := by
  sorry

theorem dp_lower (t : CoreTree) (θ : ℝ) (x : Labels t) :
    dp t θ (rootLabel t x) ≤ energy t x θ := by
  sorry

theorem dp_attained (t : CoreTree) (θ : ℝ) (s : Bool) :
    ∃ x : Labels t, rootLabel t x = s ∧ energy t x θ = dp t θ s := by
  sorry

theorem message_difference (t : CoreTree) (θ : ℝ) :
    dp t θ true - dp t θ false = message t θ := by
  sorry

theorem possible_one_iff (t : CoreTree) (θ : ℝ) :
    Possible t θ true ↔ message t θ ≤ 0 := by
  sorry

theorem possible_zero_iff (t : CoreTree) (θ : ℝ) :
    Possible t θ false ↔ 0 ≤ message t θ := by
  sorry

theorem state_availability_monotone (t : CoreTree) (ht : Nonnegative t)
    (θ φ : ℝ) (hθφ : θ ≤ φ) :
    (Possible t φ true → Possible t θ true) ∧
      (Possible t θ false → Possible t φ false) := by
  sorry

theorem clipped_message_knots (t : CoreTree) (ht : Nonnegative t) :
    ∃ K : Finset ℝ, AffineOff (fun θ => clamp (message t θ)) K ∧ K.card ≤ 2 * count t := by
  sorry

theorem marginal_message_knots (a b : ℝ) (n : ℕ) (children : Fin n → CoreTree)
    (hchildren : ∀ i, Nonnegative (children i)) :
    ∃ K : Finset ℝ, AffineOff (message (CoreTree.node a b n children)) K ∧
      K.card ≤ 2 * ∑ i : Fin n, count (children i) := by
  sorry

theorem leave_one_out {ι : Type*} [DecidableEq ι] (s : Finset ι) (v : ι) (hv : v ∈ s)
    (f : ι → ℝ) (a b θ : ℝ) :
    (a + b*θ + ∑ i ∈ s, f i) - f v = a + b*θ + ∑ i ∈ s.erase v, f i := by
  sorry

theorem component_work_bound (m e : ℕ) (he : e ≤ m) :
    componentWork m e ≤ 26 * m * m + 8 * m := by
  sorry

end UnknownThresholdsChallenge
