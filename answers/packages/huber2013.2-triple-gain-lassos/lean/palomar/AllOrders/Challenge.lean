import Mathlib

/-! Finite linear observations and proper equidistant cluster weights. -/
namespace TripleGainAllOrders
variable {Row Par : Type*} [Fintype Par]

noncomputable def observe (coeff : Row → Par → ℝ)
    (w : Par → ℝ) (a : Row) : ℝ := by
  classical
  exact ∑ p : Par, coeff a p * w p

def AllPositive (w : Par → ℝ) : Prop :=
  ∀ p, 0 < w p

def Rich (Admissible : (Par → ℝ) → Prop) : Prop :=
  ∀ d : Par → ℝ, ∃ w : Par → ℝ,
    Admissible w ∧ Admissible (fun p => w p + d p)

theorem observe_add (coeff : Row → Par → ℝ)
    (w d : Par → ℝ) (a : Row) :
    observe coeff (fun p => w p + d p) a =
      observe coeff w a + observe coeff d a := by
  sorry

theorem observe_sub (coeff : Row → Par → ℝ)
    (w d : Par → ℝ) (a : Row) :
    observe coeff (fun p => w p - d p) a =
      observe coeff w a - observe coeff d a := by
  sorry

theorem lasso_iff_nullspace
    (coeff : Row → Par → ℝ) (observed : Finset Row)
    (Admissible : (Par → ℝ) → Prop) (hrich : Rich Admissible) :
    (∀ w z, Admissible w → Admissible z →
      (∀ a ∈ observed, observe coeff w a = observe coeff z a) →
      w = z) ↔
    (∀ d : Par → ℝ,
      (∀ a ∈ observed, observe coeff d a = 0) → d = 0) := by
  sorry

theorem positive_pair :
    Rich (AllPositive (Par := Par)) := by
  sorry

theorem positive_lasso_iff_nullspace
    (coeff : Row → Par → ℝ) (observed : Finset Row) :
    (∀ w z, AllPositive w → AllPositive z →
      (∀ a ∈ observed, observe coeff w a = observe coeff z a) →
      w = z) ↔
    (∀ d : Par → ℝ,
      (∀ a ∈ observed, observe coeff d a = 0) → d = 0) := by
  sorry

open Finset
noncomputable section
variable {X O : Type*} [Fintype X] [DecidableEq X]

def hierarchy (T : Set (Finset X)) : Prop :=
  (∀ C ∈ T, 2 ≤ C.card ∧ C ≠ univ) ∧
  ∀ C ∈ T, ∀ D ∈ T, C ⊆ D ∨ D ⊆ C ∨ Disjoint C D

def pattern (T : Set (Finset X)) (x : Finset X → ℝ) : Prop :=
  (∀ C, 0 ≤ x C) ∧ ∀ C, C ∈ T ↔ 0 < x C

def pendant (h : ℝ) (x : Finset X → ℝ) (i : X) :=
  h - ∑ C, if i ∈ C then x C else 0

def feasible (T : Set (Finset X)) (h : ℝ) (x : Finset X → ℝ) : Prop :=
  pattern T x ∧ ∀ i, 0 ≤ pendant h x i

def crossesRow (s C : Finset X) : ℝ :=
  if (s ∩ C).Nonempty ∧ (s \ C).Nonempty then 1 else 0

def cutLength (s : Finset X) (h : ℝ) (x : Finset X → ℝ) :=
  (∑ i ∈ s, pendant h x i) + ∑ C, crossesRow s C * x C

def lossRow (s C : Finset X) : ℝ :=
  ((∑ i ∈ s, if i ∈ C then (1 : ℝ) else 0) - crossesRow s C) / s.card

def slope (A : O → Finset X) (d : Finset X → ℝ) (c : ℝ) : Prop :=
  ∀ o, observe (fun j => lossRow (A j)) d o = c

def agreeAt (A : O → Finset X) (h g : ℝ) (x y : Finset X → ℝ) : Prop :=
  ∀ o, cutLength (A o) h x = cutLength (A o) g y

def collides (A : O → Finset X) (T U : Set (Finset X)) : Prop :=
  ∃ h g x y, feasible T h x ∧ feasible U g y ∧ agreeAt A h g x y

def corrals (A : O → Finset X) (T : Set (Finset X)) : Prop :=
  ∀ U, hierarchy U → collides A T U → T ⊆ U

def determines (A : O → Finset X) (T : Set (Finset X)) : Prop :=
  ∀ U, hierarchy U → collides A T U → U = T

def weightsUnique (A : O → Finset X) (T : Set (Finset X)) : Prop :=
  ∀ h g x y, feasible T h x → feasible T g y → agreeAt A h g x y → h = g ∧ x = y

def competitor (T : Set (Finset X)) (d : Finset X → ℝ) : Set (Finset X) :=
  {C | d C < 0 ∨ (d C = 0 ∧ C ∈ T)}

def allowed (T : Set (Finset X)) (d : Finset X → ℝ) : Prop :=
  (∀ C, 0 < d C → C ∈ T) ∧ hierarchy (competitor T d)

def realize (T : Set (Finset X)) (d : Finset X → ℝ) (C : Finset X) : ℝ :=
  by classical exact if C ∈ T then (if 0 < d C then d C else 1) else 0

omit [DecidableEq X] in
theorem hierarchy_sub (T U : Set (Finset X)) (h : hierarchy U) (hs : T ⊆ U) :
    hierarchy T := by
  sorry

theorem cut_formula (s : Finset X) (hs : s.Nonempty) (h : ℝ) (x : Finset X → ℝ) :
    cutLength s h x = s.card * (h - observe lossRow x s) := by
  sorry

theorem rows_iff (A : O → Finset X) (hn : ∀ o, (A o).Nonempty)
    (h g : ℝ) (x y : Finset X → ℝ) :
    agreeAt A h g x y ↔ slope A (x-y) (h-g) := by
  sorry

theorem lift_pair (A : O → Finset X) (hn : ∀ o, (A o).Nonempty)
    (T U : Set (Finset X)) (x y : Finset X → ℝ) (hx : pattern T x) (hy : pattern U y)
    (c : ℝ) (hd : slope A (x-y) c) :
    ∃ h g, feasible T h x ∧ feasible U g y ∧ agreeAt A h g x y ∧ h-g=c := by
  sorry

omit [DecidableEq X] in
theorem extract_sign (T U : Set (Finset X)) (hu : hierarchy U)
    (x y : Finset X → ℝ) (hx : pattern T x) (hy : pattern U y) :
    allowed T (x-y) ∧ competitor T (x-y) ⊆ U := by
  sorry

omit [DecidableEq X] in
theorem realize_sign (T : Set (Finset X)) (d : Finset X → ℝ) (ha : allowed T d) :
    pattern T (realize T d) ∧ pattern (competitor T d) (realize T d - d) := by
  sorry

theorem sign_collision (A : O → Finset X) (hn : ∀ o, (A o).Nonempty)
    (T : Set (Finset X)) (d : Finset X → ℝ) (c : ℝ) (ha : allowed T d)
    (he : slope A d c) : collides A T (competitor T d) := by
  sorry

theorem corral_iff (A : O → Finset X) (hn : ∀ o, (A o).Nonempty)
    (T : Set (Finset X)) :
    corrals A T ↔ ∀ d c, allowed T d → slope A d c → ∀ C, d C ≤ 0 := by
  sorry

theorem corral_weights [Nonempty O] (A : O → Finset X) (hn : ∀ o, (A o).Nonempty)
    (T : Set (Finset X)) (ht : hierarchy T) (h : corrals A T) : weightsUnique A T := by
  sorry

theorem topology_iff (A : O → Finset X) (hn : ∀ o, (A o).Nonempty)
    (T : Set (Finset X)) (ht : hierarchy T) :
    determines A T ↔ ∀ d c, allowed T d → slope A d c → d = 0 := by
  sorry

theorem strong_iff [Nonempty O] (A : O → Finset X) (hn : ∀ o, (A o).Nonempty)
    (T : Set (Finset X)) (ht : hierarchy T) :
    (determines A T ∧ weightsUnique A T) ↔ determines A T := by
  sorry

theorem weights_iff (A : O → Finset X) (hn : ∀ o, (A o).Nonempty)
    (T : Set (Finset X)) :
    weightsUnique A T ↔ ∀ d c, (∀ C ∉ T, d C = 0) → slope A d c → d = 0 ∧ c = 0 := by
  sorry

end

end TripleGainAllOrders
