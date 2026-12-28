/- Source definitions and interfaces come from the canonical modules. -/
import Mathlib

/-! Definitions for the fixed-date projection. -/
open scoped BigOperators

noncomputable section

namespace DatedProjectionChallenge

abbrev Height (α : Type*) := α → α → ℝ

structure IsTimeTree {α : Type*} (h : Height α) : Prop where
  diagonal : ∀ u, h u u = 0
  symmetric : ∀ u v, h u v = h v u
  nonnegative : ∀ u v, 0 ≤ h u v
  ultrametric : ∀ u v w, h u v ≤ max (h u w) (h w v)

def Feasible {α : Type*} (l : α → ℝ) (h : Height α) : Prop :=
  ∀ u v, u ≠ v → max (l u) (l v) ≤ h u v

noncomputable def dated {α : Type*} (l : α → ℝ) (h : Height α) : Height α := by
  classical
  exact fun u v => if u = v then 0 else max (h u v) (max (l u) (l v))

def clamp {ι : Type*} (a c : ι → ℝ) : ι → ℝ := fun i => max (a i) (c i)

def vecSq {ι : Type*} [Fintype ι] (a : ι → ℝ) : ℝ := ∑ i, (a i)^2

abbrev Mat (d : ℕ) := Matrix (Fin d) (Fin d) ℝ

def matrixSq {d : ℕ} (A : Mat d) : ℝ := ∑ i, ∑ j, (A i j)^2

noncomputable def selected {ι κ : Type*} [Fintype ι] [Fintype κ]
    (σ : ι ↪ κ) (x : EuclideanSpace ℝ κ) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 (fun i => x (σ i))

def chainCost {X : Type*} [PseudoMetricSpace X] (p : ℕ → X) (N : ℕ) : ℝ :=
  ∑ i ∈ Finset.range N, dist (p i) (p (i+1))

def spanCost (a b t : ℝ) := max (t-a) 0 - max (t-b) 0

def charge {α : Type*} [DecidableEq α] (S A : Finset α) (w : ℝ) :=
  if S ⊆ A then w else 0

def levelCost {α β : Type*} [DecidableEq α] [Fintype β] (S : β → Finset α)
    (l : α → ℝ) (w : β → ℝ) (t : ℝ) (A : Finset α) :=
  (∑ i ∈ A, (2*t-l i)) - ∑ v, charge (S v) A (w v)

def ramp (a x : ℝ) : ℝ → ℝ := {t | t ≤ x}.indicator (fun t => 2*(t-a))

def hinge (a x t : ℝ) := ramp a (max a x) t - ramp a a t

def correctedLoss {α β : Type*} [Fintype α] [Fintype β]
    (l p : α → ℝ) (a b m : β → ℝ) :=
  (∑ i, ((p i-l i)^2+(p i)^2)) -
    ∑ v, ((max (m v-a v) 0)^2-(max (m v-b v) 0)^2)

def late {α : Type*} [Fintype α] (p : α → ℝ) (t : ℝ) := Finset.univ.filter (fun i => t ≤ p i)

end DatedProjectionChallenge

open scoped BigOperators

namespace DatedProjectionChallenge

theorem dated_diagonal {α : Type*} (l : α → ℝ) (h : Height α) (u : α) :
    dated l h u u = 0 := by
  sorry

theorem dated_off_diagonal {α : Type*} (l : α → ℝ) (h : Height α)
    {u v : α} (huv : u ≠ v) :
    dated l h u v = max (h u v) (max (l u) (l v)) := by
  sorry

theorem dated_feasible {α : Type*} (l : α → ℝ) (h : Height α) :
    Feasible l (dated l h) := by
  sorry

theorem dated_extensive {α : Type*} (l : α → ℝ) (h : Height α)
    (hh : IsTimeTree h) : ∀ u v, h u v ≤ dated l h u v := by
  sorry

theorem dated_isTimeTree {α : Type*} (l : α → ℝ) (h : Height α)
    (hh : IsTimeTree h) : IsTimeTree (dated l h) := by
  sorry

theorem dated_fixed_iff {α : Type*} (l : α → ℝ) (h : Height α)
    (hdiag : ∀ u, h u u = 0) : dated l h = h ↔ Feasible l h := by
  sorry

theorem dated_idempotent {α : Type*} (l : α → ℝ) (h : Height α) :
    dated l (dated l h) = dated l h := by
  sorry

theorem dated_composition {α : Type*} (l m : α → ℝ) (h : Height α) :
    dated l (dated m h) = dated (fun u => max (l u) (m u)) h := by
  sorry

theorem dated_commute {α : Type*} (l m : α → ℝ) (h : Height α) :
    dated l (dated m h) = dated m (dated l h) := by
  sorry

theorem dated_cutoff {α : Type*} (l : α → ℝ) (h : Height α)
    {u v : α} (huv : u ≠ v) (s : ℝ) :
    dated l h u v ≤ s ↔ h u v ≤ s ∧ l u ≤ s ∧ l v ≤ s := by
  sorry

theorem dated_monotone {α : Type*} (l m : α → ℝ) (h g : Height α)
    (hlm : ∀ u, l u ≤ m u) (hhg : ∀ u v, h u v ≤ g u v) :
    ∀ u v, dated l h u v ≤ dated m g u v := by
  sorry

theorem selection_sq_le {ι κ : Type*} [Fintype ι] [Fintype κ]
    (σ : ι ↪ κ) (x y : κ → ℝ) :
    (∑ i, (x (σ i) - y (σ i))^2) ≤ ∑ j, (x j - y j)^2 := by
  sorry

theorem selected_dist_le {ι κ : Type*} [Fintype ι] [Fintype κ]
    (σ : ι ↪ κ) (x y : EuclideanSpace ℝ κ) :
    dist (selected σ x) (selected σ y) ≤ dist x y := by
  sorry

theorem chain_contraction {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (f : X → Y) (hf : ∀ x y, dist (f x) (f y) ≤ dist x y)
    (p : ℕ → X) (N : ℕ) : chainCost (f ∘ p) N ≤ chainCost p N := by
  sorry

theorem endpoint_le_chain {X : Type*} [PseudoMetricSpace X]
    (p : ℕ → X) (N : ℕ) : dist (p 0) (p N) ≤ chainCost p N := by
  sorry

theorem scalar_projection_pythagoras (a c z : ℝ) (hz : c ≤ z) :
    (max a c-a)^2 + (z-max a c)^2 ≤ (z-a)^2 := by
  sorry

theorem positive_quadratic_diagonal {d : ℕ} (A : Mat d)
    (hA : ∀ v : Fin d → ℝ, 0 ≤ ∑ i, ∑ j, v i * A i j * v j) :
    ∀ i, 0 ≤ A i i := by
  sorry

theorem integrated_diagonal_order {Ω : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) (p q : Ω → ℝ) (H : ℝ)
    (hp : MeasureTheory.Integrable p μ) (hq : MeasureTheory.Integrable q μ)
    (hpq : ∀ ω, p ω ≤ q ω) :
    H-(∫ ω, q ω ∂μ) ≤ H-(∫ ω, p ω ∂μ) := by
  sorry

theorem matrixSq_nonnegative {d : ℕ} (A : Mat d) : 0 ≤ matrixSq A := by
  sorry

theorem matrix_diagonal_sq {d : ℕ} (a : Fin d → ℝ) :
    matrixSq (Matrix.diagonal a) = vecSq a := by
  sorry

theorem diagonal_sub {d : ℕ} (a b : Fin d → ℝ) :
    Matrix.diagonal a - Matrix.diagonal b = Matrix.diagonal (fun i => a i-b i) := by
  sorry

theorem matrix_projection_pythagoras {d : ℕ} (a c : Fin d → ℝ) (B : Mat d)
    (hB : ∀ i, c i ≤ B i i) :
    vecSq (fun i => clamp a c i-a i) + matrixSq (B-Matrix.diagonal (clamp a c)) ≤
      matrixSq (B-Matrix.diagonal a) := by
  sorry

theorem matrix_eq_of_sq_sub_zero {d : ℕ} (A B : Mat d)
    (hzero : matrixSq (A-B) = 0) : A = B := by
  sorry

theorem spectral_projection_certificate {X : Type*} [MetricSpace X] {d : ℕ}
    (F : X → Mat d) (x r : X) (a c : Fin d → ℝ) (S : Set X)
    (hx : F x = Matrix.diagonal a)
    (hr : F r = Matrix.diagonal (clamp a c))
    (hcal : ∀ u, matrixSq (F u-F x) ≤ (dist x u)^2)
    (hfeasible : ∀ u ∈ S, ∀ i, c i ≤ F u i i)
    (hattain : (dist x r)^2 = vecSq (fun i => clamp a c i-a i)) :
    ∀ u ∈ S, (dist x r)^2 + matrixSq (F u-F r) ≤ (dist x u)^2 := by
  sorry

theorem spectral_unique_nearest {X : Type*} [MetricSpace X] {d : ℕ}
    (F : X → Mat d) (hF : Function.Injective F) (x r : X) (S : Set X)
    (hr : r ∈ S)
    (hcert : ∀ u ∈ S, (dist x r)^2 + matrixSq (F u-F r) ≤ (dist x u)^2) :
    (∀ u ∈ S, dist x r ≤ dist x u) ∧
      (∀ u ∈ S, dist x u ≤ dist x r → u = r) := by
  sorry

theorem bounded_linear_coefficient (K δ : ℝ)
    (h : ∀ c : ℝ, 0 ≤ c → 2*c*δ ≤ K) : δ ≤ 0 := by
  sorry

theorem ray_identity_concavity (s A B C D f g h : ℝ)
    (hray : ∀ c : ℝ, 0 ≤ c →
      A+c^2-2*c*f ≤
        (1-s)*(B+c^2-2*c*g)+s*(C+c^2-2*c*h)-s*(1-s)*D) :
    (1-s)*g+s*h ≤ f := by
  sorry

theorem concave_coordinate_feasibility (s f0 f1 fs l0 l1 : ℝ)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hc : (1-s)*f0+s*f1 ≤ fs) (h0 : l0 ≤ f0) (h1 : l1 ≤ f1) :
    (1-s)*l0+s*l1 ≤ fs := by
  sorry

theorem product_geodesic_sq (s A B : ℝ) :
    (s*A)^2+(s*B)^2 = s^2*(A^2+B^2) := by
  sorry

theorem product_distance_zero_dates (a : ℝ) (ha : 0 ≤ a) :
    Real.sqrt (a^2+0) = a := by
  sorry

theorem retraction_distance_to_fixed {X : Type*} [PseudoMetricSpace X]
    (R : X → X) (hR : ∀ x y, dist (R x) (R y) ≤ dist x y)
    (x u : X) (hu : R u = u) : dist (R x) u ≤ dist x u := by
  sorry

theorem retraction_objective {X ι : Type*} [PseudoMetricSpace X] [Fintype ι]
    (R : X → X) (hR : ∀ x y, dist (R x) (R y) ≤ dist x y)
    (x : X) (u : ι → X) (hu : ∀ i, R (u i) = u i)
    (f : ι → ℝ → ℝ) (hf : ∀ i, Monotone (f i)) :
    (∑ i, f i (dist (R x) (u i))) ≤ ∑ i, f i (dist x (u i)) := by
  sorry

theorem split_residual (x y a : ℝ) :
    max (x-a) 0 ^ 2 + max (y-a) 0 ^ 2 - max (min x y-a) 0 ^ 2 =
      max (max x y-a) 0 ^ 2 := by
  sorry

theorem span_nonnegative (a b s t : ℝ) (hab : a ≤ b) (hst : s ≤ t) :
    0 ≤ spanCost a b s ∧ spanCost a b s ≤ spanCost a b t := by
  sorry

theorem charge_bound {α : Type*} [DecidableEq α] (S A B : Finset α) (w z : ℝ)
    (hw : 0 ≤ w) (hz : w ≤ z) :
    charge S B z - charge S (A ∩ B) z ≤ charge S (A ∪ B) w - charge S A w +
      ∑ i ∈ B \ A, if i ∈ S then z-w else 0 := by
  sorry

theorem level_nested {α β : Type*} [DecidableEq α] [Fintype β] (S : β → Finset α)
    (l : α → ℝ) (w z : β → ℝ) (s t : ℝ) (A B : Finset α) (hst : s < t)
    (hw : ∀ v, 0 ≤ w v) (hz : ∀ v, w v ≤ z v)
    (path : ∀ i, (∑ v, if i ∈ S v then z v-w v else 0) ≤ t-s)
    (ha : ∀ U, levelCost S l w s A ≤ levelCost S l w s U)
    (hb : ∀ U, levelCost S l z t B ≤ levelCost S l z t U) : B ⊆ A := by
  sorry

theorem ramp_integral (a x H : ℝ) (hx : 0 ≤ x) (hxH : x ≤ H) :
    IntervalIntegrable (ramp a x) MeasureTheory.volume 0 H ∧
    (∫ t in (0:ℝ)..H, ramp a x t) = (x-a)^2-a^2 := by
  sorry

theorem hinge_integral (a x H : ℝ) (ha : 0 ≤ a) (haH : a ≤ H) (hxH : x ≤ H) :
    IntervalIntegrable (hinge a x) MeasureTheory.volume 0 H ∧
    (∫ t in (0:ℝ)..H, hinge a x t) = max (x-a) 0 ^ 2 := by
  sorry

theorem hinge_cut (a x t : ℝ) :
    hinge a x t = if t ≤ x then 2*max (t-a) 0 else 0 := by
  sorry

theorem loss_integral {α β : Type*} [DecidableEq α] [Fintype α] [Fintype β]
    (S : β → Finset α) (l p : α → ℝ) (a b m : β → ℝ) (H : ℝ)
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ H)
    (hw : ∀ v, 0 ≤ a v ∧ a v ≤ b v ∧ b v ≤ H ∧ m v ≤ H)
    (hm : ∀ v t, S v ⊆ late p t ↔ t ≤ m v) :
    IntervalIntegrable (fun t => 2 * levelCost S l (fun v => spanCost (a v) (b v) t)
        t (late p t)) MeasureTheory.volume 0 H ∧
    (∫ t in (0:ℝ)..H, 2 * levelCost S l (fun v => spanCost (a v) (b v) t) t (late p t)) =
      correctedLoss l p a b m - ∑ i, l i ^ 2 := by
  sorry

theorem schedule_optimal {α β : Type*} [DecidableEq α] [Fintype α] [Fintype β]
    (S : β → Finset α) (l p q : α → ℝ) (a b m r : β → ℝ) (H : ℝ) (hH : 0 ≤ H)
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ H) (hq : ∀ i, 0 ≤ q i ∧ q i ≤ H)
    (hw : ∀ v, 0 ≤ a v ∧ a v ≤ b v ∧ b v ≤ H ∧ m v ≤ H ∧ r v ≤ H)
    (hm : ∀ v t, S v ⊆ late p t ↔ t ≤ m v) (hr : ∀ v t, S v ⊆ late q t ↔ t ≤ r v)
    (hcut : ∀ t ∈ Set.Icc (0:ℝ) H, ∀ U,
      levelCost S l (fun v => spanCost (a v) (b v) t) t (late p t) ≤
        levelCost S l (fun v => spanCost (a v) (b v) t) t U) :
    correctedLoss l p a b m ≤ correctedLoss l q a b r := by
  sorry

theorem cut_schedule {α : Type*} [Fintype α] [DecidableEq α]
    (C : ℝ → Finset α → ℝ) (H : ℝ) (hH : 0 ≤ H)
    (hc : ∀ U, Continuous (fun t => C t U))
    (hz : ∀ U, C 0 Finset.univ ≤ C 0 U)
    (hn : ∀ s t, 0 ≤ s → s < t → t ≤ H → ∀ A B,
      (∀ U, C s A ≤ C s U) → (∀ U, C t B ≤ C t U) → B ⊆ A) :
    ∃ p : α → ℝ, (∀ i, 0 ≤ p i ∧ p i ≤ H) ∧
      ∀ t ∈ Set.Icc (0:ℝ) H, ∀ U, C t (late p t) ≤ C t U := by
  sorry

theorem joint_minimum {α β : Type*} [DecidableEq α] [Fintype α] [Fintype β]
    (S : β → Finset α) (l : α → ℝ) (a b : β → ℝ) (H : ℝ) (hH : 0 ≤ H)
    (hne : ∀ v, (S v).Nonempty) (hl : ∀ i, 0 ≤ l i)
    (hw : ∀ v, 0 ≤ a v ∧ a v ≤ b v ∧ b v ≤ H)
    (path : ∀ i t, 0 ≤ t → t ≤ H →
      (∑ v, if i ∈ S v then spanCost (a v) (b v) t else 0) = t) :
    ∃ p : α → ℝ, (∀ i, 0 ≤ p i ∧ p i ≤ H) ∧
      ∀ q : α → ℝ, (∀ i, 0 ≤ q i ∧ q i ≤ H) →
        correctedLoss l p a b (fun v => (S v).inf' (hne v) p) ≤
        correctedLoss l q a b (fun v => (S v).inf' (hne v) q) := by
  sorry

end DatedProjectionChallenge
