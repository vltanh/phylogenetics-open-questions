/- Independent statement file: imports only Mathlib. The definition block
   is copied byte-for-byte from GlobalPruning/Defs.lean. -/
-- BEGIN COPIED DEFINITIONS
import Mathlib

/-! Literal split coordinates for unrooted BHV space, with one retained taxon
chosen as an anchor. A split is its nonempty side away from that anchor.
The full cluster represents the anchor's pendant edge. Zero coordinates
identify orthant faces, so unresolved trees are included. -/
noncomputable section
namespace GlobalPruning

open scoped BigOperators

variable {α : Type*} [Fintype α] [DecidableEq α]

abbrev Weight (α : Type*) [Fintype α] [DecidableEq α] :=
  EuclideanSpace ℝ (Finset α)

def active (x : Weight α) : Finset (Finset α) :=
  Finset.univ.filter (fun s => x s ≠ 0)

def Laminar (S : Finset (Finset α)) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, a ⊆ b ∨ b ⊆ a ∨ Disjoint a b

def IsTree (x : Weight α) : Prop :=
  (∀ s, 0 ≤ x s) ∧ x ∅ = 0 ∧ Laminar (active x)

def SameOrthant (x y : Weight α) : Prop :=
  Laminar (active x ∪ active y)

/-- Standard pruning adds the lengths of all edges with the same retained split. -/
noncomputable def prune (L : Finset α) (x : Weight α) : Weight α :=
  WithLp.toLp 2 (fun t => if t.Nonempty then
    ∑ s : Finset α, if s ∩ L = t then x s else 0 else 0)

/-- Number of deleted non-anchor taxa; the anchor is retained throughout. -/
def missing (L : Finset α) : ℕ := (Finset.univ \ L).card

def fiber (S : Finset (Finset α)) (L t : Finset α) : Finset (Finset α) :=
  S.filter (fun s => s ∩ L = t)

/-- A polygonal BHV path. Each segment is contained in a common closed orthant. -/
inductive Chain : Weight α → Weight α → Type _
  | nil (x : Weight α) (hx : IsTree x) : Chain x x
  | cons {x y z : Weight α} (hx : IsTree x) (hy : IsTree y)
      (hxy : SameOrthant x y) (tail : Chain y z) : Chain x z

noncomputable def Chain.length {x y : Weight α} : Chain x y → ℝ
  | .nil _ _ => 0
  | @Chain.cons _ _ _ x y _ _ _ _ tail => dist x y + tail.length

/-- The intrinsic orthant-complex distance, defined by polygonal paths. -/
noncomputable def bhv (x y : Weight α) : ℝ :=
  sInf (Set.range (fun p : Chain x y => p.length))

/-- The retained-leaf orthant subcomplex contains only clades inside L. -/
def SupportedOn (L : Finset α) (x : Weight α) : Prop :=
  ∀ s, ¬ s ⊆ L → x s = 0

noncomputable def erase (L : Finset α) (x : Weight α) : Weight α :=
  WithLp.toLp 2 (fun s => if s ⊆ L then x s else 0)

def Chain.Confined (L : Finset α) {x y : Weight α} : Chain x y → Prop
  | .nil x _ => SupportedOn L x
  | @Chain.cons _ _ _ x _ _ _ _ _ tail => SupportedOn L x ∧ tail.Confined L

/-- Intrinsic BHV distance in the retained-leaf subcomplex itself. -/
noncomputable def retainedBhv (L : Finset α) (x y : Weight α) : ℝ :=
  sInf (Set.range (fun p : {p : Chain x y // p.Confined L} => p.val.length))

/-- All-orthant coordinate relaxation: absent target splits have target value zero. -/
def Relaxed (L : Finset α) (target : Weight α) (ε : ℝ) (x : Weight α) : Prop :=
  IsTree x ∧ ∀ t, |prune L x t - target t| ≤ ε

/-- A prescribed coordinate perturbation of the input tree. -/
def CoordinateClose (x y : Weight α) (δ : ℝ) : Prop :=
  ∀ s, |x s - y s| ≤ δ

/-- Explicit finite linear constraints within any candidate split orthant. -/
def RowsFeasible (L : Finset α) (target : Weight α) (ε : ℝ)
    (S : Finset (Finset α)) (x : Weight α) : Prop :=
  (∀ s, 0 ≤ x s) ∧ (∀ s, s ∉ S → x s = 0) ∧
    ∀ t, let r := (if t.Nonempty then ∑ s ∈ fiber S L t, x s else 0) - target t;
      -ε ≤ r ∧ r ≤ ε

/-- A chain of all possible lengths in one pruning fiber, on m+3 total taxa. -/
def ladder (m : ℕ) : Finset (Finset (Fin (m + 2))) :=
  (Finset.univ : Finset (Fin (m + 1))).image
    (fun j => Finset.Iic (j.castSucc : Fin (m + 2)))

def ladderRetained (m : ℕ) : Finset (Fin (m + 2)) :=
  {0, Fin.last (m + 1)}

noncomputable def indicator (S : Finset (Finset α)) : Weight α :=
  WithLp.toLp 2 (fun s => if s ∈ S then 1 else 0)

def localSupport : Finset (Finset (Fin 3)) :=
  {{0}, {1}, {2}, {0, 1}, Finset.univ}

noncomputable def localBase : Weight (Fin 3) := indicator localSupport

noncomputable def localPerturbed : Weight (Fin 3) :=
  WithLp.toLp 2 (fun s => if s ∈ localSupport then
    if s ∈ ladder 1 then (7 / 6 : ℝ) else 1 else 0)

end GlobalPruning
-- END COPIED DEFINITIONS

namespace GlobalPruning
open scoped BigOperators
variable {α : Type*} [Fintype α] [DecidableEq α]

@[simp] theorem mem_active (x : Weight α) (s : Finset α) :
    s ∈ active x ↔ x s ≠ 0 := by simp [active]

 theorem laminar_subset {S T : Finset (Finset α)} (hT : Laminar T) (hST : S ⊆ T) :
    Laminar S := by
  intro a ha b hb
  exact hT a (hST ha) b (hST hb)

 theorem laminar_intersection {S : Finset (Finset α)} (hS : Laminar S) (L : Finset α) :
    Laminar (S.image (fun s => s ∩ L)) := by
  intro a ha b hb
  obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hb
  rcases hS s hs t ht with h | h | h
  · exact Or.inl (Finset.inter_subset_inter h (Finset.Subset.refl _))
  · exact Or.inr (Or.inl (Finset.inter_subset_inter h (Finset.Subset.refl _)))
  · exact Or.inr (Or.inr (h.mono Finset.inter_subset_left Finset.inter_subset_left))

@[simp] theorem prune_empty (L : Finset α) (x : Weight α) : prune L x ∅ = 0 := by
  simp [prune]

 theorem prune_nonnegative (L : Finset α) {x : Weight α}
    (hx : ∀ s, 0 ≤ x s) : ∀ t, 0 ≤ prune L x t := by
  intro t
  simp only [prune, PiLp.toLp_apply]
  split_ifs
  · exact Finset.sum_nonneg (fun s _ => by split_ifs <;> simp_all)
  · exact le_rfl

 theorem active_prune_subset (L : Finset α) (x : Weight α) :
    active (prune L x) ⊆ (active x).image (fun s => s ∩ L) := by
  intro t ht
  have ht0 : prune L x t ≠ 0 := (mem_active _ _).mp ht
  have htn : t.Nonempty := by
    by_contra h
    simp [prune, h] at ht0
  have hsum : (∑ s : Finset α, if s ∩ L = t then x s else 0) ≠ 0 := by
    simpa [prune, htn] using ht0
  obtain ⟨s, _, hs⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum
  by_cases he : s ∩ L = t
  · exact Finset.mem_image.mpr ⟨s, (mem_active _ _).mpr (by simpa [he] using hs), he⟩
  · simp [he] at hs

 theorem prune_isTree (L : Finset α) {x : Weight α} (hx : IsTree x) :
    IsTree (prune L x) := by
  exact ⟨prune_nonnegative L hx.1, prune_empty L x,
    laminar_subset (laminar_intersection hx.2.2 L) (active_prune_subset L x)⟩

 theorem prune_sameOrthant (L : Finset α) {x y : Weight α}
    (hxy : SameOrthant x y) : SameOrthant (prune L x) (prune L y) := by
  apply laminar_subset (laminar_intersection hxy L)
  intro s hs
  rcases Finset.mem_union.mp hs with hx | hy
  · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp (active_prune_subset L x hx)
    exact Finset.mem_image.mpr ⟨t, Finset.mem_union_left _ ht, rfl⟩
  · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp (active_prune_subset L y hy)
    exact Finset.mem_image.mpr ⟨t, Finset.mem_union_right _ ht, rfl⟩

/-- Pruning is applied to every vertex, retaining every topology change. -/
noncomputable def Chain.pruned (L : Finset α) {x y : Weight α} (p : Chain x y) :
    Chain (prune L x) (prune L y) := by
  induction p with
  | nil x hx => exact .nil _ (prune_isTree L hx)
  | cons hx hy hxy p ih =>
    exact .cons (prune_isTree L hx) (prune_isTree L hy) (prune_sameOrthant L hxy) ih

end GlobalPruning

namespace GlobalPruningChallenge
open GlobalPruning
open scoped BigOperators
variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Lemma 2: pruning fibers are chains. -/
theorem fiber_comparable {S : Finset (Finset α)} (hS : Laminar S)
    {L t a b : Finset α} (ht : t.Nonempty)
    (ha : a ∈ fiber S L t) (hb : b ∈ fiber S L t) : a ⊆ b ∨ b ⊆ a := by
  sorry

/-- Lemma 2: at most m+1 source edges. -/
theorem fiber_card_le {S : Finset (Finset α)} (hS : Laminar S)
    (L t : Finset α) (ht : t.Nonempty) :
    (fiber S L t).card ≤ missing L + 1 := by
  sorry

/-- Lemma 4: sharp orthant operator bound. -/
theorem prune_norm_le {S : Finset (Finset α)} (hS : Laminar S)
    (L : Finset α) (v : Weight α) (hv : ∀ s, s ∉ S → v s = 0) :
    ‖prune L v‖ ≤ Real.sqrt (missing L + 1) * ‖v‖ := by
  sorry

/-- Lemma 4: arbitrary segment endpoint differences. -/
theorem prune_segment_le (L : Finset α) {x y : Weight α}
    (hxy : SameOrthant x y) :
    dist (prune L x) (prune L y) ≤ Real.sqrt (missing L + 1) * dist x y := by
  sorry

/-- Theorem 1: every polygonal path. -/
theorem chain_pruned_length_le (L : Finset α) {x y : Weight α} (p : Chain x y) :
    (p.pruned L).length ≤ Real.sqrt (missing L + 1) * p.length := by
  sorry

/-- Theorem 1: ambient path infimum. -/
theorem global_pruning_lipschitz (L : Finset α) {x y : Weight α}
    (hx : IsTree x) (hy : IsTree y) :
    bhv (prune L x) (prune L y) ≤ Real.sqrt (missing L + 1) * bhv x y := by
  sorry

/-- Lemma 3: literal retained subcomplex isometry. -/
theorem retained_isometry (L : Finset α) {x y : Weight α}
    (hx : IsTree x) (hy : IsTree y) (hxL : SupportedOn L x) (hyL : SupportedOn L y) :
    retainedBhv L x y = bhv x y := by
  sorry

/-- Theorem 1: intrinsic reduced BHV distance. -/
theorem retained_pruning_lipschitz (L : Finset α) {x y : Weight α}
    (hx : IsTree x) (hy : IsTree y) :
    retainedBhv L (prune L x) (prune L y) ≤
      Real.sqrt (missing L + 1) * bhv x y := by
  sorry

/-- Theorem 1: equality examples for every m. -/
theorem sharp_family (m : ℕ) :
    let L := ladderRetained m
    let x := indicator (ladder m)
    IsTree x ∧ missing L = m ∧
      bhv x 0 = Real.sqrt (m + 1) ∧
      bhv (prune L x) 0 = m + 1 := by
  sorry

/-- Theorem 1: no smaller universal constant. -/
theorem sharp_factor (m : ℕ) (C : ℝ)
    (hC : ∀ (x y : Weight (Fin (m + 2))), IsTree x → IsTree y →
      bhv (prune (ladderRetained m) x) (prune (ladderRetained m) y) ≤ C * bhv x y) :
    Real.sqrt (m + 1) ≤ C := by
  sorry

/-- Proposition 5: exact zero tolerance. -/
theorem relaxed_zero_iff (L : Finset α) (target x : Weight α) :
    Relaxed L target 0 x ↔ IsTree x ∧ prune L x = target := by
  sorry

/-- Proposition 5: nesting. -/
theorem relaxed_monotone (L : Finset α) (target x : Weight α) {ε δ : ℝ}
    (h : ε ≤ δ) : Relaxed L target ε x → Relaxed L target δ x := by
  sorry

/-- Proposition 5: global target perturbation. -/
theorem relaxed_target_stability (L : Finset α) {target target' x : Weight α}
    {ε δ : ℝ} (h : Relaxed L target ε x) (hδ : CoordinateClose target target' δ) :
    Relaxed L target' (ε + δ) x := by
  sorry

/-- Proposition 5: all-radius neighborhood bound. -/
theorem neighborhood_in_relaxation (L : Finset α) {target x y : Weight α}
    {r : ℝ} (hx : IsTree x) (hy : IsTree y) (hyt : prune L y = target)
    (hxy : bhv x y ≤ r) :
    Relaxed L target (Real.sqrt (missing L + 1) * r) x := by
  sorry

/-- Proposition 5: candidate rejection certificate. -/
theorem residual_certificate (L : Finset α) {target x y : Weight α}
    (hx : IsTree x) (hy : IsTree y) (hyt : prune L y = target)
    (t : Finset α) :
    |prune L x t - target t| / Real.sqrt (missing L + 1) ≤ bhv x y := by
  sorry

/-- Proposition 5: extension pair distance certificate. -/
theorem fiber_distance_certificate (L : Finset α) {x y t u : Weight α}
    (hx : IsTree x) (hy : IsTree y) (hxt : prune L x = t) (hyu : prune L y = u) :
    bhv t u / Real.sqrt (missing L + 1) ≤ bhv x y := by
  sorry

/-- Proposition 6: exact all-orthant linear systems. -/
theorem relaxed_iff_finite_lp (L : Finset α) (target x : Weight α) (ε : ℝ) :
    Relaxed L target ε x ↔
      ∃ S : Finset (Finset α), Laminar S ∧ ∅ ∉ S ∧ RowsFeasible L target ε S x := by
  sorry

/-- Proposition 6: arbitrary finite common-anchor profiles. -/
theorem simultaneous_relaxation_iff_lp {ι : Type*} [Fintype ι]
    (L : ι → Finset α) (target : ι → Weight α) (x : Weight α) (ε : ℝ) :
    (IsTree x ∧ ∀ i t, |prune (L i) x t - target i t| ≤ ε) ↔
      ∃ S : Finset (Finset α), Laminar S ∧ ∅ ∉ S ∧
        (∀ s, 0 ≤ x s) ∧ (∀ s, s ∉ S → x s = 0) ∧
        ∀ i t, let r :=
          (if t.Nonempty then ∑ s ∈ fiber S (L i) t, x s else 0) - target i t;
          -ε ≤ r ∧ r ≤ ε := by
  sorry

/-- Section 5: explicit logarithmic-factor obstruction. -/
theorem sixty_four_taxon_witness :
    IsTree (indicator (ladder 61)) ∧
      bhv (prune (ladderRetained 61) (indicator (ladder 61))) 0 >
        6 * bhv (indicator (ladder 61)) 0 := by
  sorry

/-- Proposition 7: exact positive binary four-taxon distance. -/
theorem local_distance : bhv localBase localPerturbed = Real.sqrt 2 / 6 := by
  sorry

/-- Proposition 7: all projected coordinate residuals. -/
theorem local_residual_formula (t : Finset (Fin 3)) :
    prune (ladderRetained 1) localPerturbed t -
      prune (ladderRetained 1) localBase t =
      if t = {0} then (1 / 3 : ℝ) else 0 := by
  sorry

/-- Proposition 7: attained residual 1/3. -/
theorem local_projected_residual :
    |prune (ladderRetained 1) localPerturbed {0} -
      prune (ladderRetained 1) localBase {0}| = (1 / 3 : ℝ) := by
  sorry

/-- Proposition 7: target lengths 2,1,1. -/
theorem local_target_formula (t : Finset (Fin 3)) :
    prune (ladderRetained 1) localBase t =
      if t = {0} then 2 else
      if t = {2} ∨ t = ladderRetained 1 then 1 else 0 := by
  sorry

/-- Proposition 7: small-radius inclusion counterexample. -/
theorem local_neighborhood_obstruction :
    IsTree localBase ∧ IsTree localPerturbed ∧ SameOrthant localBase localPerturbed ∧
      bhv localBase localPerturbed < (1 / 4 : ℝ) ∧
      ¬ Relaxed (ladderRetained 1) (prune (ladderRetained 1) localBase)
          (1 / 4 : ℝ) localPerturbed ∧
      (∀ t, prune (ladderRetained 1) localBase t ≠ 0 →
        2 * (1 / 4 : ℝ) < prune (ladderRetained 1) localBase t) := by
  sorry

end GlobalPruningChallenge
