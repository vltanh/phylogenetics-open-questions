import Mathlib

/-!
Finite-set specification of the counting identities in Bansal--Dong--Fernandez-
Baca (2011), Section 7. Internal vertices and leaf vertices are distinct types.
The theorems in Sparse prove that the dense formulas equal the formulas that
visit internal children only. No counting-equivalence proposition is assumed.
The interpretation of the dense formulas as rooted-tree triplet counts is the
published background stated explicitly in the paper.
-/
namespace TripletDistanceChallenge
open scoped BigOperators

variable {L I J : Type*} [DecidableEq L] [DecidableEq I] [DecidableEq J]

def mass (w : L → ℚ) (s : Finset L) : ℚ := ∑ x ∈ s, w x

def pair2 (w : L → ℚ) (s : Finset L) : ℚ :=
  mass w s ^ 2 - mass (fun x => w x ^ 2) s

structure ChildSet (I L : Type*) where
  internal : Finset I
  leaves : Finset L

def nodeCluster (C : I → Finset L) : Sum I L → Finset L
  | .inl i => C i
  | .inr x => {x}

def childSum (K : ChildSet I L) (f : Sum I L → ℚ) : ℚ :=
  (∑ i ∈ K.internal, f (.inl i)) + ∑ x ∈ K.leaves, f (.inr x)

def denseGamma2 (w : L → ℚ) (C : I → Finset L) (K : ChildSet I L)
    (X Y : Finset L) : ℚ :=
  pair2 w X * mass w Y -
  mass w Y * childSum K (fun a => pair2 w (X ∩ nodeCluster C a)) -
  2 * childSum K (fun a =>
    mass w (X ∩ nodeCluster C a) * mass w (Y ∩ nodeCluster C a) *
      (mass w X - mass w (X ∩ nodeCluster C a)))

def sparseGamma2 (w : L → ℚ) (C : I → Finset L) (K : ChildSet I L)
    (X Y : Finset L) : ℚ :=
  pair2 w X * mass w Y -
  mass w Y * (∑ a ∈ K.internal, pair2 w (X ∩ C a)) -
  2 * ∑ a ∈ K.internal,
    mass w (X ∩ C a) * mass w (Y ∩ C a) * (mass w X - mass w (X ∩ C a))

def densePair2 (w : L → ℚ) (C : I → Finset L) (D : J → Finset L)
    (K : ChildSet I L) (H : ChildSet J L) (U V : Finset L) : ℚ :=
  pair2 w (U ∩ V) -
  childSum K (fun a => pair2 w (nodeCluster C a ∩ V)) -
  childSum H (fun b => pair2 w (U ∩ nodeCluster D b)) +
  childSum K (fun a => childSum H (fun b =>
    pair2 w (nodeCluster C a ∩ nodeCluster D b)))

def sparsePair2 (w : L → ℚ) (C : I → Finset L) (D : J → Finset L)
    (K : ChildSet I L) (H : ChildSet J L) (U V : Finset L) : ℚ :=
  pair2 w (U ∩ V) -
  (∑ a ∈ K.internal, pair2 w (C a ∩ V)) -
  (∑ b ∈ H.internal, pair2 w (U ∩ D b)) +
  ∑ a ∈ K.internal, ∑ b ∈ H.internal, pair2 w (C a ∩ D b)

def denseMixed2 (w : L → ℚ) (C : I → Finset L) (D : J → Finset L)
    (K : ChildSet I L) (H : ChildSet J L) (U V : Finset L) : ℚ :=
  denseGamma2 w D H (U ∩ V) (V \ U) -
  childSum K (fun a => denseGamma2 w D H (nodeCluster C a ∩ V) (V \ U))

def sparseMixed2 (w : L → ℚ) (C : I → Finset L) (D : J → Finset L)
    (K : ChildSet I L) (H : ChildSet J L) (U V : Finset L) : ℚ :=
  sparseGamma2 w D H (U ∩ V) (V \ U) -
  ∑ a ∈ K.internal, sparseGamma2 w D H (C a ∩ V) (V \ U)

def atomTable [Fintype L] (p : L → I) (q : L → J) (f : L → ℚ)
    (a : I) (b : J) : ℚ :=
  ∑ x, if p x = a then (if q x = b then f x else 0) else 0

def zetaTable [Fintype I] [Fintype J] (g : I → ℚ) (h : J → ℚ)
    (A : I → J → ℚ) : ℚ := ∑ a, g a * ∑ b, h b * A a b

def internalChildren [Fintype I] (root : I) (parent : I → I) (u : I) : Finset I :=
  (Finset.univ.erase root).filter fun a => parent a = u

def loopCharge [Fintype I] [Fintype J] (d : I → ℕ) (e : J → ℕ) : ℕ :=
  ∑ u, ∑ v, (1 + d u) * (1 + e v)

end TripletDistanceChallenge

namespace TripletDistanceChallenge
open scoped BigOperators
variable {L I J : Type*} [DecidableEq L] [DecidableEq I] [DecidableEq J]

@[simp] theorem mass_empty (w : L → ℚ) : mass w ∅ = 0 := by simp [mass]
@[simp] theorem mass_singleton (w : L → ℚ) (a : L) : mass w {a} = w a := by
  simp [mass]
@[simp] theorem pair2_empty (w : L → ℚ) : pair2 w ∅ = 0 := by simp [pair2]
@[simp] theorem pair2_singleton (w : L → ℚ) (a : L) : pair2 w {a} = 0 := by
  simp [pair2]

theorem pair2_subset_singleton (w : L → ℚ) (s : Finset L) (a : L)
    (h : s ⊆ {a}) : pair2 w s = 0 := by
  rcases Finset.subset_singleton_iff.mp h with rfl | rfl <;> simp

@[simp] theorem pair2_inter_singleton (w : L → ℚ) (s : Finset L) (a : L) :
    pair2 w (s ∩ {a}) = 0 :=
  pair2_subset_singleton w _ a Finset.inter_subset_right

@[simp] theorem pair2_singleton_inter (w : L → ℚ) (a : L) (s : Finset L) :
    pair2 w ({a} ∩ s) = 0 :=
  pair2_subset_singleton w _ a Finset.inter_subset_left

theorem singleton_cross_zero (w : L → ℚ) (X Y : Finset L)
    (h : Disjoint X Y) (a : L) :
    mass w (X ∩ {a}) * mass w (Y ∩ {a}) = 0 := by
  by_cases hx : a ∈ X
  · have hy : a ∉ Y := fun hy => (Finset.disjoint_left.mp h) hx hy
    simp [Finset.inter_singleton, hx, hy]
  · simp [Finset.inter_singleton, hx]

theorem gamma2_sparse (w : L → ℚ) (C : I → Finset L) (K : ChildSet I L)
    (X Y : Finset L) (h : Disjoint X Y) :
    denseGamma2 w C K X Y = sparseGamma2 w C K X Y := by
  have hz (a : L) : mass w (X ∩ {a}) * mass w (Y ∩ {a}) *
      (mass w X - mass w (X ∩ {a})) = 0 := by
    rw [singleton_cross_zero w X Y h a, zero_mul]
  simp [denseGamma2, sparseGamma2, childSum, nodeCluster, hz]

theorem singleton_inter_factor_zero (w : L → ℚ) (a : L) (B : Finset L) :
    mass w ({a} ∩ B) * (mass w {a} - mass w ({a} ∩ B)) = 0 := by
  by_cases h : a ∈ B <;> simp [Finset.singleton_inter, h]

@[simp] theorem gamma2_singleton (w : L → ℚ) (C : I → Finset L)
    (K : ChildSet I L) (a : L) (Y : Finset L) :
    denseGamma2 w C K {a} Y = 0 := by
  have hz (b : Sum I L) :
      mass w ({a} ∩ nodeCluster C b) * mass w (Y ∩ nodeCluster C b) *
      (mass w {a} - mass w ({a} ∩ nodeCluster C b)) = 0 := by
    calc
      _ = (mass w ({a} ∩ nodeCluster C b) *
          (mass w {a} - mass w ({a} ∩ nodeCluster C b))) *
          mass w (Y ∩ nodeCluster C b) := by ring
      _ = 0 := by rw [singleton_inter_factor_zero]; simp
  simp only [denseGamma2, childSum, pair2_singleton, pair2_singleton_inter, hz,
    Finset.sum_const_zero, add_zero, mul_zero, zero_mul, sub_zero]

@[simp] theorem gamma2_empty (w : L → ℚ) (C : I → Finset L)
    (K : ChildSet I L) (Y : Finset L) : denseGamma2 w C K ∅ Y = 0 := by
  simp [denseGamma2, childSum]

theorem gamma2_subset_singleton (w : L → ℚ) (C : I → Finset L)
    (K : ChildSet I L) (X Y : Finset L) (a : L) (h : X ⊆ {a}) :
    denseGamma2 w C K X Y = 0 := by
  rcases Finset.subset_singleton_iff.mp h with rfl | rfl <;> simp

theorem pair2_sparse (w : L → ℚ) (C : I → Finset L) (D : J → Finset L)
    (K : ChildSet I L) (H : ChildSet J L) (U V : Finset L) :
    densePair2 w C D K H U V = sparsePair2 w C D K H U V := by
  simp [densePair2, sparsePair2, childSum, nodeCluster]

theorem disjoint_inter_sdiff_of_subset (A U V : Finset L) (h : A ⊆ U) :
    Disjoint (A ∩ V) (V \ U) := by
  apply Finset.disjoint_left.mpr
  intro x hx hy
  exact (Finset.mem_sdiff.mp hy).2 (h (Finset.mem_inter.mp hx).1)

theorem mixed2_sparse (w : L → ℚ) (C : I → Finset L) (D : J → Finset L)
    (K : ChildSet I L) (H : ChildSet J L) (U V : Finset L)
    (hsub : ∀ a ∈ K.internal, C a ⊆ U) :
    denseMixed2 w C D K H U V = sparseMixed2 w C D K H U V := by
  have hroot := disjoint_inter_sdiff_of_subset U U V (fun _ h => h)
  have hchild (a : I) (ha : a ∈ K.internal) :=
    disjoint_inter_sdiff_of_subset (C a) U V (hsub a ha)
  have hz (x : L) : denseGamma2 w D H ({x} ∩ V) (V \ U) = 0 :=
    gamma2_subset_singleton w D H _ _ x Finset.inter_subset_left
  unfold denseMixed2 sparseMixed2
  rw [gamma2_sparse w D H _ _ hroot]
  congr 1
  simp only [childSum, nodeCluster, hz, Finset.sum_const_zero, add_zero]
  apply Finset.sum_congr rfl
  intro a ha
  exact gamma2_sparse w D H _ _ (hchild a ha)

/-- The complete new evaluation transformation, before summing over vertex pairs. -/
theorem sparse_counting_transformation (w : L → ℚ)
    (C : I → Finset L) (D : J → Finset L)
    (K : ChildSet I L) (H : ChildSet J L) (U V : Finset L)
    (hC : ∀ a ∈ K.internal, C a ⊆ U)
    (hD : ∀ b ∈ H.internal, D b ⊆ V) :
    (densePair2 w C D K H U V,
      denseMixed2 w C D K H U V,
      denseMixed2 w D C H K V U) =
    (sparsePair2 w C D K H U V,
      sparseMixed2 w C D K H U V,
      sparseMixed2 w D C H K V U) := by
  rw [pair2_sparse, mixed2_sparse w C D K H U V hC,
    mixed2_sparse w D C H K V U hD]

end TripletDistanceChallenge

namespace TripletDistanceChallenge
open scoped BigOperators

variable {L I J : Type*} [Fintype L] [Fintype I] [Fintype J]
  [DecidableEq L] [DecidableEq I] [DecidableEq J]

theorem sum_weighted_fibres (p : L → I) (f : L → ℚ) (g : I → ℚ) :
    (∑ a, g a * ∑ x, if p x = a then f x else 0) = ∑ x, g (p x) * f x := by
  simp_rw [Finset.mul_sum, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x hx
  simp [eq_comm]

theorem double_zeta_atoms (p : L → I) (q : L → J) (f : L → ℚ)
    (g : I → ℚ) (h : J → ℚ) :
    zetaTable g h (atomTable p q f) = ∑ x, g (p x) * h (q x) * f x := by
  have inner (a : I) :
      (∑ b, h b * atomTable p q f a b) =
      ∑ x, h (q x) * (if p x = a then f x else 0) := by
    have reorder (x : L) (b : J) :
        (if p x = a then (if q x = b then f x else 0) else 0) =
        (if q x = b then (if p x = a then f x else 0) else 0) := by
      split_ifs <;> rfl
    simp only [atomTable, reorder]
    exact sum_weighted_fibres q (fun x => if p x = a then f x else 0) h
  unfold zetaTable
  simp_rw [inner, mul_ite, mul_zero]
  rw [sum_weighted_fibres p (fun x => h (q x) * f x) g]
  apply Finset.sum_congr rfl
  intro x hx
  ring

/-- Apply this with ancestor indicators and powers 1 and 2 of the leaf weights. -/
theorem subtree_intersection_from_parents (p : L → I) (q : L → J)
    (A : I → Prop) (B : J → Prop) [DecidablePred A] [DecidablePred B]
    (f : L → ℚ) :
    zetaTable (fun a => if A a then 1 else 0)
      (fun b => if B b then 1 else 0) (atomTable p q f) =
    ∑ x, if A (p x) ∧ B (q x) then f x else 0 := by
  rw [double_zeta_atoms]
  apply Finset.sum_congr rfl
  intro x hx
  split_ifs <;> simp_all

theorem internal_child_sum (root : I) (parent : I → I) :
    (∑ u, (internalChildren root parent u).card) = Fintype.card I - 1 := by
  have h := Finset.sum_card_fiberwise_eq_card_filter
    (Finset.univ.erase root) (Finset.univ : Finset I) parent
  simpa [internalChildren] using h

theorem loop_charge_product (d : I → ℕ) (e : J → ℕ) :
    loopCharge d e =
      (Fintype.card I + ∑ u, d u) * (Fintype.card J + ∑ v, e v) := by
  rw [loopCharge, ← Fintype.sum_mul_sum]
  simp [Finset.sum_add_distrib]

theorem internal_loop_charge (root1 : I) (root2 : J)
    (p : I → I) (q : J → J) :
    loopCharge (fun u => (internalChildren root1 p u).card)
      (fun v => (internalChildren root2 q v).card) =
    (2 * Fintype.card I - 1) * (2 * Fintype.card J - 1) := by
  have hi : 0 < Fintype.card I := Fintype.card_pos_iff.mpr ⟨root1⟩
  have hj : 0 < Fintype.card J := Fintype.card_pos_iff.mpr ⟨root2⟩
  rw [loop_charge_product, internal_child_sum, internal_child_sum]
  have ei : Fintype.card I + (Fintype.card I - 1) = 2 * Fintype.card I - 1 := by omega
  have ej : Fintype.card J + (Fintype.card J - 1) = 2 * Fintype.card J - 1 := by omega
  rw [ei, ej]

theorem internal_loop_bound (root1 : I) (root2 : J)
    (p : I → I) (q : J → J) :
    loopCharge (fun u => (internalChildren root1 p u).card)
      (fun v => (internalChildren root2 q v).card) ≤
      4 * Fintype.card I * Fintype.card J := by
  rw [internal_loop_charge root1 root2 p q]
  calc
    _ ≤ (2 * Fintype.card I) * (2 * Fintype.card J) :=
      Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _)
    _ = _ := by ring

end TripletDistanceChallenge

namespace TripletDistanceChallenge
open scoped BigOperators
variable {L : Type*} [DecidableEq L]

/-- `pair2` counts ordered pairs of distinct labels with product weights. -/
theorem pair2_ordered (w : L → ℚ) (s : Finset L) :
    pair2 w s = ∑ a ∈ s, ∑ b ∈ s, if a ≠ b then w a * w b else 0 := by
  have pointwise (a b : L) :
      w a * w b = (if a = b then w a ^ 2 else 0) +
        (if a ≠ b then w a * w b else 0) := by
    by_cases h : a = b
    · subst b; simp [pow_two]
    · simp [h]
  have square : mass w s ^ 2 =
      mass (fun a => w a ^ 2) s +
      ∑ a ∈ s, ∑ b ∈ s, if a ≠ b then w a * w b else 0 := by
    calc
      _ = ∑ a ∈ s, ∑ b ∈ s,
          ((if a = b then w a ^ 2 else 0) +
            (if a ≠ b then w a * w b else 0)) := by
        rw [pow_two, mass, Finset.sum_mul_sum]
        apply Finset.sum_congr rfl
        intro a ha
        apply Finset.sum_congr rfl
        intro b hb
        exact pointwise a b
      _ = _ := by simp [Finset.sum_add_distrib, mass, eq_comm]
  unfold pair2
  rw [square]
  ring

/-- The mixed-count formula extends from cardinalities by product weighting. -/
theorem weighted_singleton_elision (w : L → ℚ) (X Y : Finset L)
    (h : Disjoint X Y) (a : L) :
    mass w Y * pair2 w (X ∩ {a}) +
      2 * mass w (X ∩ {a}) * mass w (Y ∩ {a}) *
        (mass w X - mass w (X ∩ {a})) = 0 := by
  rw [pair2_inter_singleton]
  have hz := singleton_cross_zero w X Y h a
  calc
    _ = 2 * (mass w (X ∩ {a}) * mass w (Y ∩ {a})) *
        (mass w X - mass w (X ∩ {a})) := by ring
    _ = 0 := by rw [hz]; ring

end TripletDistanceChallenge

namespace TripletDistanceChallenge
open scoped BigOperators
variable {L I J : Type*} [Fintype L] [Fintype I] [Fintype J]
  [DecidableEq L] [DecidableEq I] [DecidableEq J]

def sharedDense2 (w : L → ℚ) (C : I → Finset L) (D : J → Finset L)
    (K : I → ChildSet I L) (H : J → ChildSet J L) : ℚ :=
  ∑ u, ∑ v, densePair2 w C D (K u) (H v) (C u) (D v) *
    mass w (Finset.univ \ (C u ∪ D v))

def sharedSparse2 (w : L → ℚ) (C : I → Finset L) (D : J → Finset L)
    (K : I → ChildSet I L) (H : J → ChildSet J L) : ℚ :=
  ∑ u, ∑ v, sparsePair2 w C D (K u) (H v) (C u) (D v) *
    mass w (Finset.univ \ (C u ∪ D v))

def mixedDense2 (w : L → ℚ) (C : I → Finset L) (D : J → Finset L)
    (K : I → ChildSet I L) (H : J → ChildSet J L) : ℚ :=
  ∑ u, ∑ v, denseMixed2 w C D (K u) (H v) (C u) (D v)

def mixedSparse2 (w : L → ℚ) (C : I → Finset L) (D : J → Finset L)
    (K : I → ChildSet I L) (H : J → ChildSet J L) : ℚ :=
  ∑ u, ∑ v, sparseMixed2 w C D (K u) (H v) (C u) (D v)

theorem shared_total_sparse (w : L → ℚ)
    (C : I → Finset L) (D : J → Finset L)
    (K : I → ChildSet I L) (H : J → ChildSet J L) :
    sharedDense2 w C D K H = sharedSparse2 w C D K H := by
  simp only [sharedDense2, sharedSparse2, pair2_sparse]

theorem mixed_total_sparse (w : L → ℚ)
    (C : I → Finset L) (D : J → Finset L)
    (K : I → ChildSet I L) (H : J → ChildSet J L)
    (hC : ∀ u a, a ∈ (K u).internal → C a ⊆ C u) :
    mixedDense2 w C D K H = mixedSparse2 w C D K H := by
  unfold mixedDense2 mixedSparse2
  apply Finset.sum_congr rfl
  intro u hu
  apply Finset.sum_congr rfl
  intro v hv
  exact mixed2_sparse w C D (K u) (H v) (C u) (D v) (hC u)

/-- The exact parametric-distance expression from the published decomposition
is preserved, for every penalty and every finite weighted input cluster system. -/
theorem parametric_sparse (w : L → ℚ)
    (C : I → Finset L) (D : J → Finset L)
    (K : I → ChildSet I L) (H : J → ChildSet J L)
    (hC : ∀ u a, a ∈ (K u).internal → C a ⊆ C u)
    (hD : ∀ v b, b ∈ (H v).internal → D b ⊆ D v)
    (resolvedFirst2 penalty : ℚ) :
    resolvedFirst2 - sharedDense2 w C D K H +
        (penalty - 1) * mixedDense2 w C D K H +
        penalty * mixedDense2 w D C H K =
    resolvedFirst2 - sharedSparse2 w C D K H +
        (penalty - 1) * mixedSparse2 w C D K H +
        penalty * mixedSparse2 w D C H K := by
  rw [shared_total_sparse, mixed_total_sparse w C D K H hC,
    mixed_total_sparse w D C H K hD]

theorem all_three_passes_bound (root1 : I) (root2 : J)
    (p : I → I) (q : J → J) :
    3 * loopCharge (fun u => (internalChildren root1 p u).card)
      (fun v => (internalChildren root2 q v).card) ≤
      12 * Fintype.card I * Fintype.card J := by
  have h := internal_loop_bound root1 root2 p q
  calc
    _ ≤ 3 * (4 * Fintype.card I * Fintype.card J) := Nat.mul_le_mul_left 3 h
    _ = _ := by ring

end TripletDistanceChallenge
