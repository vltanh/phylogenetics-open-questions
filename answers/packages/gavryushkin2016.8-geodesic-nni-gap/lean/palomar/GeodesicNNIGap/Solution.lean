import Mathlib

noncomputable section

namespace GeodesicNNIGapChallenge

/- Module Spectral.lean -/
/-! Projector identities and the Frobenius norm. -/

open scoped BigOperators



abbrev Mat (d : ℕ) := Matrix (Fin d) (Fin d) ℝ

def vecDot {d : ℕ} (u v : Fin d → ℝ) : ℝ := ∑ i, u i * v i

def outer {d : ℕ} (u : Fin d → ℝ) : Mat d := fun i j => u i * u j

def frob {d : ℕ} (A B : Mat d) : ℝ := ∑ i, ∑ j, A i j * B i j

def featureSum {d k : ℕ} (a : Fin k → ℝ) (P : Fin k → Mat d) : Mat d :=
  ∑ i, a i • P i

def flatten {d : ℕ} (A : Mat d) : EuclideanSpace ℝ (Fin d × Fin d) :=
  WithLp.toLp 2 (fun p => A p.1 p.2)

private theorem frob_comm {d : ℕ} (A B : Mat d) : frob A B = frob B A := by
  simp only [frob]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  ring

private theorem frob_add_left {d : ℕ} (A B C : Mat d) :
    frob (A + B) C = frob A C + frob B C := by
  simp [frob, add_mul, Finset.sum_add_distrib]

private theorem frob_smul_left {d : ℕ} (a : ℝ) (A B : Mat d) :
    frob (a • A) B = a * frob A B := by
  simp [frob, Finset.mul_sum, mul_assoc]

private theorem frob_smul_right {d : ℕ} (a : ℝ) (A B : Mat d) :
    frob A (a • B) = a * frob A B := by
  rw [frob_comm, frob_smul_left, frob_comm B A]

private theorem frob_sum_left {d : ℕ} {ι : Type*} (s : Finset ι)
    (A : ι → Mat d) (B : Mat d) :
    frob (∑ i ∈ s, A i) B = ∑ i ∈ s, frob (A i) B := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [frob]
  | @insert i s hi ih =>
      simp [Finset.sum_insert, hi, frob_add_left, ih]

private theorem frob_sum_right {d : ℕ} {ι : Type*} (s : Finset ι)
    (A : Mat d) (B : ι → Mat d) :
    frob A (∑ i ∈ s, B i) = ∑ i ∈ s, frob A (B i) := by
  rw [frob_comm, frob_sum_left]
  exact Finset.sum_congr rfl (fun i _ => frob_comm (B i) A)

/-- Equation (3): rank-one Frobenius products are squared vector products. -/
theorem frob_outer {d : ℕ} (u v : Fin d → ℝ) :
    frob (outer u) (outer v) = (vecDot u v)^2 := by
  unfold frob outer vecDot
  calc
    (∑ i, ∑ j, (u i * u j) * (v i * v j)) =
        ∑ i, ∑ j, (u i * v i) * (u j * v j) := by
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      ring
    _ = (∑ i, u i * v i) * (∑ j, u j * v j) := by
      simp_rw [← Finset.mul_sum]
      rw [Finset.sum_mul]
    _ = (∑ i, u i * v i)^2 := by ring

/-- Orthonormal flag increments give orthonormal rank-one projectors. -/
theorem outer_orthogonal {d k : ℕ} (u : Fin k → Fin d → ℝ)
    (hu : ∀ i j, vecDot (u i) (u j) = if i = j then 1 else 0) :
    ∀ i j, frob (outer (u i)) (outer (u j)) = if i = j then 1 else 0 := by
  intro i j
  rw [frob_outer, hu]
  split_ifs <;> norm_num

/-- The exact within-chamber squared-length calculation. -/
theorem feature_sq {d k : ℕ} (a : Fin k → ℝ) (P : Fin k → Mat d)
    (hP : ∀ i j, frob (P i) (P j) = if i = j then 1 else 0) :
    frob (featureSum a P) (featureSum a P) = ∑ i, (a i)^2 := by
  classical
  unfold featureSum
  rw [frob_sum_left]
  simp_rw [frob_smul_left, frob_sum_right, frob_smul_right, hP]
  simp [pow_two]

theorem feature_sub {d k : ℕ} (a b : Fin k → ℝ) (P : Fin k → Mat d) :
    featureSum a P - featureSum b P = featureSum (fun i => a i - b i) P := by
  unfold featureSum
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  exact (sub_smul (a i) (b i) (P i)).symm

theorem feature_distance_sq {d k : ℕ} (a b : Fin k → ℝ) (P : Fin k → Mat d)
    (hP : ∀ i j, frob (P i) (P j) = if i = j then 1 else 0) :
    frob (featureSum a P - featureSum b P)
      (featureSum a P - featureSum b P) = ∑ i, (a i - b i)^2 := by
  rw [feature_sub]
  exact feature_sq _ _ hP

/-- Equal-time blocks depend only on their endpoint projectors. -/
theorem tied_block_telescopes {d : ℕ} (P : ℕ → Mat d) (t : ℝ) (n : ℕ) :
    (∑ j ∈ Finset.range n, t • (P (j+1) - P j)) = t • (P n - P 0) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      simp only [smul_sub]
      abel

theorem tied_block_refinement_invariant {d : ℕ} (P Q : ℕ → Mat d)
    (t : ℝ) (n m : ℕ) (h0 : P 0 = Q 0) (h1 : P n = Q m) :
    (∑ j ∈ Finset.range n, t • (P (j+1) - P j)) =
      ∑ j ∈ Finset.range m, t • (Q (j+1) - Q j) := by
  rw [tied_block_telescopes, tied_block_telescopes, h0, h1]

private theorem frob_self_nonneg {d : ℕ} (A : Mat d) : 0 ≤ frob A A := by
  unfold frob
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => mul_self_nonneg _

theorem flatten_norm_sq {d : ℕ} (A : Mat d) : ‖flatten A‖^2 = frob A A := by
  rw [PiLp.norm_sq_eq_of_L2]
  simp [flatten, Fintype.sum_prod_type, frob,
    Real.norm_eq_abs, pow_two]

/- Module Calibration.lean -/
/-!
Polygonal calibration and exact affine lifts.
The actual chart relation and chart cost occur as explicit parameters.
The paper instantiates them by ranked t-space chambers using Spectral.lean.
-/

open scoped BigOperators



def chainCost {X : Type*} (cost : X → X → ℝ) (p : ℕ → X) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range n, cost (p k) (p (k+1))

def ChartChain {X : Type*} (chart : X → X → Prop) (p : ℕ → X) (n : ℕ) : Prop :=
  ∀ k < n, chart (p k) (p (k+1))

/-- Every admissible polygonal path is bounded below by its feature chord. -/
theorem feature_lower_bound {X V : Type*} [PseudoMetricSpace V]
    (chart : X → X → Prop) (cost : X → X → ℝ) (F : X → V)
    (hstep : ∀ u v, chart u v → dist (F u) (F v) ≤ cost u v)
    (p : ℕ → X) (n : ℕ) (hp : ChartChain chart p n) :
    dist (F (p 0)) (F (p n)) ≤ chainCost cost p n := by
  unfold chainCost
  exact dist_le_range_sum_of_dist_le (f := fun k => F (p k)) n
    (fun hk => hstep _ _ (hp _ hk))

/-- A path attaining the feature chord is globally shortest over all charts. -/
theorem calibrated_path_is_shortest {X V : Type*} [PseudoMetricSpace V]
    (chart : X → X → Prop) (cost : X → X → ℝ) (F : X → V)
    (hstep : ∀ u v, chart u v → dist (F u) (F v) ≤ cost u v)
    (p q : ℕ → X) (n m : ℕ) (hq : ChartChain chart q m)
    (hstart : q 0 = p 0) (hend : q m = p n)
    (hattain : chainCost cost p n = dist (F (p 0)) (F (p n))) :
    chainCost cost p n ≤ chainCost cost q m := by
  rw [hattain]
  have h := feature_lower_bound chart cost F hstep q m hq
  simpa only [hstart, hend] using h

def affinePoint {V : Type*} [AddCommGroup V] [Module ℝ V]
    (x y : V) (t : ℝ) : V := (1-t) • x + t • y

theorem affine_difference {V : Type*} [AddCommGroup V] [Module ℝ V]
    (x y : V) (s t : ℝ) :
    affinePoint x y t - affinePoint x y s = (t-s) • (y-x) := by
  unfold affinePoint
  module

theorem affine_segment_length {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] (x y : V) (s t : ℝ) (hst : s ≤ t) :
    dist (affinePoint x y s) (affinePoint x y t) = (t-s) * ‖y-x‖ := by
  rw [dist_comm, dist_eq_norm, affine_difference, norm_smul,
    Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hst)]

theorem scalar_steps_telescope (s : ℕ → ℝ) (n : ℕ) :
    (∑ k ∈ Finset.range n, (s (k+1)-s k)) = s n-s 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      ring

/-- The compact affine lift has exactly the chord length, for any subdivision. -/
theorem affine_chain_length {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] (x y : V) (s : ℕ → ℝ) (n : ℕ)
    (hs : ∀ k < n, s k ≤ s (k+1)) (h0 : s 0 = 0) (hn : s n = 1) :
    (∑ k ∈ Finset.range n,
      dist (affinePoint x y (s k)) (affinePoint x y (s (k+1)))) = ‖y-x‖ := by
  calc
    _ = ∑ k ∈ Finset.range n, (s (k+1)-s k) * ‖y-x‖ := by
      apply Finset.sum_congr rfl
      intro k hk
      exact affine_segment_length x y _ _ (hs k (Finset.mem_range.mp hk))
    _ = (∑ k ∈ Finset.range n, (s (k+1)-s k)) * ‖y-x‖ := by
      rw [Finset.sum_mul]
    _ = (s n-s 0) * ‖y-x‖ := by rw [scalar_steps_telescope]
    _ = ‖y-x‖ := by rw [h0, hn]; ring

/- Module Trees.lean -/
/-! Free child swaps and unit-cost rooted nearest-neighbour interchanges. -/



inductive Tree where
  | leaf : ℕ → Tree
  | fork : Tree → Tree → Tree
  deriving DecidableEq

open GeodesicNNIGapChallenge.Tree

def taxa : Tree → Finset ℕ
  | leaf a => {a}
  | fork a b => taxa a ∪ taxa b

def clusters : Tree → Finset (Finset ℕ)
  | leaf _ => ∅
  | fork a b => insert (taxa a ∪ taxa b) (clusters a ∪ clusters b)

/-- Costed derivations in the ordinary rooted-NNI graph, with free child order. -/
inductive Moves : ℕ → Tree → Tree → Prop
  | refl (a) : Moves 0 a a
  | swap (a b) : Moves 0 (fork a b) (fork b a)
  | associate (a b c) : Moves 1 (fork (fork a b) c) (fork a (fork b c))
  | exchange (a b c) : Moves 1 (fork (fork a b) c) (fork (fork a c) b)
  | rightPivot (a b c) : Moves 1 (fork a (fork b c)) (fork (fork a c) b)
  | symm {k a b} : Moves k a b → Moves k b a
  | left {k a b} (c) : Moves k a b → Moves k (fork a c) (fork b c)
  | right {k a b} (c) : Moves k a b → Moves k (fork c a) (fork c b)
  | trans {k l a b c} : Moves k a b → Moves l b c → Moves (k+l) a c

def comb (a : Tree) : List Tree → Tree
  | [] => a
  | b :: bs => comb (fork a b) bs

theorem comb_append (a : Tree) (xs ys : List Tree) :
    comb a (xs ++ ys) = comb (comb a xs) ys := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih => exact ih (fork a x)

theorem Moves.comb {k : ℕ} {a b : Tree} (h : Moves k a b) (xs : List Tree) :
    Moves k (comb a xs) (comb b xs) := by
  induction xs generalizing a b with
  | nil => exact h
  | cons x xs ih => exact ih (h.left x)

/-- Any adjacent swap of attached subtrees is one actual rooted NNI. -/
theorem adjacent_comb_swap (a b c : Tree) (xs ys : List Tree) :
    Moves 1 (comb a (xs ++ b :: c :: ys))
      (comb a (xs ++ c :: b :: ys)) := by
  rw [comb_append, comb_append]
  exact (Moves.exchange (comb a xs) b c).comb ys

/-- The unrestricted shortcut works also for arbitrary substituted subtrees. -/
theorem reverse_comb_shortcut (a x z : Tree) (xs : List Tree) :
    Moves (2 * xs.length + 1)
      (comb (fork a x) (xs ++ [z]))
      (comb (fork a z) (xs.reverse ++ [x])) := by
  induction xs generalizing x with
  | nil => simpa [comb] using Moves.exchange a x z
  | cons y ys ih =>
      have h₁ := (Moves.associate a x y).comb (ys ++ [z])
      have h₂ := ih (fork x y)
      have h₃ := Moves.rightPivot (comb (fork a z) ys.reverse) x y
      simp only [comb_append] at h₁ h₂
      have h := (h₁.trans h₂).trans h₃
      simp only [List.length_cons]
      convert h using 1 <;> simp [comb, comb_append, List.reverse_cons, Nat.mul_add,
        Nat.add_comm]
      omega

theorem Moves.taxa_eq {k : ℕ} {a b : Tree} (h : Moves k a b) : taxa a = taxa b := by
  induction h with
  | refl => rfl
  | swap => simp [taxa, Finset.union_comm]
  | associate => simp [taxa, Finset.union_assoc]
  | exchange => simp [taxa, Finset.union_comm, Finset.union_left_comm]
  | rightPivot => simp [taxa, Finset.union_comm, Finset.union_left_comm]
  | symm h ih => exact ih.symm
  | left c h ih => simp [taxa, ih]
  | right c h ih => simp [taxa, ih]
  | trans h₁ h₂ ih₁ ih₂ => exact ih₁.trans ih₂

private theorem sdiff_triangle {α : Type*} [DecidableEq α] (s t u : Finset α) :
    (s \ u).card ≤ (s \ t).card + (t \ u).card := by
  have hsub : s \ u ⊆ (s \ t) ∪ (t \ u) := by
    intro x hx
    simp only [Finset.mem_sdiff, Finset.mem_union] at hx ⊢
    by_cases hxt : x ∈ t
    · exact Or.inr ⟨hxt, hx.2⟩
    · exact Or.inl ⟨hx.1, hxt⟩
  exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)

private theorem insert_union_sdiff_le {α : Type*} [DecidableEq α]
    (s t c : Finset α) (x : α) :
    (insert x (s ∪ c) \ insert x (t ∪ c)).card ≤ (s \ t).card := by
  apply Finset.card_le_card
  intro a ha
  simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_union, not_or] at ha ⊢
  rcases ha.1 with hax | has | hac
  · exact (ha.2.1 hax).elim
  · exact ⟨has, ha.2.2.1⟩
  · exact (ha.2.2.2 hac).elim

private theorem local_difference_le_one (a b c : Tree) :
    (clusters (fork (fork a b) c) \ clusters (fork a (fork b c))).card ≤ 1 ∧
    (clusters (fork a (fork b c)) \ clusters (fork (fork a b) c)).card ≤ 1 := by
  constructor
  · have hs : clusters (fork (fork a b) c) \ clusters (fork a (fork b c)) ⊆
        {taxa a ∪ taxa b} := by
      intro x hx
      simp only [clusters, taxa, Finset.mem_sdiff, Finset.mem_insert,
        Finset.mem_union, Finset.mem_singleton] at hx ⊢
      simp only [Finset.union_assoc] at hx
      tauto
    simpa using Finset.card_le_card hs
  · have hs : clusters (fork a (fork b c)) \ clusters (fork (fork a b) c) ⊆
        {taxa b ∪ taxa c} := by
      intro x hx
      simp only [clusters, taxa, Finset.mem_sdiff, Finset.mem_insert,
        Finset.mem_union, Finset.mem_singleton] at hx ⊢
      simp only [Finset.union_assoc] at hx
      tauto
    simpa using Finset.card_le_card hs

/-- Every derivation changes at most one cluster per paid move, in either direction. -/
theorem Moves.cluster_difference_bound {k : ℕ} {a b : Tree} (h : Moves k a b) :
    (clusters a \ clusters b).card ≤ k ∧ (clusters b \ clusters a).card ≤ k := by
  induction h with
  | refl => simp
  | swap a b => simp [clusters, Finset.union_comm]
  | associate a b c => exact local_difference_le_one a b c
  | exchange a b c =>
      constructor <;> apply Finset.card_le_one.mpr <;> intro s hs t ht
      all_goals
        simp only [clusters, taxa, Finset.mem_sdiff, Finset.mem_insert,
          Finset.mem_union] at hs ht
        simp only [Finset.union_comm, Finset.union_left_comm] at hs ht
        aesop
  | rightPivot a b c =>
      constructor <;> apply Finset.card_le_one.mpr <;> intro s hs t ht
      all_goals
        simp only [clusters, taxa, Finset.mem_sdiff, Finset.mem_insert,
          Finset.mem_union] at hs ht
        simp only [Finset.union_comm, Finset.union_left_comm] at hs ht
        aesop
  | symm h ih => exact ⟨ih.2, ih.1⟩
  | @left k a b c h ih =>
      have ht := h.taxa_eq
      constructor
      · simpa [clusters, ht] using
          (insert_union_sdiff_le (clusters a) (clusters b) (clusters c) (taxa b ∪ taxa c)).trans ih.1
      · simpa [clusters, ht] using
          (insert_union_sdiff_le (clusters b) (clusters a) (clusters c) (taxa b ∪ taxa c)).trans ih.2
  | @right k a b c h ih =>
      have ht := h.taxa_eq
      constructor
      · simpa [clusters, ht, Finset.union_comm] using
          (insert_union_sdiff_le (clusters a) (clusters b) (clusters c) (taxa c ∪ taxa b)).trans ih.1
      · simpa [clusters, ht, Finset.union_comm] using
          (insert_union_sdiff_le (clusters b) (clusters a) (clusters c) (taxa c ∪ taxa b)).trans ih.2
  | trans h₁ h₂ ih₁ ih₂ =>
      constructor
      · exact (sdiff_triangle _ _ _).trans (Nat.add_le_add ih₁.1 ih₂.1)
      · exact (sdiff_triangle _ _ _).trans (by simpa [Nat.add_comm] using Nat.add_le_add ih₂.2 ih₁.2)


def leafBag : Tree → Multiset ℕ
  | leaf a => {a}
  | fork a b => leafBag a + leafBag b

theorem Moves.leafBag_eq {k : ℕ} {a b : Tree} (h : Moves k a b) :
    leafBag a = leafBag b := by
  induction h with
  | refl => rfl
  | swap => simp [leafBag, add_comm]
  | associate => simp [leafBag, add_assoc]
  | exchange => simp [leafBag, add_comm, add_left_comm]
  | rightPivot => simp [leafBag, add_comm, add_left_comm]
  | symm h ih => exact ih.symm
  | left c h ih => simp [leafBag, ih]
  | right c h ih => simp [leafBag, ih]
  | trans h₁ h₂ ih₁ ih₂ => exact ih₁.trans ih₂

theorem Moves.preserves_distinct_taxa {k : ℕ} {a b : Tree} (h : Moves k a b)
    (ha : (leafBag a).Nodup) : (leafBag b).Nodup := by
  rwa [← h.leafBag_eq]

def forward : ℕ → Tree
  | 0 => leaf 0
  | n+1 => fork (forward n) (leaf (n+1))

def middle (k : ℕ) : List Tree := (List.range k).map (fun i => leaf (i+2))

def start (k : ℕ) : Tree :=
  comb (fork (leaf 0) (leaf 1)) (middle k ++ [leaf (k+2)])

def finish (k : ℕ) : Tree :=
  comb (fork (leaf 0) (leaf (k+2))) ((middle k).reverse ++ [leaf 1])

theorem start_eq_forward (k : ℕ) : start k = forward (k+2) := by
  induction k with
  | zero => rfl
  | succ k ih =>
      have hs : start (k+1) = fork (start k) (leaf (k+3)) := by
        simp [start, middle, List.range_succ, comb_append, comb, List.append_assoc]
      rw [hs, ih]
      rfl

theorem forward_taxa (m : ℕ) : taxa (forward m) = Finset.range (m+1) := by
  induction m with
  | zero => simp [forward, taxa]
  | succ m ih =>
      simp [forward, taxa, ih, Finset.range_add_one, Finset.insert_comm]

theorem forward_clusters (m : ℕ) : clusters (forward m) =
    (Finset.range m).image (fun i => Finset.range (i+2)) := by
  induction m with
  | zero => simp [forward, clusters]
  | succ m ih =>
      simp [forward, clusters, forward_taxa, taxa, ih, Finset.range_add_one, Finset.insert_comm]

theorem forward_cluster_card (m : ℕ) : (clusters (forward m)).card = m := by
  have hinj : Function.Injective (fun i : ℕ => Finset.range (i+2)) := by
    intro i j h
    have hc := congrArg Finset.card h
    simp only [Finset.card_range] at hc
    omega
  rw [forward_clusters, Finset.card_image_of_injective _ hinj, Finset.card_range]

theorem forward_last_only_at_root (m : ℕ) (C : Finset ℕ)
    (hC : C ∈ clusters (forward m)) (hm : m ∈ C) :
    C = Finset.range (m+1) := by
  rw [forward_clusters] at hC
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hC
  simp only [Finset.mem_range] at hi hm
  have he : i+2 = m+1 := by omega
  rw [he]

theorem comb_clusters_contain (a : Tree) (xs : List Tree) (v : ℕ)
    (ha : v ∈ taxa a) (hca : ∀ C ∈ clusters a, v ∈ C)
    (hx : ∀ b ∈ xs, clusters b = ∅) :
    ∀ C ∈ clusters (comb a xs), v ∈ C := by
  induction xs generalizing a with
  | nil => exact hca
  | cons b bs ih =>
      apply ih (fork a b)
      · exact Finset.mem_union_left _ ha
      · intro C hC
        have hb : clusters b = ∅ := hx b (by simp)
        simp only [clusters, hb, Finset.union_empty, Finset.mem_insert] at hC
        rcases hC with rfl | hC
        · exact Finset.mem_union_left _ ha
        · exact hca C hC
      · intro t ht
        exact hx t (by simp [ht])

theorem finish_clusters_contain_last (k : ℕ) :
    ∀ C ∈ clusters (finish k), k+2 ∈ C := by
  apply comb_clusters_contain
  · simp [taxa]
  · intro C hC
    simp only [clusters, taxa, Finset.union_empty, Finset.mem_insert,
      Finset.notMem_empty, or_false] at hC
    subst C
    simp
  · intro b hb
    simp only [List.mem_append, List.mem_reverse, List.mem_map,
      List.mem_singleton, middle] at hb
    rcases hb with ⟨i, hi, rfl⟩ | rfl <;> rfl

theorem reversal_shortcut (k : ℕ) : Moves (2*k+1) (start k) (finish k) := by
  simpa [start, finish, middle] using
    reverse_comb_shortcut (leaf 0) (leaf 1) (leaf (k+2)) (middle k)

/-- The clade lower bound applies to every ordinary-NNI derivation. -/
theorem reversal_path_lower_bound (k r : ℕ) (h : Moves r (start k) (finish k)) :
    k+1 ≤ r := by
  let root := Finset.range (k+3)
  have hcard : (clusters (start k)).card = k+2 := by
    rw [start_eq_forward, forward_cluster_card]
  have hroot : root ∈ clusters (start k) := by
    rw [start_eq_forward, forward_clusters]
    exact Finset.mem_image.mpr ⟨k+1, by simp, rfl⟩
  have hsub : (clusters (start k)).erase root ⊆ clusters (start k) \ clusters (finish k) := by
    intro C hC
    obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hC
    refine Finset.mem_sdiff.mpr ⟨hmem, ?_⟩
    intro hfin
    have hlast := finish_clusters_contain_last k C hfin
    have hr := forward_last_only_at_root (k+2) C
      (by simpa [start_eq_forward] using hmem) hlast
    exact hne hr
  have he : ((clusters (start k)).erase root).card = k+1 := by
    rw [Finset.card_erase_of_mem hroot, hcard]
    omega
  have hlo := Finset.card_le_card hsub
  rw [he] at hlo
  exact hlo.trans h.cluster_difference_bound.1

open scoped Classical in
noncomputable def reversalDistance (k : ℕ) : ℕ :=
  Nat.find (show ∃ r, Moves r (start k) (finish k) from ⟨_, reversal_shortcut k⟩)

theorem reversal_distance_bounds (k : ℕ) :
    k+1 ≤ reversalDistance k ∧ reversalDistance k ≤ 2*k+1 := by
  constructor
  · classical
    have hh : ∃ r, Moves r (start k) (finish k) := ⟨_, reversal_shortcut k⟩
    exact reversal_path_lower_bound k _ (Nat.find_spec hh)
  · classical
    have hh : ∃ r, Moves r (start k) (finish k) := ⟨_, reversal_shortcut k⟩
    exact Nat.find_min' hh (reversal_shortcut k)

def indicator3 (x y z : ℕ) (s : Multiset ℕ) : ℕ :=
  if x ∈ s ∧ y ∈ s ∧ z ∉ s then 1 else 0

def depth3 (x y z : ℕ) : Tree → ℕ
  | leaf _ => 0
  | fork a b => depth3 x y z a + depth3 x y z b +
    indicator3 x y z (leafBag a + leafBag b)

theorem indicator3_le (x y z : ℕ) (s : Multiset ℕ) : indicator3 x y z s ≤ 1 := by
  unfold indicator3
  split <;> omega

theorem Moves.depth3_bound {r : ℕ} {u v : Tree} (h : Moves r u v) (x y z : ℕ) :
    depth3 x y z u ≤ depth3 x y z v + r ∧ depth3 x y z v ≤ depth3 x y z u + r := by
  induction h with
  | refl => simp
  | swap a b => simp [depth3, add_comm]
  | associate a b c | exchange a b c | rightPivot a b c =>
    have hab := indicator3_le x y z (leafBag a + leafBag b)
    have hac := indicator3_le x y z (leafBag a + leafBag c)
    have hbc := indicator3_le x y z (leafBag b + leafBag c)
    simp only [depth3, leafBag, add_assoc, add_comm, add_left_comm] at hab hac hbc ⊢
    omega
  | symm _ ih => exact ih.symm
  | left c h ih | right c h ih =>
    simp only [depth3, h.leafBag_eq]
    omega
  | trans _ _ ih₁ ih₂ => omega

theorem Moves.split_at {r : ℕ} {a b : Tree} (h : Moves r a b) (i : ℕ) (hi : i ≤ r) :
    ∃ c, Moves i a c ∧ Moves (r-i) c b := by
  induction h generalizing i with
  | refl a =>
    obtain rfl : i = 0 := by omega
    exact ⟨_, .refl _, .refl _⟩
  | swap a b =>
    obtain rfl : i = 0 := by omega
    exact ⟨_, .refl _, .swap a b⟩
  | associate a b c =>
    interval_cases i
    · exact ⟨_, .refl _, .associate a b c⟩
    · exact ⟨_, .associate a b c, .refl _⟩
  | exchange a b c =>
    interval_cases i
    · exact ⟨_, .refl _, .exchange a b c⟩
    · exact ⟨_, .exchange a b c, .refl _⟩
  | rightPivot a b c =>
    interval_cases i
    · exact ⟨_, .refl _, .rightPivot a b c⟩
    · exact ⟨_, .rightPivot a b c, .refl _⟩
  | @symm k a b h ih =>
    obtain ⟨t,h₁,h₂⟩ := ih (k-i) (by omega)
    rw [show k-(k-i) = i by omega] at h₂
    exact ⟨t, h₂.symm,h₁.symm⟩
  | left c _ ih =>
    obtain ⟨t,h₁,h₂⟩ := ih i hi
    exact ⟨_, h₁.left c,h₂.left c⟩
  | right c _ ih =>
    obtain ⟨t,h₁,h₂⟩ := ih i hi
    exact ⟨_, h₁.right c,h₂.right c⟩
  | @trans k l a b c f g ih₁ ih₂ =>
    by_cases h : i ≤ k
    · obtain ⟨t,h₁,h₂⟩ := ih₁ i h
      rw [show k+l-i = k-i+l by omega]
      exact ⟨t,h₁,h₂.trans g⟩
    · obtain ⟨t,h₁,h₂⟩ := ih₂ (i-k) (by omega)
      have ht := f.trans h₁
      rw [show k+(i-k) = i by omega] at ht
      rw [show k+l-i = l-(i-k) by omega]
      exact ⟨t,ht,h₂⟩

theorem depth3_support {x y z : ℕ} {a : Tree} (h : 0 < depth3 x y z a) :
    x ∈ leafBag a ∧ y ∈ leafBag a := by
  induction a with
  | leaf i => simp [depth3] at h
  | fork a b ha hb =>
    rw [depth3] at h
    by_cases h₁ : 0 < depth3 x y z a
    · obtain ⟨hx,hy⟩ := ha h₁
      simp [leafBag,hx,hy]
    by_cases h₂ : 0 < depth3 x y z b
    · obtain ⟨hx,hy⟩ := hb h₂
      simp [leafBag,hx,hy]
    unfold indicator3 at h
    split at h
    · rename_i htest
      exact ⟨htest.1,htest.2.1⟩
    omega

theorem depth3_exclusive (x y z : ℕ) (a : Tree) (hx : (leafBag a).count x ≤ 1) :
    depth3 x y z a = 0 ∨ depth3 x z y a = 0 := by
  by_contra! h
  induction a with
  | leaf i => simp [depth3] at h
  | fork a b ha hb =>
    have hy := (depth3_support (Nat.pos_of_ne_zero h.1)).2
    have hz := (depth3_support (Nat.pos_of_ne_zero h.2)).2
    rw [leafBag,Multiset.count_add] at hx
    rw [leafBag] at hy hz
    simp only [depth3,indicator3,hy,hz,not_true_eq_false,and_false,ite_false,add_zero] at h
    by_cases hxa : x ∈ leafBag a
    · have hxb : x ∉ leafBag b := by
        intro ht
        have hp := Multiset.count_pos.mpr hxa
        have hq := Multiset.count_pos.mpr ht
        omega
      have d (u v : ℕ) : depth3 x u v b = 0 :=
        by_contra fun he => hxb (depth3_support (Nat.pos_of_ne_zero he)).1
      apply ha (by omega)
      simpa only [d,add_zero] using h
    · have d (u v : ℕ) : depth3 x u v a = 0 :=
        by_contra fun he => hxa (depth3_support (Nat.pos_of_ne_zero he)).1
      apply hb (by omega)
      simpa only [d,zero_add] using h

theorem triplet_bound {r x y z : ℕ} {a b : Tree} (h : Moves r a b)
    (hx : (leafBag a).count x ≤ 1) (ha : 0 < depth3 x y z a)
    (hb : 0 < depth3 x z y b) :
    depth3 x y z a + depth3 x z y b ≤ r + 1 := by
  have hzero := (depth3_exclusive x y z b (by rwa [← h.leafBag_eq])).resolve_right hb.ne'
  have hbnd := (h.depth3_bound x y z).1
  obtain ⟨c,h₁,h₂⟩ := h.split_at (depth3 x y z a - 1) (by omega)
  have hpos := (h₁.depth3_bound x y z).1
  have hsep := depth3_exclusive x y z c (by rwa [← h₁.leafBag_eq])
  have hlow := (h₂.depth3_bound x z y).2
  omega

theorem comb_depth3 (x y z : ℕ) (a : Tree) (xs : List Tree)
    (hx : x ∈ leafBag a) (hy : y ∈ leafBag a) (hz : z ∉ leafBag a)
    (hxs : ∀ t ∈ xs, ∃ i, t = leaf i ∧ i ≠ x ∧ i ≠ z) :
    depth3 x y z (comb a xs) = depth3 x y z a + xs.length ∧
    (leafBag (comb a xs)).count x = (leafBag a).count x := by
  induction xs generalizing a with
  | nil => simp [comb]
  | cons t ts ih =>
    obtain ⟨i, rfl,hi,hiz⟩ := hxs t (by simp)
    have hh := ih (fork a (leaf i)) (by simp [leafBag,hx]) (by simp [leafBag,hy])
      (by simp [leafBag,hz,hiz.symm]) (fun t ht => hxs t (by simp [ht]))
    simp only [comb,List.length_cons]
    rw [hh.1,hh.2]
    simp [leafBag,depth3,indicator3,hz,hx,hy,hiz.symm,hi.symm,add_comm,
      add_left_comm]

theorem reversal_depths (k : ℕ) :
    depth3 0 1 (k+2) (start k) = k+1 ∧
    depth3 0 (k+2) 1 (finish k) = k+1 ∧ (leafBag (start k)).count 0 = 1 := by
  have f := comb_depth3 0 1 (k+2) (fork (leaf 0) (leaf 1)) (middle k)
    (by simp [leafBag]) (by simp [leafBag]) (by simp [leafBag]) (by
      intro t ht
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ht
      exact ⟨i+2,rfl,by omega,by simp at hi; omega⟩)
  have g := comb_depth3 0 (k+2) 1 (fork (leaf 0) (leaf (k+2))) (middle k).reverse
    (by simp [leafBag]) (by simp [leafBag]) (by simp [leafBag]) (by
      intro t ht
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp (List.mem_reverse.mp ht)
      exact ⟨i+2,rfl,by omega,by omega⟩)
  have len : (middle k).length = k := by simp [middle]
  simp only [start,finish,comb_append,comb,depth3,leafBag]
  rw [f.1,g.1,Multiset.count_add,f.2]
  simp [depth3,indicator3,leafBag,len,add_comm]

theorem reversal_exact (k : ℕ) : reversalDistance k = 2*k+1 := by
  classical
  have hh : ∃ r, Moves r (start k) (finish k) := ⟨_, reversal_shortcut k⟩
  obtain ⟨ha,hb,hx⟩ := reversal_depths k
  have h := triplet_bound (x := 0) (y := 1) (z := k+2) (Nat.find_spec hh)
    hx.le (by omega) (by omega)
  change depth3 0 1 (k+2) (start k) + depth3 0 (k+2) 1 (finish k) ≤ reversalDistance k + 1 at h
  have hu := (reversal_distance_bounds k).2
  omega

theorem reversal_excess (k : ℕ) :
    (k+2).choose 2 = reversalDistance k + k.choose 2 := by
  rw [reversal_exact, Nat.choose_succ_succ, Nat.choose_succ_succ k 1,
    Nat.choose_one_right, Nat.choose_one_right, show Nat.succ 1 = 2 from rfl]
  omega

/- Module Crossings.lean -/
/-! Affine crossings, inversion counts and genericity. -/

open scoped BigOperators
open MeasureTheory Filter
open scoped Topology



def affine (x y s : ℝ) : ℝ := (1-s)*x+s*y

def crossing (u v : ℝ) : ℝ := u/(u+v)


/-- Common nonzero scaling leaves every pair crossing unchanged. -/
theorem crossing_scale (u v c : ℝ) (hc : c ≠ 0) :
    crossing (c*u) (c*v) = crossing u v := by
  unfold crossing
  rw [← mul_add]
  by_cases h : u+v = 0
  · simp [h]
  · field_simp [hc,h]

theorem positive_crossing (u v : ℝ) (hu : 0 < u) (hv : 0 < v) :
    0 < crossing u v ∧ crossing u v < 1 ∧
      affine (-u) v (crossing u v) = 0 := by
  have hd : 0 < u+v := add_pos hu hv
  refine ⟨div_pos hu hd, (div_lt_one hd).mpr (by linarith), ?_⟩
  unfold affine crossing
  field_simp [ne_of_gt hd]
  ring

theorem crossing_unique (u v s : ℝ) (huv : u+v ≠ 0)
    (h : affine (-u) v s = 0) : s = crossing u v := by
  apply (eq_div_iff huv).mpr
  unfold affine at h
  nlinarith

theorem no_crossing_same_sign (u v s : ℝ) (hu : u < 0) (hv : v < 0)
    (hs : 0 ≤ s) (hs' : s ≤ 1) : affine u v s < 0 := by
  unfold affine
  by_cases he : s = 0
  · subst s
    simpa using hu
  · have hsp : 0 < s := lt_of_le_of_ne hs (Ne.symm he)
    have h₁ : (1-s)*u ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) hu.le
    have h₂ : s*v < 0 := mul_neg_of_pos_of_neg hsp hv
    linarith

def inversions {m : ℕ} (b : Fin m → ℝ) : Finset (Fin m × Fin m) :=
  Finset.univ.filter (fun p => p.1 < p.2 ∧ b p.2 < b p.1)

def pairTime {m : ℕ} (a b : Fin m → ℝ) (p : Fin m × Fin m) : ℝ :=
  crossing (a p.2-a p.1) (b p.1-b p.2)

theorem inversion_crossing {m : ℕ} (a b : Fin m → ℝ) (ha : StrictMono a)
    (p : Fin m × Fin m) (hp : p ∈ inversions b) :
    0 < pairTime a b p ∧ pairTime a b p < 1 ∧
      affine (a p.1) (b p.1) (pairTime a b p) =
        affine (a p.2) (b p.2) (pairTime a b p) := by
  obtain ⟨hij, hb⟩ := (Finset.mem_filter.mp hp).2
  have h := positive_crossing (a p.2-a p.1) (b p.1-b p.2)
    (sub_pos.mpr (ha hij)) (sub_pos.mpr hb)
  refine ⟨h.1, h.2.1, ?_⟩
  have hz := h.2.2
  change affine (-(a p.2-a p.1)) (b p.1-b p.2) (pairTime a b p) = 0 at hz
  unfold affine at hz ⊢
  nlinarith [hz]

theorem crossing_implies_inversion {m : ℕ} (a b : Fin m → ℝ) (ha : StrictMono a)
    (hb : Function.Injective b) (i j : Fin m) (hij : i < j) (s : ℝ)
    (hs : 0 < s) (hs' : s < 1)
    (heq : affine (a i) (b i) s = affine (a j) (b j) s) :
    (i,j) ∈ inversions b := by
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _, hij, ?_⟩
  by_contra hn
  have hne : b i ≠ b j := fun h => (ne_of_lt hij) (hb h)
  have hblt : b i < b j := lt_of_le_of_ne (le_of_not_gt hn) hne
  have hneg := no_crossing_same_sign (a i-a j) (b i-b j) s
    (sub_neg.mpr (ha hij)) (sub_neg.mpr hblt) hs.le hs'.le
  unfold affine at heq hneg
  nlinarith


/-- An interior collision determines the crossing parameter. -/
theorem collision_time_unique {m : ℕ} (a b : Fin m → ℝ) (ha : StrictMono a)
    (p : Fin m × Fin m) (hp : p ∈ inversions b) (s : ℝ)
    (heq : affine (a p.1) (b p.1) s = affine (a p.2) (b p.2) s) :
    s = pairTime a b p := by
  obtain ⟨hij,hb⟩ := (Finset.mem_filter.mp hp).2
  have hd : a p.2-a p.1+(b p.1-b p.2) ≠ 0 :=
    ne_of_gt (add_pos (sub_pos.mpr (ha hij)) (sub_pos.mpr hb))
  apply crossing_unique _ _ _ hd
  unfold affine at heq ⊢
  nlinarith

/-- Injectivity of pair times rules out a third coordinate at an event. -/
theorem simple_collision_isolated {m : ℕ} (a b : Fin m → ℝ)
    (ha : StrictMono a) (hb : Function.Injective b)
    (hinj : Set.InjOn (pairTime a b) (↑(inversions b) : Set (Fin m × Fin m)))
    (p : Fin m × Fin m) (hp : p ∈ inversions b) (k : Fin m)
    (hki : k ≠ p.1) (hkj : k ≠ p.2) :
    affine (a k) (b k) (pairTime a b p) ≠
      affine (a p.1) (b p.1) (pairTime a b p) := by
  intro heq
  have hs := inversion_crossing a b ha p hp
  rcases lt_or_gt_of_ne (Ne.symm hki) with hik | hki'
  · have hq := crossing_implies_inversion a b ha hb p.1 k hik
      (pairTime a b p) hs.1 hs.2.1 heq.symm
    have ht := collision_time_unique a b ha (p.1,k) hq
      (pairTime a b p) heq.symm
    have hpq := hinj hp hq ht
    exact hkj (congrArg Prod.snd hpq).symm
  · have hq := crossing_implies_inversion a b ha hb k p.1 hki'
      (pairTime a b p) hs.1 hs.2.1 heq
    have ht := collision_time_unique a b ha (k,p.1) hq
      (pairTime a b p) heq
    have hpq := hinj hp hq ht
    exact hki (congrArg Prod.fst hpq).symm

theorem inversion_count_reverse {m : ℕ} (b : Fin m → ℝ) (hb : StrictAnti b) :
    (inversions b).card = m.choose 2 := by
  have he : inversions b = Finset.univ.filter (fun p : Fin m × Fin m => p.1 < p.2) := by
    ext p
    simp only [inversions, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => h.1, fun h => ⟨h, hb h⟩⟩
  rw [he]
  simpa using (Fintype.card_product_filter_lt (α := Fin m))

theorem simple_event_count {m : ℕ} (a b : Fin m → ℝ)
    (hinj : Set.InjOn (pairTime a b) (↑(inversions b) : Set (Fin m × Fin m))) :
    ((inversions b).image (pairTime a b)).card = (inversions b).card :=
  Finset.card_image_of_injOn hinj

/-- A quantitative lower margin for any noncrossing coordinate at a collision. -/
theorem ordering_stable_near (x y x' y' s ε : ℝ)
    (hε : 0 < ε) (hgap : ε < |affine x y s - affine x' y' s|)
    (t : ℝ) (hnear : |(t-s)*((y-x)-(y'-x'))| < ε) :
    (affine x y t - affine x' y' t) * (affine x y s - affine x' y' s) > 0 := by
  have hd : affine x y t-affine x' y' t =
      affine x y s-affine x' y' s + (t-s)*((y-x)-(y'-x')) := by
    unfold affine
    ring
  rw [hd]
  have hsmall := abs_lt.mp hnear
  rcases lt_or_gt_of_ne (show affine x y s-affine x' y' s ≠ 0 by
    intro h; rw [h, abs_zero] at hgap; linarith) with hneg | hpos
  · rw [abs_of_neg hneg] at hgap
    have htneg : affine x y s-affine x' y' s + (t-s)*((y-x)-(y'-x')) < 0 := by linarith
    exact mul_pos_of_neg_of_neg htneg hneg
  · rw [abs_of_pos hpos] at hgap
    have htpos : 0 < affine x y s-affine x' y' s + (t-s)*((y-x)-(y'-x')) := by linarith
    exact mul_pos htpos hpos


/-- At an isolated collision no third coordinate can lie between the colliding
pair in a sufficiently small neighborhood. This is the adjacency bridge. -/
theorem isolated_collision_adjacent_near {ι : Type*} [Fintype ι]
    (u : ι → ℝ → ℝ) (hu : ∀ k, Continuous (u k)) (i j : ι) (s : ℝ)
    (heq : u i s = u j s)
    (hisolated : ∀ k, k ≠ i → k ≠ j → u k s ≠ u i s) :
    ∀ᶠ t in 𝓝 s, ∀ k, k ≠ i → k ≠ j →
      (u k t < u i t ∧ u k t < u j t) ∨
        (u i t < u k t ∧ u j t < u k t) := by
  classical
  apply Filter.eventually_all.mpr
  intro k
  by_cases hki : k = i
  · exact Filter.Eventually.of_forall (by simp [hki])
  by_cases hkj : k = j
  · exact Filter.Eventually.of_forall (by simp [hkj])
  rcases lt_or_gt_of_ne (hisolated k hki hkj) with hlt | hgt
  · have h₁ : ∀ᶠ t in 𝓝 s, u k t < u i t :=
      (isOpen_lt (hu k) (hu i)).mem_nhds hlt
    have h₂ : ∀ᶠ t in 𝓝 s, u k t < u j t :=
      (isOpen_lt (hu k) (hu j)).mem_nhds (by change u k s < u j s; rwa [← heq])
    filter_upwards [h₁, h₂] with t ht₁ ht₂
    exact fun _ _ => Or.inl ⟨ht₁,ht₂⟩
  · have h₁ : ∀ᶠ t in 𝓝 s, u i t < u k t :=
      (isOpen_lt (hu i) (hu k)).mem_nhds hgt
    have h₂ : ∀ᶠ t in 𝓝 s, u j t < u k t :=
      (isOpen_lt (hu j) (hu k)).mem_nhds (by change u j s < u k s; rwa [← heq])
    filter_upwards [h₁, h₂] with t ht₁ ht₂
    exact fun _ _ => Or.inr ⟨ht₁,ht₂⟩

def coordinateRank {ι : Type*} [Fintype ι] (h : ι → ℝ) (i : ι) : ℕ :=
  (Finset.univ.filter (fun k => h k < h i)).card

/-- A unique sorted coordinate without another value between it and the next
one has consecutive rank, not merely a crossing certificate. -/
theorem consecutive_ranks {ι : Type*} [Fintype ι] [DecidableEq ι]
    (h : ι → ℝ) (hinj : Function.Injective h) (i j : ι) (hij : h i < h j)
    (hgap : ∀ k, ¬ (h i < h k ∧ h k < h j)) :
    coordinateRank h j = coordinateRank h i + 1 := by
  have he : Finset.univ.filter (fun k => h k < h j) =
      insert i (Finset.univ.filter (fun k => h k < h i)) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · intro hk
      rcases lt_trichotomy (h k) (h i) with hlt | heq | hgt
      · exact Or.inr hlt
      · exact Or.inl (hinj heq)
      · exact False.elim (hgap k ⟨hgt,hk⟩)
    · rintro (rfl | hk)
      · exact hij
      · exact hk.trans hij
  unfold coordinateRank
  rw [he, Finset.card_insert_of_notMem (by simp)]

/-- The unique crossing reverses the two orders with a nonzero slope. -/
theorem crossing_order_reverses (u v s : ℝ) (hu : 0 < u) (hv : 0 < v) :
    (affine (-u) v s < 0 ↔ s < crossing u v) ∧
      (0 < affine (-u) v s ↔ crossing u v < s) := by
  have hd : 0 < u+v := add_pos hu hv
  unfold affine crossing
  constructor
  · rw [lt_div_iff₀ hd]
    constructor <;> intro h <;> nlinarith
  · rw [div_lt_iff₀ hd]
    constructor <;> intro h <;> nlinarith

abbrev OrderedPair (m : ℕ) := {p : Fin m × Fin m // p.1 < p.2}
abbrev DistinctPairs (m : ℕ) := {pq : OrderedPair m × OrderedPair m // pq.1 ≠ pq.2}

/-- A linear equation in the second endpoint detecting coincident pair crossings. -/
def coincidence {m : ℕ} (a : Fin m → ℝ) (p q : OrderedPair m) :
    (Fin m → ℝ) →ₗ[ℝ] ℝ where
  toFun b := (a q.val.2-a q.val.1)*(b p.val.1-b p.val.2) -
    (a p.val.2-a p.val.1)*(b q.val.1-b q.val.2)
  map_add' := by intro b c; simp only [Pi.add_apply]; ring
  map_smul' := by intro c b; simp [Pi.smul_apply, smul_eq_mul]; ring

private theorem unique_endpoint {m : ℕ} (p q : OrderedPair m) (hpq : p ≠ q) :
    (p.val.1 ≠ q.val.1 ∧ p.val.1 ≠ q.val.2) ∨
      (p.val.2 ≠ q.val.1 ∧ p.val.2 ≠ q.val.2) := by
  have hp := p.property
  have hq := q.property
  by_cases h₁ : p.val.1 = q.val.1
  · right
    constructor
    · intro h; have := ne_of_lt hp; exact this (h₁.trans h.symm)
    · intro h₂
      apply hpq
      apply Subtype.ext
      exact Prod.ext h₁ h₂
  · by_cases h₂ : p.val.1 = q.val.2
    · right
      constructor <;> intro h
      · have hx : p.val.2 < p.val.1 := by simpa [h₂, h] using hq
        exact (not_lt_of_ge hp.le) hx
      · exact (ne_of_lt hp) (h₂.trans h.symm)
    · exact Or.inl ⟨h₁,h₂⟩

theorem coincidence_ne_zero {m : ℕ} (a : Fin m → ℝ) (ha : StrictMono a)
    (p q : OrderedPair m) (hpq : p ≠ q) : coincidence a p q ≠ 0 := by
  have hq : 0 < a q.val.2-a q.val.1 := sub_pos.mpr (ha q.property)
  have hpne : p.val.1 ≠ p.val.2 := ne_of_lt p.property
  intro hz
  rcases unique_endpoint p q hpq with h | h
  · have he := congrArg (fun f : (Fin m → ℝ) →ₗ[ℝ] ℝ =>
        f (Pi.single p.val.1 1)) hz
    have hq₁ := Ne.symm h.1
    have hq₂ := Ne.symm h.2
    have hp₂ := Ne.symm hpne
    simp [coincidence, hp₂, hq₁, hq₂] at he
    linarith
  · have he := congrArg (fun f : (Fin m → ℝ) →ₗ[ℝ] ℝ =>
        f (Pi.single p.val.2 1)) hz
    have hq₁ := Ne.symm h.1
    have hq₂ := Ne.symm h.2
    simp [coincidence, hpne, hq₁, hq₂] at he
    linarith

def GenericSecond {m : ℕ} (a b : Fin m → ℝ) : Prop :=
  ∀ p q : OrderedPair m, p ≠ q → coincidence a p q b ≠ 0

theorem pair_time_injective_generic {m : ℕ} (a b : Fin m → ℝ)
    (ha : StrictMono a) (hg : GenericSecond a b) :
    Set.InjOn (pairTime a b) (↑(inversions b) : Set (Fin m × Fin m)) := by
  intro p hp q hq heq
  obtain ⟨hpi, hpb⟩ := (Finset.mem_filter.mp hp).2
  obtain ⟨hqi, hqb⟩ := (Finset.mem_filter.mp hq).2
  by_contra hpq
  have hd₁ : a p.2-a p.1+(b p.1-b p.2) ≠ 0 :=
    ne_of_gt (add_pos (sub_pos.mpr (ha hpi)) (sub_pos.mpr hpb))
  have hd₂ : a q.2-a q.1+(b q.1-b q.2) ≠ 0 :=
    ne_of_gt (add_pos (sub_pos.mpr (ha hqi)) (sub_pos.mpr hqb))
  have hneq := hg ⟨p,hpi⟩ ⟨q,hqi⟩ (fun h => hpq (congrArg Subtype.val h))
  apply hneq
  change (a q.2-a q.1)*(b p.1-b p.2) -
    (a p.2-a p.1)*(b q.1-b q.2) = 0
  unfold pairTime crossing at heq
  have hc := (div_eq_div_iff hd₁ hd₂).mp heq
  nlinarith

theorem finite_linear_generic {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Fintype ι]
    (μ : Measure E) [Measure.IsAddHaarMeasure μ] (L : ι → E →ₗ[ℝ] ℝ)
    (hL : ∀ i, L i ≠ 0) :
    (∀ᵐ x ∂μ, ∀ i, L i x ≠ 0) ∧
      IsOpen {x : E | ∀ i, L i x ≠ 0} ∧ Dense {x : E | ∀ i, L i x ≠ 0} := by
  have hae : ∀ᵐ x ∂μ, ∀ i, L i x ≠ 0 := by
    rw [ae_all_iff]
    intro i
    have hn : LinearMap.ker (L i) ≠ ⊤ := by
      intro h
      exact hL i (LinearMap.ker_eq_top.mp h)
    have hzero := Measure.addHaar_submodule μ (LinearMap.ker (L i)) hn
    change μ {x | L i x = 0} = 0 at hzero
    exact ae_iff.mpr (by simpa only [not_not] using hzero)
  refine ⟨hae, ?_, MeasureTheory.Measure.dense_of_ae hae⟩
  have he : {x : E | ∀ i, L i x ≠ 0} = ⋂ i, {x : E | L i x ≠ 0} := by ext x; simp
  rw [he]
  apply isOpen_iInter_of_finite
  intro i
  exact isOpen_ne_fun (L i).continuous_of_finiteDimensional continuous_const

theorem generic_second_full_measure {m : ℕ} (a : Fin m → ℝ) (ha : StrictMono a) :
    (∀ᵐ b ∂volume, GenericSecond a b) ∧
      IsOpen {b | GenericSecond a b} ∧ Dense {b | GenericSecond a b} := by
  have h := finite_linear_generic (E := Fin m → ℝ) (ι := DistinctPairs m) volume
    (fun pq => coincidence a pq.val.1 pq.val.2)
    (fun pq => coincidence_ne_zero a ha pq.val.1 pq.val.2 pq.property)
  have he : (fun b : Fin m → ℝ => ∀ pq : DistinctPairs m,
      coincidence a pq.val.1 pq.val.2 b ≠ 0) = GenericSecond a := by
    funext b
    apply propext
    constructor
    · intro h p q hpq
      exact h ⟨(p,q), hpq⟩
    · intro h pq
      exact h _ _ pq.property
  simpa only [he] using h

/- Module Family.lean -/
private theorem two_power_pair_lt {i j l : ℕ} (hij : i < j) (hjl : j < l) :
    (2:ℝ)^i + 2^j < 2^l := by
  have hi : (2:ℝ)^i < 2^j := pow_lt_pow_right₀ (by norm_num) hij
  have hl : (2:ℝ)^(j+1) ≤ 2^l := pow_le_pow_right₀ (by norm_num) (by omega)
  calc
    (2:ℝ)^i+2^j < 2*2^j := by linarith
    _ = 2^(j+1) := by rw [pow_succ]; ring
    _ ≤ 2^l := hl

/-- Distinct two-term binary sums give distinct rational collision times. -/
theorem two_power_pair_unique {i j k l : ℕ} (hij : i < j) (hkl : k < l)
    (h : (2:ℝ)^i + 2^j = 2^k + 2^l) : i=k ∧ j=l := by
  have hjl : j=l := by
    rcases lt_trichotomy j l with hlt | he | hgt
    · have hx := two_power_pair_lt hij hlt
      have hy : (0:ℝ) ≤ 2^k := by positivity
      linarith
    · exact he
    · have hx := two_power_pair_lt hkl hgt
      have hy : (0:ℝ) ≤ 2^i := by positivity
      linarith
  refine ⟨?_, hjl⟩
  rw [hjl] at h
  have hp : (2:ℝ)^i = 2^k := by linarith
  exact (pow_right_strictMono₀ (show (1:ℝ)<2 by norm_num)).injective hp

def powerStart {m : ℕ} (i : Fin m) : ℝ := 2^(i.val+1)
def powerEnd {m : ℕ} (i : Fin m) : ℝ := 4^(m+1)-(powerStart i)^2

theorem power_start_strictMono (m : ℕ) : StrictMono (@powerStart m) := by
  intro i j hij
  exact pow_lt_pow_right₀ (by norm_num) (Nat.add_lt_add_right hij 1)

theorem power_end_positive (m : ℕ) (i : Fin m) : 0 < powerEnd i := by
  have he : (powerStart i)^2 = (4:ℝ)^(i.val+1) := by
    unfold powerStart
    rw [← pow_mul, Nat.mul_comm, pow_mul]
    norm_num
  unfold powerEnd
  rw [he]
  exact sub_pos.mpr (pow_lt_pow_right₀ (by norm_num) (by omega))


theorem power_start_positive {m : ℕ} (i : Fin m) : 0 < powerStart i := by
  unfold powerStart
  positivity

theorem power_start_below {m : ℕ} (i : Fin m) : powerStart i < (4:ℝ)^(m+1) := by
  have he : (4:ℝ)^(m+1) = (2:ℝ)^(2*(m+1)) := by
    rw [pow_mul]
    norm_num
  rw [he]
  exact pow_lt_pow_right₀ (by norm_num) (by omega)

theorem power_end_below {m : ℕ} (i : Fin m) : powerEnd i < (4:ℝ)^(m+1) := by
  have hi := power_start_positive i
  unfold powerEnd
  nlinarith

theorem power_end_strictAnti (m : ℕ) : StrictAnti (@powerEnd m) := by
  intro i j hij
  have h := power_start_strictMono m hij
  have hi : 0 < powerStart i := by unfold powerStart; positivity
  have hj : 0 < powerStart j := by unfold powerStart; positivity
  unfold powerEnd
  nlinarith


/-- The explicit family fits the fixed unit height cap after one scaling. -/
theorem normalized_power_times {m : ℕ} (i : Fin m) :
    0 < powerStart i / (4:ℝ)^(m+1) ∧ powerStart i / (4:ℝ)^(m+1) < 1 ∧
    0 < powerEnd i / (4:ℝ)^(m+1) ∧ powerEnd i / (4:ℝ)^(m+1) < 1 := by
  have hM : (0:ℝ) < 4^(m+1) := by positivity
  exact ⟨div_pos (power_start_positive i) hM,
    (div_lt_one hM).mpr (power_start_below i),
    div_pos (power_end_positive m i) hM,
    (div_lt_one hM).mpr (power_end_below i)⟩

theorem power_crossing_formula {m : ℕ} (i j : Fin m) (hij : i < j) :
    pairTime powerStart powerEnd (i,j) = 1/(1+powerStart i+powerStart j) := by
  have hp := power_start_strictMono m hij
  have hi : 0 < powerStart i := by unfold powerStart; positivity
  have hj : 0 < powerStart j := by unfold powerStart; positivity
  have hd : 1+powerStart i+powerStart j ≠ 0 := by positivity
  have hn : powerStart j-powerStart i ≠ 0 := sub_ne_zero.mpr (ne_of_gt hp)
  have hden : powerStart j-powerStart i+(powerEnd i-powerEnd j) =
      (powerStart j-powerStart i)*(1+powerStart i+powerStart j) := by
    unfold powerEnd
    ring
  unfold pairTime crossing
  rw [hden]
  field_simp [hd, hn]

/-- Every inverted pair is a distinct isolated event in the explicit family. -/
theorem power_crossings_injective (m : ℕ) :
    Set.InjOn (pairTime (@powerStart m) powerEnd)
      (↑(inversions (@powerEnd m)) : Set (Fin m × Fin m)) := by
  intro p hp q hq h
  have hp' := (Finset.mem_filter.mp hp).2.1
  have hq' := (Finset.mem_filter.mp hq).2.1
  rw [power_crossing_formula p.1 p.2 hp', power_crossing_formula q.1 q.2 hq'] at h
  have hdenp : 1+powerStart p.1+powerStart p.2 ≠ 0 := by
    unfold powerStart; positivity
  have hdenq : 1+powerStart q.1+powerStart q.2 ≠ 0 := by
    unfold powerStart; positivity
  have he := (div_eq_div_iff hdenp hdenq).mp h
  have hs : powerStart p.1+powerStart p.2 = powerStart q.1+powerStart q.2 := by linarith
  have hpair := two_power_pair_unique
    (Nat.add_lt_add_right hp' 1) (Nat.add_lt_add_right hq' 1) hs
  apply Prod.ext <;> apply Fin.ext <;> omega

theorem power_event_count (m : ℕ) :
    ((inversions (@powerEnd m)).image (pairTime powerStart powerEnd)).card = m.choose 2 := by
  rw [simple_event_count _ _ (power_crossings_injective m)]
  exact inversion_count_reverse powerEnd (power_end_strictAnti m)

/-- A linear factor gap, with a matching order upper bound from cluster separation. -/
theorem reversal_ratio_bounds (k : ℕ) :
    ((k:ℝ)+2)/4 ≤ ((k+2).choose 2 : ℝ)/(reversalDistance k : ℝ) ∧
      ((k+2).choose 2 : ℝ)/(reversalDistance k : ℝ) ≤ ((k:ℝ)+2)/2 := by
  obtain ⟨hlo, hhi⟩ := reversal_distance_bounds k
  have hlo' : (k:ℝ)+1 ≤ (reversalDistance k : ℝ) := by exact_mod_cast hlo
  have hhi' : (reversalDistance k : ℝ) ≤ 2*(k:ℝ)+1 := by exact_mod_cast hhi
  have hk : (0:ℝ) ≤ k := Nat.cast_nonneg k
  have hpos : (0:ℝ) < reversalDistance k := by linarith
  rw [Nat.cast_choose_two]
  push_cast
  constructor
  · apply (le_div_iff₀ hpos).mpr
    have hm := mul_le_mul_of_nonneg_left hhi' (show (0:ℝ) ≤ (k:ℝ)+2 by linarith)
    nlinarith
  · apply (div_le_iff₀ hpos).mpr
    have hm := mul_le_mul_of_nonneg_left hlo' (show (0:ℝ) ≤ (k:ℝ)+2 by linarith)
    nlinarith

theorem reversal_shortcut_is_strict (k : ℕ) (hk : 2 ≤ k) :
    reversalDistance k < (k+2).choose 2 := by
  have hhi := (reversal_distance_bounds k).2
  have hr : (2*k+1:ℕ) < (k+2).choose 2 := by
    have hk' : (2:ℝ) ≤ k := by exact_mod_cast hk
    have hprod : (0:ℝ) < (k:ℝ)*((k:ℝ)-1) := mul_pos (by linarith) (by linarith)
    have hc : ((k+2).choose 2 : ℝ) = ((k:ℝ)+2)*((k:ℝ)+1)/2 := by
      rw [Nat.cast_choose_two]
      push_cast
      ring
    have h : (2:ℝ)*(k:ℝ)+1 < ((k+2).choose 2 : ℝ) := by rw [hc]; nlinarith
    exact_mod_cast h
  exact lt_of_le_of_lt hhi hr

/- Module Blocks.lean -/
/-! Pair counts within common hierarchy groups and prefix blocks. -/




/-- A common prefix boundary for an actual permutation of merger positions. -/
def CommonCut {m : ℕ} (σ : Equiv.Perm (Fin m)) (k : ℕ) : Prop :=
  ∀ i, (i.val < k ↔ (σ i).val < k)

/-- An inversion of an actual permutation cannot cross a common prefix cut. -/
theorem common_cut_no_inversion {m : ℕ} (σ : Equiv.Perm (Fin m))
    (k : ℕ) (hc : CommonCut σ k) (i j : Fin m)
    (hi : i.val < k) (hj : k ≤ j.val) : σ i < σ j := by
  have hi' : (σ i).val < k := (hc i).mp hi
  have hj' : ¬ (σ j).val < k := fun h => (not_lt_of_ge hj) ((hc j).mpr h)
  change (σ i).val < (σ j).val
  omega

def blockDefect (bs : List ℕ) : ℕ := (bs.map (fun b => b-1)).sum

def blockPairs (bs : List ℕ) : ℕ := (bs.map (fun b => b.choose 2)).sum

theorem choose_increment_merge (r s : ℕ) :
    (r+1).choose 2 + (s+1).choose 2 ≤ (r+s+1).choose 2 := by
  have he (k : ℕ) : ((k+1).choose 2 : ℝ) = (k:ℝ)*((k:ℝ)+1)/2 := by
    rw [Nat.cast_choose_two]
    push_cast
    ring
  have hp : (0:ℝ) ≤ (r:ℝ)*(s:ℝ) := mul_nonneg (Nat.cast_nonneg r) (Nat.cast_nonneg s)
  have h : ((r+1).choose 2 : ℝ) + ((s+1).choose 2 : ℝ) ≤
      ((r+s+1).choose 2 : ℝ) := by
    rw [he r, he s, he (r+s)]
    push_cast
    nlinarith
  exact_mod_cast h

/-- Combining positive blocks never increases the maximal pair count for a
fixed sum of block-size-minus-one defects. -/
theorem block_pairs_bound (bs : List ℕ) (hpos : ∀ b ∈ bs, 0 < b) :
    blockPairs bs ≤ (blockDefect bs+1).choose 2 := by
  induction bs with
  | nil => norm_num [blockPairs, blockDefect]
  | cons b bs ih =>
      have hb : 1 ≤ b := hpos b (by simp)
      have hs : ∀ c ∈ bs, 0 < c := fun c hc => hpos c (by simp [hc])
      have hi := ih hs
      have hm := choose_increment_merge (b-1) (blockDefect bs)
      rw [Nat.sub_add_cancel hb] at hm
      simp only [blockPairs, blockDefect, List.map_cons, List.sum_cons] at hi hm ⊢
      omega

/-- The defect equals the number of non-boundary positions. -/
theorem block_defect_add_length (bs : List ℕ) (hpos : ∀ b ∈ bs, 0 < b) :
    blockDefect bs + bs.length = bs.sum := by
  induction bs with
  | nil => simp [blockDefect]
  | cons b bs ih =>
      have hb : 1 ≤ b := hpos b (by simp)
      have hi := ih (fun c hc => hpos c (by simp [hc]))
      simp only [blockDefect, List.map_cons, List.sum_cons, List.length_cons] at hi ⊢
      omega

theorem block_defect_bound (bs : List ℕ) (hne : bs ≠ [])
    (hpos : ∀ b ∈ bs, 0 < b) : blockDefect bs+1 ≤ bs.sum := by
  have h := block_defect_add_length bs hpos
  have hl : 0 < bs.length := List.length_pos_iff.mpr hne
  omega

theorem zero_block_defect_no_pairs (bs : List ℕ) (hpos : ∀ b ∈ bs, 0 < b)
    (hz : blockDefect bs = 0) : blockPairs bs = 0 := by
  have h := block_pairs_bound bs hpos
  rw [hz] at h
  norm_num at h
  exact h

/-- Uniform ordinary-NNI ratio bound from actual inversion-block counts and
the clade-difference lower bound. The distinct-topology assumption is explicit. -/
theorem itinerary_ratio_from_blocks (bs : List ℕ) (K D : ℕ) (hne : bs ≠ [])
    (hpos : ∀ b ∈ bs, 0 < b) (hr : 0 < blockDefect bs)
    (hK : K ≤ blockPairs bs) (hD : blockDefect bs ≤ D) :
    (K:ℝ)/(D:ℝ) ≤ ((blockDefect bs:ℝ)+1)/2 ∧
      (K:ℝ)/(D:ℝ) ≤ (bs.sum:ℝ)/2 := by
  have hp : (0:ℝ) < D := by exact_mod_cast lt_of_lt_of_le hr hD
  have hd : (blockDefect bs:ℝ) ≤ D := by exact_mod_cast hD
  have hk : (K:ℝ) ≤ ((blockDefect bs+1).choose 2:ℝ) := by
    exact_mod_cast hK.trans (block_pairs_bound bs hpos)
  rw [Nat.cast_choose_two] at hk
  push_cast at hk
  have hnonneg : (0:ℝ) ≤ (blockDefect bs:ℝ)+1 := by positivity
  have hmul := mul_le_mul_of_nonneg_right hd hnonneg
  have hfirst : (K:ℝ)/(D:ℝ) ≤ ((blockDefect bs:ℝ)+1)/2 := by
    apply (div_le_iff₀ hp).mpr
    nlinarith
  refine ⟨hfirst, hfirst.trans ?_⟩
  have hb : (blockDefect bs:ℝ)+1 ≤ (bs.sum:ℝ) := by
    exact_mod_cast block_defect_bound bs hne hpos
  linarith

/- Module Separation.lean -/
/-! Clade isolation on supporting trees and coordinate flags. -/



def EdgeInternal {V I : Type*} (edge : I → V × V) (C : Set V) (e : I) : Prop :=
  (edge e).1 ∈ C ∧ (edge e).2 ∈ C

def EdgeBoundary {V I : Type*} (edge : I → V × V) (C : Set V) (e : I) : Prop :=
  ((edge e).1 ∈ C ∧ (edge e).2 ∉ C) ∨
    ((edge e).1 ∉ C ∧ (edge e).2 ∈ C)

def SeparatedClade {V I : Type*} (edge : I → V × V) (C : Set V) (h : I → ℝ) : Prop :=
  ∀ e f, EdgeInternal edge C e → EdgeBoundary edge C f → h e < h f

/-- A separated internal edge cannot collide with a boundary edge. -/
theorem internal_boundary_ne {V I : Type*} (edge : I → V × V)
    (C : Set V) (h : I → ℝ) (hsep : SeparatedClade edge C h)
    (e f : I) (he : EdgeInternal edge C e) (hf : EdgeBoundary edge C f) :
    h e ≠ h f :=
  ne_of_lt (hsep e f he hf)

theorem affine_strict_order (a b c d s : ℝ) (hac : a < c) (hbd : b < d)
    (hs : 0 ≤ s) (hs' : s ≤ 1) : affine a b s < affine c d s := by
  have h := no_crossing_same_sign (a-c) (b-d) s (sub_neg.mpr hac) (sub_neg.mpr hbd) hs hs'
  unfold affine at h ⊢
  nlinarith

/-- A common endpoint clade remains separated from every boundary edge. -/
theorem separated_clade_affine {V I : Type*} (edge : I → V × V) (C : Set V)
    (a b : I → ℝ) (ha : SeparatedClade edge C a) (hb : SeparatedClade edge C b)
    (s : ℝ) (hs : 0 ≤ s) (hs' : s ≤ 1) :
    SeparatedClade edge C (fun e => affine (a e) (b e) s) := by
  intro e f he hf
  exact affine_strict_order _ _ _ _ s (ha e f he hf) (hb e f he hf) hs hs'

def ActiveStep {V I : Type*} (edge : I → V × V) (h : I → ℝ)
    (t : ℝ) (x y : V) : Prop :=
  ∃ f, h f < t ∧ (edge f = (x,y) ∨ edge f = (y,x))

/-- At the height of an internal edge no active step can cross its clade boundary. -/
theorem active_step_preserves_clade {V I : Type*} (edge : I → V × V)
    (C : Set V) (h : I → ℝ) (hsep : SeparatedClade edge C h)
    (e : I) (he : EdgeInternal edge C e) (t : ℝ) (het : h e = t)
    {x y : V} (hstep : ActiveStep edge h t x y) : x ∈ C ↔ y ∈ C := by
  classical
  obtain ⟨f,hft,hxy⟩ := hstep
  have hnot : ¬ EdgeBoundary edge C f := by
    intro hf
    have hlt := hsep e f he hf
    rw [het] at hlt
    exact (not_lt_of_gt hlt) hft
  have hiff : (edge f).1 ∈ C ↔ (edge f).2 ∈ C := by
    constructor
    · intro hx
      by_contra hy
      exact hnot (Or.inl ⟨hx,hy⟩)
    · intro hy
      by_contra hx
      exact hnot (Or.inr ⟨hx,hy⟩)
  rcases hxy with hxy | hyx
  · simpa only [hxy, Prod.fst, Prod.snd] using hiff
  · simpa only [hyx, Prod.fst, Prod.snd] using hiff.symm

/-- Hence active forest components incident to internal and outside edges
cannot coincide across a preserved common-clade boundary. -/
theorem active_reach_preserves_clade {V I : Type*} (edge : I → V × V)
    (C : Set V) (h : I → ℝ) (hsep : SeparatedClade edge C h)
    (e : I) (he : EdgeInternal edge C e) (t : ℝ) (het : h e = t)
    {x y : V} (hpath : Relation.ReflTransGen (ActiveStep edge h t) x y) :
    x ∈ C ↔ y ∈ C := by
  induction hpath with
  | refl => exact Iff.rfl
  | tail _ hstep ih =>
      exact ih.trans (active_step_preserves_clade edge C h hsep e he t het hstep)

open Submodule

def coords {I V : Type*} [AddCommGroup V] [Module ℝ V] (u : I → V) (S : Set I) :=
  span ℝ (u '' S)

theorem prefix_shear {I V : Type*} [DecidableEq I] [AddCommGroup V] [Module ℝ V]
    (u : I → V) (S : Set I) (i j : I) (hne : i ≠ j)
    (hpre : j ∈ S → i ∈ S) (c : ℝ) :
    coords (Function.update u j (u j + c • u i)) S = coords u S := by
  let v := Function.update u j (u j + c • u i)
  have hi : v i = u i := Function.update_of_ne hne _ _
  have hj : v j = u j + c • u i := Function.update_self _ _ _
  have mem (w : I → V) (k : I) (hk : k ∈ S) : w k ∈ coords w S :=
    subset_span (Set.mem_image_of_mem w hk)
  apply le_antisymm
  · apply span_le.mpr
    rintro _ ⟨k,hk,rfl⟩
    change v k ∈ coords u S
    by_cases h : k = j
    · subst k
      rw [hj]
      exact add_mem (mem _ _ hk) (smul_mem _ _ (mem _ _ (hpre hk)))
    rw [show v k = u k from Function.update_of_ne h _ _]
    exact mem _ _ hk
  · apply span_le.mpr
    rintro _ ⟨k,hk,rfl⟩
    change u k ∈ coords v S
    by_cases h : k = j
    · subst k
      rw [show u j = v j - c • v i by rw [hi,hj,add_sub_cancel_right]]
      exact sub_mem (mem _ _ hk) (smul_mem _ _ (mem _ _ (hpre hk)))
    rw [← show v k = u k from Function.update_of_ne h _ _]
    exact mem _ _ hk

theorem coords_inf {I V : Type*} [AddCommGroup V] [Module ℝ V]
    (u : Module.Basis I ℝ V) (S T : Set I) :
    coords u S ⊓ coords u T = coords u (S ∩ T) := by
  ext x
  simp only [coords, Submodule.mem_inf, u.mem_span_image, Set.subset_inter_iff]

theorem coords_sup {I V : Type*} [AddCommGroup V] [Module ℝ V]
    (u : I → V) (S T : Set I) :
    coords u S ⊔ coords u T = coords u (S ∪ T) := by
  rw [coords,coords,coords,Set.image_union,span_union]

theorem relative_rank_test {I V : Type*} [AddCommGroup V] [Module ℝ V]
    (u : Module.Basis I ℝ V) (S T : Set I) (i : I) (hi : i ∉ S) :
    coords u (insert i S) ≤ coords u S ⊔ coords u T ↔ i ∈ T := by
  rw [coords_sup]
  constructor
  · intro h
    have hm : u i ∈ coords u (insert i S) := u.self_mem_span_image.mpr (Set.mem_insert _ _)
    exact (u.self_mem_span_image.mp (h hm)).resolve_left hi
  · intro ht
    exact span_mono (Set.image_mono (Set.insert_subset (Or.inr ht) Set.subset_union_left))

theorem forced_middle {I V : Type*} [AddCommGroup V] [Module ℝ V]
    (u : Module.Basis I ℝ V) (S T : Set I) (i j : I) (hi : i ∉ T) (hj : j ∈ T) :
    coords u S ⊔ (coords u (insert i (insert j S)) ⊓ coords u T) =
      coords u (insert j S) := by
  rw [coords_inf,coords_sup]
  congr 1
  ext k
  simp only [Set.mem_union,Set.mem_inter_iff,Set.mem_insert_iff]
  grind

theorem threshold_sandwich {I V : Type*} [AddCommGroup V] [Module ℝ V]
    (u : Module.Basis I ℝ V) (a b : I → ℝ) (x y s : ℝ) (hs : 0 ≤ s) (ht : s ≤ 1) :
    coords u {i | a i ≤ x} ⊓ coords u {i | b i ≤ y} ≤
      coords u {i | affine (a i) (b i) s ≤ affine x y s} ∧
    coords u {i | affine (a i) (b i) s ≤ affine x y s} ≤
      coords u {i | a i ≤ x} ⊔ coords u {i | b i ≤ y} := by
  rw [coords_inf,coords_sup]
  constructor
  · apply span_mono
    apply Set.image_mono
    intro i h
    exact add_le_add (mul_le_mul_of_nonneg_left h.1 (sub_nonneg.mpr ht))
      (mul_le_mul_of_nonneg_left h.2 hs)
  · apply span_mono
    apply Set.image_mono
    intro i h
    by_cases hi : a i ≤ x
    · exact Or.inl hi
    exact Or.inr (le_of_not_gt (fun hj =>
      (affine_strict_order x y (a i) (b i) s (lt_of_not_ge hi) hj hs ht).not_ge h))

theorem simultaneous_prefix {I V : Type*} [AddCommGroup V] [Module ℝ V]
    (u : Module.Basis I ℝ V) (L H T : Set I) (h : L ⊆ H) :
    coords u H ⊓ (coords u L ⊔ coords u T) = coords u (L ∪ (H ∩ T)) := by
  rw [coords_sup, coords_inf]
  congr 1
  ext i
  simp only [Set.mem_inter_iff, Set.mem_union]
  grind

theorem prefix_pair {I V : Type*} [AddCommGroup V] [Module ℝ V]
    (u : Module.Basis I ℝ V) (L H T : Set I) (h : L ⊆ H) (v : V) :
    v ∈ coords u (L ∪ (H ∩ T)) ↔ v ∈ coords u H ∧ v ∈ coords u L ⊔ coords u T := by
  rw [← simultaneous_prefix u L H T h]
  rfl

theorem block_coordinate {I : Type*} (a b : I → ℝ) (w s : ℝ) (hs : 0 < s) (ht : s < 1)
    (i j : I) (h₁ : affine (a i) (b i) s = w)
    (h₂ : affine (a j) (b j) s = w) (hij : a i < a j) : b j < b i := by
  unfold affine at *
  by_contra! h
  have hle := mul_le_mul_of_nonneg_left h hs.le
  have hlt := mul_lt_mul_of_pos_left hij (sub_pos.mpr ht)
  linarith

end GeodesicNNIGapChallenge
