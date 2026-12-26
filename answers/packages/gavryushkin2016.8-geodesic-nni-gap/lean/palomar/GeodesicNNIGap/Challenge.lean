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
  sorry

/-- Orthonormal flag increments give orthonormal rank-one projectors. -/
theorem outer_orthogonal {d k : ℕ} (u : Fin k → Fin d → ℝ)
    (hu : ∀ i j, vecDot (u i) (u j) = if i = j then 1 else 0) :
    ∀ i j, frob (outer (u i)) (outer (u j)) = if i = j then 1 else 0 := by
  sorry

/-- The exact within-chamber squared-length calculation. -/
theorem feature_sq {d k : ℕ} (a : Fin k → ℝ) (P : Fin k → Mat d)
    (hP : ∀ i j, frob (P i) (P j) = if i = j then 1 else 0) :
    frob (featureSum a P) (featureSum a P) = ∑ i, (a i)^2 := by
  sorry

theorem feature_sub {d k : ℕ} (a b : Fin k → ℝ) (P : Fin k → Mat d) :
    featureSum a P - featureSum b P = featureSum (fun i => a i - b i) P := by
  sorry

theorem feature_distance_sq {d k : ℕ} (a b : Fin k → ℝ) (P : Fin k → Mat d)
    (hP : ∀ i j, frob (P i) (P j) = if i = j then 1 else 0) :
    frob (featureSum a P - featureSum b P)
      (featureSum a P - featureSum b P) = ∑ i, (a i - b i)^2 := by
  sorry

/-- Equal-time blocks depend only on their endpoint projectors. -/
theorem tied_block_telescopes {d : ℕ} (P : ℕ → Mat d) (t : ℝ) (n : ℕ) :
    (∑ j ∈ Finset.range n, t • (P (j+1) - P j)) = t • (P n - P 0) := by
  sorry

theorem tied_block_refinement_invariant {d : ℕ} (P Q : ℕ → Mat d)
    (t : ℝ) (n m : ℕ) (h0 : P 0 = Q 0) (h1 : P n = Q m) :
    (∑ j ∈ Finset.range n, t • (P (j+1) - P j)) =
      ∑ j ∈ Finset.range m, t • (Q (j+1) - Q j) := by
  sorry

private theorem frob_self_nonneg {d : ℕ} (A : Mat d) : 0 ≤ frob A A := by
  unfold frob
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => mul_self_nonneg _

theorem flatten_norm_sq {d : ℕ} (A : Mat d) : ‖flatten A‖^2 = frob A A := by
  sorry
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
  sorry

/-- A path attaining the feature chord is globally shortest over all charts. -/
theorem calibrated_path_is_shortest {X V : Type*} [PseudoMetricSpace V]
    (chart : X → X → Prop) (cost : X → X → ℝ) (F : X → V)
    (hstep : ∀ u v, chart u v → dist (F u) (F v) ≤ cost u v)
    (p q : ℕ → X) (n m : ℕ) (hq : ChartChain chart q m)
    (hstart : q 0 = p 0) (hend : q m = p n)
    (hattain : chainCost cost p n = dist (F (p 0)) (F (p n))) :
    chainCost cost p n ≤ chainCost cost q m := by
  sorry

def affinePoint {V : Type*} [AddCommGroup V] [Module ℝ V]
    (x y : V) (t : ℝ) : V := (1-t) • x + t • y

theorem affine_difference {V : Type*} [AddCommGroup V] [Module ℝ V]
    (x y : V) (s t : ℝ) :
    affinePoint x y t - affinePoint x y s = (t-s) • (y-x) := by
  sorry

theorem affine_segment_length {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] (x y : V) (s t : ℝ) (hst : s ≤ t) :
    dist (affinePoint x y s) (affinePoint x y t) = (t-s) * ‖y-x‖ := by
  sorry

theorem scalar_steps_telescope (s : ℕ → ℝ) (n : ℕ) :
    (∑ k ∈ Finset.range n, (s (k+1)-s k)) = s n-s 0 := by
  sorry

/-- The compact affine lift has exactly the chord length, for any subdivision. -/
theorem affine_chain_length {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] (x y : V) (s : ℕ → ℝ) (n : ℕ)
    (hs : ∀ k < n, s k ≤ s (k+1)) (h0 : s 0 = 0) (hn : s n = 1) :
    (∑ k ∈ Finset.range n,
      dist (affinePoint x y (s k)) (affinePoint x y (s (k+1)))) = ‖y-x‖ := by
  sorry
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
  sorry

theorem Moves.comb {k : ℕ} {a b : Tree} (h : Moves k a b) (xs : List Tree) :
    Moves k (comb a xs) (comb b xs) := by
  sorry

/-- Any adjacent swap of attached subtrees is one actual rooted NNI. -/
theorem adjacent_comb_swap (a b c : Tree) (xs ys : List Tree) :
    Moves 1 (comb a (xs ++ b :: c :: ys))
      (comb a (xs ++ c :: b :: ys)) := by
  sorry

/-- The unrestricted shortcut works also for arbitrary substituted subtrees. -/
theorem reverse_comb_shortcut (a x z : Tree) (xs : List Tree) :
    Moves (2 * xs.length + 1)
      (comb (fork a x) (xs ++ [z]))
      (comb (fork a z) (xs.reverse ++ [x])) := by
  sorry

theorem Moves.taxa_eq {k : ℕ} {a b : Tree} (h : Moves k a b) : taxa a = taxa b := by
  sorry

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
  sorry


def leafBag : Tree → Multiset ℕ
  | leaf a => {a}
  | fork a b => leafBag a + leafBag b

theorem Moves.leafBag_eq {k : ℕ} {a b : Tree} (h : Moves k a b) :
    leafBag a = leafBag b := by
  sorry

theorem Moves.preserves_distinct_taxa {k : ℕ} {a b : Tree} (h : Moves k a b)
    (ha : (leafBag a).Nodup) : (leafBag b).Nodup := by
  sorry

def forward : ℕ → Tree
  | 0 => leaf 0
  | n+1 => fork (forward n) (leaf (n+1))

def middle (k : ℕ) : List Tree := (List.range k).map (fun i => leaf (i+2))

def start (k : ℕ) : Tree :=
  comb (fork (leaf 0) (leaf 1)) (middle k ++ [leaf (k+2)])

def finish (k : ℕ) : Tree :=
  comb (fork (leaf 0) (leaf (k+2))) ((middle k).reverse ++ [leaf 1])

theorem start_eq_forward (k : ℕ) : start k = forward (k+2) := by
  sorry

theorem forward_taxa (m : ℕ) : taxa (forward m) = Finset.range (m+1) := by
  sorry

theorem forward_clusters (m : ℕ) : clusters (forward m) =
    (Finset.range m).image (fun i => Finset.range (i+2)) := by
  sorry

theorem forward_cluster_card (m : ℕ) : (clusters (forward m)).card = m := by
  sorry

theorem forward_last_only_at_root (m : ℕ) (C : Finset ℕ)
    (hC : C ∈ clusters (forward m)) (hm : m ∈ C) :
    C = Finset.range (m+1) := by
  sorry

theorem comb_clusters_contain (a : Tree) (xs : List Tree) (v : ℕ)
    (ha : v ∈ taxa a) (hca : ∀ C ∈ clusters a, v ∈ C)
    (hx : ∀ b ∈ xs, clusters b = ∅) :
    ∀ C ∈ clusters (comb a xs), v ∈ C := by
  sorry

theorem finish_clusters_contain_last (k : ℕ) :
    ∀ C ∈ clusters (finish k), k+2 ∈ C := by
  sorry

theorem reversal_shortcut (k : ℕ) : Moves (2*k+1) (start k) (finish k) := by
  sorry

/-- The clade lower bound applies to every ordinary-NNI derivation. -/
theorem reversal_path_lower_bound (k r : ℕ) (h : Moves r (start k) (finish k)) :
    k+1 ≤ r := by
  sorry

open scoped Classical in
noncomputable def reversalDistance (k : ℕ) : ℕ :=
  Nat.find (show ∃ r, Moves r (start k) (finish k) from ⟨_, reversal_shortcut k⟩)

theorem reversal_distance_bounds (k : ℕ) :
    k+1 ≤ reversalDistance k ∧ reversalDistance k ≤ 2*k+1 := by
  sorry

def indicator3 (x y z : ℕ) (s : Multiset ℕ) : ℕ :=
  if x ∈ s ∧ y ∈ s ∧ z ∉ s then 1 else 0

def depth3 (x y z : ℕ) : Tree → ℕ
  | leaf _ => 0
  | fork a b => depth3 x y z a + depth3 x y z b +
    indicator3 x y z (leafBag a + leafBag b)

theorem indicator3_le (x y z : ℕ) (s : Multiset ℕ) : indicator3 x y z s ≤ 1 := by
  sorry

theorem Moves.depth3_bound {r : ℕ} {u v : Tree} (h : Moves r u v) (x y z : ℕ) :
    depth3 x y z u ≤ depth3 x y z v + r ∧ depth3 x y z v ≤ depth3 x y z u + r := by
  sorry

theorem Moves.split_at {r : ℕ} {a b : Tree} (h : Moves r a b) (i : ℕ) (hi : i ≤ r) :
    ∃ c, Moves i a c ∧ Moves (r-i) c b := by
  sorry

theorem depth3_support {x y z : ℕ} {a : Tree} (h : 0 < depth3 x y z a) :
    x ∈ leafBag a ∧ y ∈ leafBag a := by
  sorry

theorem depth3_exclusive (x y z : ℕ) (a : Tree) (hx : (leafBag a).count x ≤ 1) :
    depth3 x y z a = 0 ∨ depth3 x z y a = 0 := by
  sorry

theorem triplet_bound {r x y z : ℕ} {a b : Tree} (h : Moves r a b)
    (hx : (leafBag a).count x ≤ 1) (ha : 0 < depth3 x y z a)
    (hb : 0 < depth3 x z y b) :
    depth3 x y z a + depth3 x z y b ≤ r + 1 := by
  sorry

theorem comb_depth3 (x y z : ℕ) (a : Tree) (xs : List Tree)
    (hx : x ∈ leafBag a) (hy : y ∈ leafBag a) (hz : z ∉ leafBag a)
    (hxs : ∀ t ∈ xs, ∃ i, t = leaf i ∧ i ≠ x ∧ i ≠ z) :
    depth3 x y z (comb a xs) = depth3 x y z a + xs.length ∧
    (leafBag (comb a xs)).count x = (leafBag a).count x := by
  sorry

theorem reversal_depths (k : ℕ) :
    depth3 0 1 (k+2) (start k) = k+1 ∧
    depth3 0 (k+2) 1 (finish k) = k+1 ∧ (leafBag (start k)).count 0 = 1 := by
  sorry

theorem reversal_exact (k : ℕ) : reversalDistance k = 2*k+1 := by
  sorry

theorem reversal_excess (k : ℕ) :
    (k+2).choose 2 = reversalDistance k + k.choose 2 := by
  sorry
/-! Affine crossings, inversion counts and genericity. -/

open scoped BigOperators
open MeasureTheory Filter
open scoped Topology



def affine (x y s : ℝ) : ℝ := (1-s)*x+s*y

def crossing (u v : ℝ) : ℝ := u/(u+v)


/-- Common nonzero scaling leaves every pair crossing unchanged. -/
theorem crossing_scale (u v c : ℝ) (hc : c ≠ 0) :
    crossing (c*u) (c*v) = crossing u v := by
  sorry

theorem positive_crossing (u v : ℝ) (hu : 0 < u) (hv : 0 < v) :
    0 < crossing u v ∧ crossing u v < 1 ∧
      affine (-u) v (crossing u v) = 0 := by
  sorry

theorem crossing_unique (u v s : ℝ) (huv : u+v ≠ 0)
    (h : affine (-u) v s = 0) : s = crossing u v := by
  sorry

theorem no_crossing_same_sign (u v s : ℝ) (hu : u < 0) (hv : v < 0)
    (hs : 0 ≤ s) (hs' : s ≤ 1) : affine u v s < 0 := by
  sorry

def inversions {m : ℕ} (b : Fin m → ℝ) : Finset (Fin m × Fin m) :=
  Finset.univ.filter (fun p => p.1 < p.2 ∧ b p.2 < b p.1)

def pairTime {m : ℕ} (a b : Fin m → ℝ) (p : Fin m × Fin m) : ℝ :=
  crossing (a p.2-a p.1) (b p.1-b p.2)

theorem inversion_crossing {m : ℕ} (a b : Fin m → ℝ) (ha : StrictMono a)
    (p : Fin m × Fin m) (hp : p ∈ inversions b) :
    0 < pairTime a b p ∧ pairTime a b p < 1 ∧
      affine (a p.1) (b p.1) (pairTime a b p) =
        affine (a p.2) (b p.2) (pairTime a b p) := by
  sorry

theorem crossing_implies_inversion {m : ℕ} (a b : Fin m → ℝ) (ha : StrictMono a)
    (hb : Function.Injective b) (i j : Fin m) (hij : i < j) (s : ℝ)
    (hs : 0 < s) (hs' : s < 1)
    (heq : affine (a i) (b i) s = affine (a j) (b j) s) :
    (i,j) ∈ inversions b := by
  sorry


/-- An interior collision determines the crossing parameter. -/
theorem collision_time_unique {m : ℕ} (a b : Fin m → ℝ) (ha : StrictMono a)
    (p : Fin m × Fin m) (hp : p ∈ inversions b) (s : ℝ)
    (heq : affine (a p.1) (b p.1) s = affine (a p.2) (b p.2) s) :
    s = pairTime a b p := by
  sorry

/-- Injectivity of pair times rules out a third coordinate at an event. -/
theorem simple_collision_isolated {m : ℕ} (a b : Fin m → ℝ)
    (ha : StrictMono a) (hb : Function.Injective b)
    (hinj : Set.InjOn (pairTime a b) (↑(inversions b) : Set (Fin m × Fin m)))
    (p : Fin m × Fin m) (hp : p ∈ inversions b) (k : Fin m)
    (hki : k ≠ p.1) (hkj : k ≠ p.2) :
    affine (a k) (b k) (pairTime a b p) ≠
      affine (a p.1) (b p.1) (pairTime a b p) := by
  sorry

theorem inversion_count_reverse {m : ℕ} (b : Fin m → ℝ) (hb : StrictAnti b) :
    (inversions b).card = m.choose 2 := by
  sorry

theorem simple_event_count {m : ℕ} (a b : Fin m → ℝ)
    (hinj : Set.InjOn (pairTime a b) (↑(inversions b) : Set (Fin m × Fin m))) :
    ((inversions b).image (pairTime a b)).card = (inversions b).card := by
  sorry

/-- A quantitative lower margin for any noncrossing coordinate at a collision. -/
theorem ordering_stable_near (x y x' y' s ε : ℝ)
    (hε : 0 < ε) (hgap : ε < |affine x y s - affine x' y' s|)
    (t : ℝ) (hnear : |(t-s)*((y-x)-(y'-x'))| < ε) :
    (affine x y t - affine x' y' t) * (affine x y s - affine x' y' s) > 0 := by
  sorry


/-- At an isolated collision no third coordinate can lie between the colliding
pair in a sufficiently small neighborhood. This is the adjacency bridge. -/
theorem isolated_collision_adjacent_near {ι : Type*} [Fintype ι]
    (u : ι → ℝ → ℝ) (hu : ∀ k, Continuous (u k)) (i j : ι) (s : ℝ)
    (heq : u i s = u j s)
    (hisolated : ∀ k, k ≠ i → k ≠ j → u k s ≠ u i s) :
    ∀ᶠ t in 𝓝 s, ∀ k, k ≠ i → k ≠ j →
      (u k t < u i t ∧ u k t < u j t) ∨
        (u i t < u k t ∧ u j t < u k t) := by
  sorry

def coordinateRank {ι : Type*} [Fintype ι] (h : ι → ℝ) (i : ι) : ℕ :=
  (Finset.univ.filter (fun k => h k < h i)).card

/-- A unique sorted coordinate without another value between it and the next
one has consecutive rank, not merely a crossing certificate. -/
theorem consecutive_ranks {ι : Type*} [Fintype ι] [DecidableEq ι]
    (h : ι → ℝ) (hinj : Function.Injective h) (i j : ι) (hij : h i < h j)
    (hgap : ∀ k, ¬ (h i < h k ∧ h k < h j)) :
    coordinateRank h j = coordinateRank h i + 1 := by
  sorry

/-- The unique crossing reverses the two orders with a nonzero slope. -/
theorem crossing_order_reverses (u v s : ℝ) (hu : 0 < u) (hv : 0 < v) :
    (affine (-u) v s < 0 ↔ s < crossing u v) ∧
      (0 < affine (-u) v s ↔ crossing u v < s) := by
  sorry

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
  sorry

def GenericSecond {m : ℕ} (a b : Fin m → ℝ) : Prop :=
  ∀ p q : OrderedPair m, p ≠ q → coincidence a p q b ≠ 0

theorem pair_time_injective_generic {m : ℕ} (a b : Fin m → ℝ)
    (ha : StrictMono a) (hg : GenericSecond a b) :
    Set.InjOn (pairTime a b) (↑(inversions b) : Set (Fin m × Fin m)) := by
  sorry

theorem finite_linear_generic {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Fintype ι]
    (μ : Measure E) [Measure.IsAddHaarMeasure μ] (L : ι → E →ₗ[ℝ] ℝ)
    (hL : ∀ i, L i ≠ 0) :
    (∀ᵐ x ∂μ, ∀ i, L i x ≠ 0) ∧
      IsOpen {x : E | ∀ i, L i x ≠ 0} ∧ Dense {x : E | ∀ i, L i x ≠ 0} := by
  sorry

theorem generic_second_full_measure {m : ℕ} (a : Fin m → ℝ) (ha : StrictMono a) :
    (∀ᵐ b ∂volume, GenericSecond a b) ∧
      IsOpen {b | GenericSecond a b} ∧ Dense {b | GenericSecond a b} := by
  sorry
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
  sorry

def powerStart {m : ℕ} (i : Fin m) : ℝ := 2^(i.val+1)
def powerEnd {m : ℕ} (i : Fin m) : ℝ := 4^(m+1)-(powerStart i)^2

theorem power_start_strictMono (m : ℕ) : StrictMono (@powerStart m) := by
  sorry

theorem power_end_positive (m : ℕ) (i : Fin m) : 0 < powerEnd i := by
  sorry


theorem power_start_positive {m : ℕ} (i : Fin m) : 0 < powerStart i := by
  sorry

theorem power_start_below {m : ℕ} (i : Fin m) : powerStart i < (4:ℝ)^(m+1) := by
  sorry

theorem power_end_below {m : ℕ} (i : Fin m) : powerEnd i < (4:ℝ)^(m+1) := by
  sorry

theorem power_end_strictAnti (m : ℕ) : StrictAnti (@powerEnd m) := by
  sorry


/-- The explicit family fits the fixed unit height cap after one scaling. -/
theorem normalized_power_times {m : ℕ} (i : Fin m) :
    0 < powerStart i / (4:ℝ)^(m+1) ∧ powerStart i / (4:ℝ)^(m+1) < 1 ∧
    0 < powerEnd i / (4:ℝ)^(m+1) ∧ powerEnd i / (4:ℝ)^(m+1) < 1 := by
  sorry

theorem power_crossing_formula {m : ℕ} (i j : Fin m) (hij : i < j) :
    pairTime powerStart powerEnd (i,j) = 1/(1+powerStart i+powerStart j) := by
  sorry

/-- Every inverted pair is a distinct isolated event in the explicit family. -/
theorem power_crossings_injective (m : ℕ) :
    Set.InjOn (pairTime (@powerStart m) powerEnd)
      (↑(inversions (@powerEnd m)) : Set (Fin m × Fin m)) := by
  sorry

theorem power_event_count (m : ℕ) :
    ((inversions (@powerEnd m)).image (pairTime powerStart powerEnd)).card = m.choose 2 := by
  sorry

/-- A linear factor gap, with a matching order upper bound from cluster separation. -/
theorem reversal_ratio_bounds (k : ℕ) :
    ((k:ℝ)+2)/4 ≤ ((k+2).choose 2 : ℝ)/(reversalDistance k : ℝ) ∧
      ((k+2).choose 2 : ℝ)/(reversalDistance k : ℝ) ≤ ((k:ℝ)+2)/2 := by
  sorry

theorem reversal_shortcut_is_strict (k : ℕ) (hk : 2 ≤ k) :
    reversalDistance k < (k+2).choose 2 := by
  sorry
/-! Pair counts within common hierarchy groups and prefix blocks. -/




/-- A common prefix boundary for an actual permutation of merger positions. -/
def CommonCut {m : ℕ} (σ : Equiv.Perm (Fin m)) (k : ℕ) : Prop :=
  ∀ i, (i.val < k ↔ (σ i).val < k)

/-- An inversion of an actual permutation cannot cross a common prefix cut. -/
theorem common_cut_no_inversion {m : ℕ} (σ : Equiv.Perm (Fin m))
    (k : ℕ) (hc : CommonCut σ k) (i j : Fin m)
    (hi : i.val < k) (hj : k ≤ j.val) : σ i < σ j := by
  sorry

def blockDefect (bs : List ℕ) : ℕ := (bs.map (fun b => b-1)).sum

def blockPairs (bs : List ℕ) : ℕ := (bs.map (fun b => b.choose 2)).sum

theorem choose_increment_merge (r s : ℕ) :
    (r+1).choose 2 + (s+1).choose 2 ≤ (r+s+1).choose 2 := by
  sorry

/-- Combining positive blocks never increases the maximal pair count for a
fixed sum of block-size-minus-one defects. -/
theorem block_pairs_bound (bs : List ℕ) (hpos : ∀ b ∈ bs, 0 < b) :
    blockPairs bs ≤ (blockDefect bs+1).choose 2 := by
  sorry

/-- The defect equals the number of non-boundary positions. -/
theorem block_defect_add_length (bs : List ℕ) (hpos : ∀ b ∈ bs, 0 < b) :
    blockDefect bs + bs.length = bs.sum := by
  sorry

theorem block_defect_bound (bs : List ℕ) (hne : bs ≠ [])
    (hpos : ∀ b ∈ bs, 0 < b) : blockDefect bs+1 ≤ bs.sum := by
  sorry

theorem zero_block_defect_no_pairs (bs : List ℕ) (hpos : ∀ b ∈ bs, 0 < b)
    (hz : blockDefect bs = 0) : blockPairs bs = 0 := by
  sorry

/-- Uniform ordinary-NNI ratio bound from actual inversion-block counts and
the clade-difference lower bound. The distinct-topology assumption is explicit. -/
theorem itinerary_ratio_from_blocks (bs : List ℕ) (K D : ℕ) (hne : bs ≠ [])
    (hpos : ∀ b ∈ bs, 0 < b) (hr : 0 < blockDefect bs)
    (hK : K ≤ blockPairs bs) (hD : blockDefect bs ≤ D) :
    (K:ℝ)/(D:ℝ) ≤ ((blockDefect bs:ℝ)+1)/2 ∧
      (K:ℝ)/(D:ℝ) ≤ (bs.sum:ℝ)/2 := by
  sorry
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
    h e ≠ h f := by
  sorry

theorem affine_strict_order (a b c d s : ℝ) (hac : a < c) (hbd : b < d)
    (hs : 0 ≤ s) (hs' : s ≤ 1) : affine a b s < affine c d s := by
  sorry

/-- A common endpoint clade remains separated from every boundary edge. -/
theorem separated_clade_affine {V I : Type*} (edge : I → V × V) (C : Set V)
    (a b : I → ℝ) (ha : SeparatedClade edge C a) (hb : SeparatedClade edge C b)
    (s : ℝ) (hs : 0 ≤ s) (hs' : s ≤ 1) :
    SeparatedClade edge C (fun e => affine (a e) (b e) s) := by
  sorry

def ActiveStep {V I : Type*} (edge : I → V × V) (h : I → ℝ)
    (t : ℝ) (x y : V) : Prop :=
  ∃ f, h f < t ∧ (edge f = (x,y) ∨ edge f = (y,x))

/-- At the height of an internal edge no active step can cross its clade boundary. -/
theorem active_step_preserves_clade {V I : Type*} (edge : I → V × V)
    (C : Set V) (h : I → ℝ) (hsep : SeparatedClade edge C h)
    (e : I) (he : EdgeInternal edge C e) (t : ℝ) (het : h e = t)
    {x y : V} (hstep : ActiveStep edge h t x y) : x ∈ C ↔ y ∈ C := by
  sorry

/-- Hence active forest components incident to internal and outside edges
cannot coincide across a preserved common-clade boundary. -/
theorem active_reach_preserves_clade {V I : Type*} (edge : I → V × V)
    (C : Set V) (h : I → ℝ) (hsep : SeparatedClade edge C h)
    (e : I) (he : EdgeInternal edge C e) (t : ℝ) (het : h e = t)
    {x y : V} (hpath : Relation.ReflTransGen (ActiveStep edge h t) x y) :
    x ∈ C ↔ y ∈ C := by
  sorry

open Submodule

def coords {I V : Type*} [AddCommGroup V] [Module ℝ V] (u : I → V) (S : Set I) :=
  span ℝ (u '' S)

theorem prefix_shear {I V : Type*} [DecidableEq I] [AddCommGroup V] [Module ℝ V]
    (u : I → V) (S : Set I) (i j : I) (hne : i ≠ j)
    (hpre : j ∈ S → i ∈ S) (c : ℝ) :
    coords (Function.update u j (u j + c • u i)) S = coords u S := by
  sorry

theorem coords_inf {I V : Type*} [AddCommGroup V] [Module ℝ V]
    (u : Module.Basis I ℝ V) (S T : Set I) :
    coords u S ⊓ coords u T = coords u (S ∩ T) := by
  sorry

theorem coords_sup {I V : Type*} [AddCommGroup V] [Module ℝ V]
    (u : I → V) (S T : Set I) :
    coords u S ⊔ coords u T = coords u (S ∪ T) := by
  sorry

theorem relative_rank_test {I V : Type*} [AddCommGroup V] [Module ℝ V]
    (u : Module.Basis I ℝ V) (S T : Set I) (i : I) (hi : i ∉ S) :
    coords u (insert i S) ≤ coords u S ⊔ coords u T ↔ i ∈ T := by
  sorry

theorem forced_middle {I V : Type*} [AddCommGroup V] [Module ℝ V]
    (u : Module.Basis I ℝ V) (S T : Set I) (i j : I) (hi : i ∉ T) (hj : j ∈ T) :
    coords u S ⊔ (coords u (insert i (insert j S)) ⊓ coords u T) =
      coords u (insert j S) := by
  sorry

theorem threshold_sandwich {I V : Type*} [AddCommGroup V] [Module ℝ V]
    (u : Module.Basis I ℝ V) (a b : I → ℝ) (x y s : ℝ) (hs : 0 ≤ s) (ht : s ≤ 1) :
    coords u {i | a i ≤ x} ⊓ coords u {i | b i ≤ y} ≤
      coords u {i | affine (a i) (b i) s ≤ affine x y s} ∧
    coords u {i | affine (a i) (b i) s ≤ affine x y s} ≤
      coords u {i | a i ≤ x} ⊔ coords u {i | b i ≤ y} := by
  sorry

theorem simultaneous_prefix {I V : Type*} [AddCommGroup V] [Module ℝ V]
    (u : Module.Basis I ℝ V) (L H T : Set I) (h : L ⊆ H) :
    coords u H ⊓ (coords u L ⊔ coords u T) = coords u (L ∪ (H ∩ T)) := by
  sorry

theorem prefix_pair {I V : Type*} [AddCommGroup V] [Module ℝ V]
    (u : Module.Basis I ℝ V) (L H T : Set I) (h : L ⊆ H) (v : V) :
    v ∈ coords u (L ∪ (H ∩ T)) ↔ v ∈ coords u H ∧ v ∈ coords u L ⊔ coords u T := by
  sorry

theorem block_coordinate {I : Type*} (a b : I → ℝ) (w s : ℝ) (hs : 0 < s) (ht : s < 1)
    (i j : I) (h₁ : affine (a i) (b i) s = w)
    (h₂ : affine (a j) (b j) s = w) (hij : a i < a j) : b j < b i := by
  sorry

end GeodesicNNIGapChallenge
