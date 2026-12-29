module

public import SoftwiredCounting.Defs
public import SoftwiredCounting.WeightDefs
public import SoftwiredCounting.ReductionDefs
public import SoftwiredCounting.HierarchyDefs
public import SoftwiredCounting.WitnessDefs
public import SoftwiredCounting.PanelDefs
public import SoftwiredCounting.FormulaDefs
public import SoftwiredCounting.TraceDefs

@[expose] public section
namespace SoftwiredCountingChallenge
open SoftwiredCounting
open SoftwiredAmplification Relation

theorem subtree_order {V X : Type} [PartialOrder V] [Fintype X] (leaf : X → V)
    (H : Hierarchy leaf) (u v : V) : subtree leaf v ⊆ subtree leaf u ↔ u ≤ v := by
  sorry

theorem subtree_injective {V X : Type} [PartialOrder V] [Fintype X] (leaf : X → V)
    (H : Hierarchy leaf) : Function.Injective (subtree leaf) := by
  sorry

theorem hierarchy_key {V W X : Type} [PartialOrder V] [PartialOrder W]
    [Fintype V] [Fintype W] [Fintype X] (f : X → V) (g : X → W)
    (H : Hierarchy f) (J : Hierarchy g) :
    treeKey f = treeKey g ↔ ∃ e : V ≃o W, ∀ i, e (f i) = g i := by
  sorry

theorem distinct_count {α β : Type} [DecidableEq β] (S : Finset α) (key : α → β) :
    (∑ i ∈ S, (multiplicity S key (key i) : ℚ)⁻¹) = ((S.image key).card : ℚ) := by
  sorry

theorem sole_intersection {V X : Type} (N : WitnessNet V X) (f : V → V) {u w z : V}
    (h : ReflTransGen (sole N.link) u z) (hf : Chooses N f)
    (hw : ReflTransGen (kept N f) w z) :
    ReflTransGen (kept N f) w u ∨ N.time u < N.time w ∧ ReflTransGen (kept N f) u w := by
  sorry

theorem forced_mark {V X : Type} (N : WitnessNet V X) {f : V → V} (hf : Chooses N f) (v u : V) :
    markedVertex N v (cladeOf N f v) u ↔ ReflTransGen (kept N f) v u := by
  sorry

theorem witness_criterion {V X : Type} (N : WitnessNet V X) (v : V) (C : Set X) :
    Accepts N v C ↔ ∃ f, Chooses N f ∧ cladeOf N f v = C := by
  sorry

theorem choice_unique {V X : Type} (N : WitnessNet V X) (hN : Incomparable N) (f g : V → V) (hf : Chooses N f)
    (hg : Chooses N g) (he : familyOf N f = familyOf N g) : f = g := by
  sorry

theorem temporal_incomparable {V X : Type} (N : WitnessNet V X) (age : V → ℕ) (hybrid : V → Prop)
    (tree : ∀ u v, N.link u v → ¬ hybrid v → age u < age v)
    (net : ∀ u v, N.link u v → hybrid v → age u = age v ∧ ¬ hybrid u)
    (parents : ∀ v p q, N.link p v → N.link q v → p ≠ q → hybrid v) :
    Incomparable N := by
  sorry

theorem reaches_iff_desc {n m : ℕ} (G : EdgeData n m) (a : Fin n → Bool) (q : Fin m → Bool) (v : Vertex n m) (l : Label n m) :
    Reaches G a q v l ↔ Desc G a q v l := by
  sorry

theorem cluster_membership_iff_path {n m : ℕ} (G : EdgeData n m) (a : Fin n → Bool) (q : Fin m → Bool) (v : Vertex n m) (l : Label n m) :
    l ∈ cluster G a q v ↔ Reaches G a q v l := by
  sorry

theorem cluster_nonempty {n m : ℕ} (G : EdgeData n m) (a : Fin n → Bool) (q : Fin m → Bool) (v : Vertex n m) : (cluster G a q v).Nonempty := by
  sorry

theorem contraction_preserves_cluster_family {W L : Type*} [DecidableEq W] (R : W → W → Prop) (leaf : L → W)
    (x y : W) (hy : y ≠ x) (hxy : R x y) (only : ∀ z, R x z → z = y)
    (leaf_kept : ∀ l, leaf l ≠ x) (C : Set L) :
    (∃ u : W, C = {l | Relation.ReflTransGen R u (leaf l)}) ↔
      (∃ u : {w : W // w ≠ x},
        C = {l | Relation.ReflTransGen (contractedArc R x) u ⟨leaf l, leaf_kept l⟩}) := by
  sorry

theorem arc_clock {n m : ℕ} (G : EdgeData n m) {u v : Vertex n m} (h : Arc G u v) :
    (reticulate v = true → clock u = clock v ∧ reticulate u = false) ∧
    (reticulate v = false → clock u < clock v) := by
  sorry

theorem leaf_clock {n m : ℕ} (l : Label n m) : clock (leafVertex l) = n + m + 3 := by
  sorry

theorem acyclic {n m : ℕ} (G : EdgeData n m) (v : Vertex n m) : ¬ Relation.TransGen (Arc G) v v := by
  sorry

theorem tree_parent_unique {n m : ℕ} (G : EdgeData n m) {u w v : Vertex n m} (hu : Arc G u v) (hw : Arc G w v)
    (ht : reticulate v = false) : u = w := by
  sorry

theorem no_shortcut {n m : ℕ} (G : EdgeData n m) {u v w : Vertex n m} (huv : Arc G u v) (huw : Arc G u w)
    (hne : w ≠ v) : ¬ Relation.ReflTransGen (Arc G) w v := by
  sorry

theorem encode_injective {n m : ℕ} (G : EdgeData n m) : Function.Injective (encode G) := by
  sorry

theorem properClusters_eq_image {n m : ℕ} (G : EdgeData n m) :
    properClusters G = Finset.univ.image (encode G) := by
  sorry

theorem exact_cluster_count {n m : ℕ} (G : EdgeData n m) :
    (properClusters G).card =
      2 * partitionFunction G + (∑ i : Fin n, 2 ^ (incident G i).card) + m := by
  sorry

theorem root_inclusive_count {n m : ℕ} (G : EdgeData n m) :
    (insert Finset.univ (properClusters G)).card =
      2 * partitionFunction G + (∑ i : Fin n, 2 ^ (incident G i).card) + m + 1 := by
  sorry

theorem triangle_distinct {n m : ℕ} (H : EdgeData n m) (e : Fin m) (t : Fin 3) :
    triangleLeft H e t ≠ triangleRight H e t := by
  sorry

theorem triangleScore_eq_top_iff {n m : ℕ} (H : EdgeData n m) (p : Spin n) :
    triangleScore H p = 2 * m ↔
      ∀ e : Fin m, ¬(p.2 (H.left e) = p.1 ∧ p.2 (H.right e) = p.1) := by
  sorry

theorem triangle_top_count {n m : ℕ} (H : EdgeData n m) :
    topCount Finset.univ (triangleScore H) (2 * m) =
      2 * (independentAssignments H).card := by
  sorry

theorem amplified_partition {n m : ℕ} (H : EdgeData n m) (k : ℕ) :
    partitionFunction (amplifiedData H k) =
      weightedSum Finset.univ (fun p : Spin n => k * triangleScore H p) 2 := by
  sorry

theorem partition_recovers_independent_sets {n m : ℕ} (H : EdgeData n m) :
    partitionFunction (amplifiedData H (n + 2)) /
      2 ^ ((n + 2) * (2 * m) + 1) = (independentAssignments H).card := by
  sorry

theorem cluster_count_recovers_independent_sets {n m : ℕ} (H : EdgeData n m) :
    let G := amplifiedData H (n + 2)
    ((properClusters G).card - (∑ i : Fin (n + 1), 2 ^ (incident G i).card)
      - m * 3 * (n + 2)) / 2 ^ (2 * (n + 2) * m + 2) =
        (independentAssignments H).card := by
  sorry

theorem pair_select (f : Bool → Bool → Bool) (h : ∀ u : Bool, ∃ b c, f b c = u) :
    ∃ p : Bool → Bool, ∀ u : Bool, ∃ b, f b (p b) = u := by
  sorry

theorem panel_realization {n d m t : ℕ} (G : Panel n d m) (a : Fin n → Bool)
    (h : ∀ e, Mixed G a e) (y : Lamps m t) : (view G a, y) ∈ readings G t := by
  sorry

theorem fixed_output {n d m t : ℕ} (G : Panel n d m) (a : Fin n → Bool)
    (h : ¬ ∀ e, Mixed G a e) :
    ∃ e, ∀ (p : Taps m) (r : Lamps m t) i,
      (panelRead G a p r).2 e i = marked G a e false false := by
  sorry

theorem forced_row_bound {n d m t : ℕ} (G : Panel n d m) (B : Finset (Pattern d m t))
    (hB : ∀ w ∈ B, w ∈ readings G t ∧ w.1 ∉ projections G) :
    B.card * 2 ^ t ≤ 2 ^ n * (2 ^ t) ^ m := by
  sorry

theorem panel_decode {n d m : ℕ} (G : Panel n d m) (t : ℕ) (ht : n < t) :
    (readings G t).card / (2 ^ t) ^ m = (projections G).card := by
  sorry

theorem signed_reconstruction {x d c : ℕ} (H : Formula x d c) (b : Fin (x + x) → Bool)
    (hb : ∀ e, Mixed (doubledPanel H) b e) :
    signedAssignment (fun i => b (i.castAdd x)) = b := by
  sorry

theorem signed_satisfaction {x d c : ℕ} (H : Formula x d c) (a : Fin x → Bool) :
    (∀ e, Mixed (doubledPanel H) (signedAssignment a) e) ↔ Satisfies H a := by
  sorry

theorem projected_models {x d c : ℕ} (H : Formula x d c) :
    projections (doubledPanel H) = models H := by
  sorry

theorem side_code_injective {d m t q : ℕ} :
    Function.Injective (fun x : Bool × Pattern d m t × (Fin q → Bool) =>
      sideTape x.1 x.2.1 x.2.2) := by
  sorry

theorem local_tape_bound {d m t q : ℕ} (U : Finset (Tape d m t q))
    (h : ∀ c ∈ U, LocalTape c) :
    U.card ≤ 2 ^ (2 + d + m * t) + q := by
  sorry

theorem spine_decode {n d m t q : ℕ} (G : Panel n d m)
    (F : Finset (Tape d m t q)) (hr : Routed G t q F) (hq : 2 + d + m * t ≤ q) :
    F.card / (2 * 2 ^ q) = (readings G t).card := by
  sorry

theorem routed_decode {n d m t q : ℕ} (G : Panel n d m)
    (F : Finset (Tape d m t q)) (hr : Routed G t q F) (ht : n < t)
    (hq : 2 + d + m * t ≤ q) :
    F.card / (2 * 2 ^ q) / (2 ^ t) ^ m = (projections G).card := by
  sorry

theorem marker_row {n d m t q : ℕ} {V : Type} (G : Panel n d m)
    (A : Interior V n d m t q) (a : Fin n → Bool) (p : Taps m)
    (r : Lamps m t) (b : Bool) (z : Fin q → Bool) :
    sideTape b (panelRead G a p r) z ∈ traceFamily G A := by
  sorry

theorem trace_routes {n d m t q : ℕ} {V : Type} (G : Panel n d m)
    (A : Interior V n d m t q) : Routed G t q (traceFamily G A) := by
  sorry

theorem model_decoder {x d c t q : ℕ} (H : Formula x d c)
    (F : Finset (Tape d ((x + c) + (x + c)) t q))
    (hr : Routed (doubledPanel H) t q F) (ht : x + x < t)
    (hq : 2 + d + ((x + c) + (x + c)) * t ≤ q) :
    F.card / (2 * 2 ^ q) / (2 ^ t) ^ ((x + c) + (x + c)) = (models H).card := by
  sorry

theorem trace_decoder {x d c t q : ℕ} {V : Type} (H : Formula x d c)
    (A : Interior V (x + x) d ((x + c) + (x + c)) t q) (ht : x + x < t)
    (hq : 2 + d + ((x + c) + (x + c)) * t ≤ q) :
    (traceFamily (doubledPanel H) A).card / (2 * 2 ^ q) /
        (2 ^ t) ^ ((x + c) + (x + c)) = (models H).card := by
  sorry

end SoftwiredCountingChallenge
