module

public import Mathlib

@[expose] public section

namespace MuBridge

open Relation

abbrev Vertex := Fin 11
abbrev Taxon := Fin 3
abbrev Graph := Vertex → List Vertex

def model (split : Bool) : Graph := fun v =>
  match v.val with
  | 0 => [1, 2]
  | 1 => if split then [3, 10] else [2, 10]
  | 2 => if split then [4, 6, 7] else [3]
  | 3 => if split then [5, 6, 7] else [4, 5]
  | 4 | 5 => [6, 7]
  | 6 => [8]
  | 7 => [9]
  | _ => []

def leaf (a : Taxon) : Vertex := ⟨a.val + 8, by omega⟩

def arc (G : Graph) (u v : Vertex) : Prop := v ∈ G u

instance (G : Graph) (u v : Vertex) : Decidable (arc G u v) :=
  inferInstanceAs (Decidable (v ∈ G u))

def indegree (G : Graph) (v : Vertex) : ℕ :=
  (List.finRange 11).countP fun u => decide (arc G u v)

def reticulation (G : Graph) (v : Vertex) : Prop := 2 ≤ indegree G v

instance (G : Graph) (v : Vertex) : Decidable (reticulation G v) :=
  inferInstanceAs (Decidable (2 ≤ indegree G v))

/-- The indices give a topological order with the root at index zero. -/
def phylogenetic (G : Graph) : Prop :=
  (∀ u v, arc G u v → u < v) ∧
  (∀ v, (G v).Nodup) ∧
  (∀ v, indegree G v = 0 ↔ v = 0) ∧
  (∀ v, G v = [] ↔ ∃ a : Taxon, leaf a = v) ∧
  (∀ v, reticulation G v → (G v).length = 1) ∧
  (∀ u v, arc G u v → reticulation G u → ¬ reticulation G v) ∧
  (∀ v, ¬ reticulation G v → (G v).length ≠ 1)

/-- A unique indegree-zero vertex reaches every vertex of the ordered DAG. -/
theorem root_reaches {G : Graph} (hG : phylogenetic G) (v : Vertex) :
    ReflTransGen (arc G) 0 v := by
  refine (measure (fun v : Vertex => v.val)).wf.induction v ?_
  intro w ih
  by_cases hw : w = 0
  · subst w
    exact .refl
  · have hpos : 0 < indegree G w := Nat.pos_of_ne_zero (fun hz => hw ((hG.2.2.1 w).mp hz))
    unfold indegree at hpos
    obtain ⟨u, _, hedge⟩ := List.countP_pos_iff.mp hpos
    have edge : arc G u w := of_decide_eq_true hedge
    have lower : u.val < w.val := hG.1 u w edge
    exact (ih u lower).tail edge

def avoidingEdge (G : Graph) (x y u v : Vertex) : Prop :=
  (arc G u v ∧ (u, v) ≠ (x, y)) ∨ (arc G v u ∧ (v, u) ≠ (x, y))

instance (G : Graph) (x y u v : Vertex) : Decidable (avoidingEdge G x y u v) :=
  inferInstanceAs (Decidable
    ((arc G u v ∧ (u, v) ≠ (x, y)) ∨ (arc G v u ∧ (v, u) ≠ (x, y))))

def bridge (G : Graph) (v : Vertex) : Prop :=
  ∃ u, arc G u v ∧ ¬ ReflTransGen (avoidingEdge G u v) u v

def avoidingVertex (G : Graph) (r u v : Vertex) : Prop :=
  arc G u v ∧ u ≠ r ∧ v ≠ r

instance (G : Graph) (r u v : Vertex) : Decidable (avoidingVertex G r u v) :=
  inferInstanceAs (Decidable (arc G u v ∧ u ≠ r ∧ v ≠ r))

def stable (G : Graph) (r : Vertex) (a : Taxon) : Prop :=
  ¬ ReflTransGen (avoidingVertex G r) 0 (leaf a)

def stronglyVisible (G : Graph) : Prop :=
  ∀ r, reticulation G r →
    ∃ c v, arc G r c ∧ ¬ reticulation G c ∧
      ReflTransGen (fun u w => arc G u w ∧ ¬ reticulation G w) c v ∧ bridge G v

inductive WalkLength (G : Graph) (start : Vertex) : ℕ → Vertex → Prop where
  | refl : WalkLength G start 0 start
  | extend {n : ℕ} {u v : Vertex} :
      WalkLength G start n u → arc G u v → WalkLength G start (n + 1) v

private theorem walkRank {G : Graph} (hG : phylogenetic G) {u v : Vertex} {n : ℕ}
    (w : WalkLength G u n v) : u.val + n ≤ v.val := by
  induction w with
  | refl => simp
  | @extend n x y _ edge ih =>
    have h : x.val < y.val := hG.1 x y edge
    omega

theorem path_length_bound {G : Graph} (hG : phylogenetic G) {u v : Vertex} {n : ℕ}
    (w : WalkLength G u n v) : n ≤ 10 := by
  have hr := walkRank hG w
  omega

/-- Count directed paths of length at most the given bound, including the trivial path. -/
def pathsThrough (G : Graph) (target : Vertex) : ℕ → Vertex → ℕ
  | 0, u => if u = target then 1 else 0
  | n + 1, u => (if u = target then 1 else 0) +
      ((G u).map (pathsThrough G target n)).sum

def mu (G : Graph) (v : Vertex) (a : Taxon) : ℕ :=
  pathsThrough G (leaf a) 10 v

def muRepresentation (G : Graph) (q : Taxon → ℕ) : ℕ :=
  ((List.finRange 11).filter fun v => decide (mu G v = q)).length

private theorem preserves_cut {E : Vertex → Vertex → Prop} {side : Vertex → Bool}
    (hcut : ∀ u v, E u v → side u = side v) {u v : Vertex} (h : ReflTransGen E u v) :
    side u = side v := by
  induction h with
  | refl => rfl
  | tail _ edge ih => exact ih.trans (hcut _ _ edge)

private theorem bridge_of_cut {G : Graph} {x y : Vertex} (e : arc G x y)
    (side : Vertex → Bool) (crosses : side x ≠ side y)
    (hcut : ∀ u v, avoidingEdge G x y u v → side u = side v) : bridge G y :=
  ⟨x, e, fun reach => crosses (preserves_cut hcut reach)⟩

private def lowerBlock (v : Vertex) : Bool := decide (3 ≤ v.val ∧ v.val ≤ 9)

private theorem lower_bridge : bridge (model false) 3 := by
  apply bridge_of_cut (x := 2) (side := lowerBlock)
  all_goals decide +kernel

private theorem leaf_bridge_a (split : Bool) : bridge (model split) 8 := by
  cases split <;> apply bridge_of_cut (x := 6) (side := fun v => v == 8)
  all_goals decide +kernel

private theorem leaf_bridge_b (split : Bool) : bridge (model split) 9 := by
  cases split <;> apply bridge_of_cut (x := 7) (side := fun v => v == 9)
  all_goals decide +kernel

theorem witness_networks :
    phylogenetic (model false) ∧ phylogenetic (model true) ∧
      stronglyVisible (model false) ∧ stronglyVisible (model true) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold phylogenetic
    decide +kernel
  · unfold phylogenetic
    decide +kernel
  · intro r hr
    have list : ∀ r, reticulation (model false) r → r = 2 ∨ r = 6 ∨ r = 7 := by
      decide +kernel
    rcases list r hr with rfl | rfl | rfl
    · exact ⟨3, 3, by decide, by decide, .refl, lower_bridge⟩
    · exact ⟨8, 8, by decide, by decide, .refl, leaf_bridge_a false⟩
    · exact ⟨9, 9, by decide, by decide, .refl, leaf_bridge_b false⟩
  · intro r hr
    have list : ∀ r, reticulation (model true) r → r = 6 ∨ r = 7 := by decide +kernel
    rcases list r hr with rfl | rfl
    · exact ⟨8, 8, by decide, by decide, .refl, leaf_bridge_a true⟩
    · exact ⟨9, 9, by decide, by decide, .refl, leaf_bridge_b true⟩

/-- The second network has a multifurcating tree vertex other than the root. -/
theorem split_multifurcation :
    indegree (model true) 2 = 1 ∧ 2 < (model true 2).length := by decide

private theorem stable_first_a : stable (model false) 2 0 := by
  intro reach
  have hcut : ∀ u v, avoidingVertex (model false) 2 u v → lowerBlock u = lowerBlock v := by
    decide +kernel
  exact (by decide : lowerBlock 0 ≠ lowerBlock (leaf 0)) (preserves_cut hcut reach)

private theorem stable_first_b : stable (model false) 2 1 := by
  intro reach
  have hcut : ∀ u v, avoidingVertex (model false) 2 u v → lowerBlock u = lowerBlock v := by
    decide +kernel
  exact (by decide : lowerBlock 0 ≠ lowerBlock (leaf 1)) (preserves_cut hcut reach)

private theorem split_first_no_bridge : ¬ bridge (model true) 2 := by
  rintro ⟨u, edge, no_path⟩
  have parent : ∀ u, arc (model true) u 2 → u = 0 := by decide +kernel
  have hu := parent u edge
  subst u
  have step : ReflTransGen (avoidingEdge (model true) 0 2) 0 1 := .single (by decide)
  have viaThree : ReflTransGen (avoidingEdge (model true) 0 2) 0 3 :=
    step.tail (by decide)
  have viaSix : ReflTransGen (avoidingEdge (model true) 0 2) 0 6 :=
    viaThree.tail (by decide)
  exact no_path (viaSix.tail (by decide))

private theorem split_second_no_bridge : ¬ bridge (model true) 3 := by
  rintro ⟨u, edge, no_path⟩
  have parent : ∀ u, arc (model true) u 3 → u = 1 := by decide +kernel
  have hu := parent u edge
  subst u
  have step : ReflTransGen (avoidingEdge (model true) 1 3) 1 0 := .single (by decide)
  have viaTwo : ReflTransGen (avoidingEdge (model true) 1 3) 1 2 :=
    step.tail (by decide)
  have viaSix : ReflTransGen (avoidingEdge (model true) 1 3) 1 6 :=
    viaTwo.tail (by decide)
  exact no_path (viaSix.tail (by decide))

theorem equal_vertex_profiles : ∀ v a, mu (model false) v a = mu (model true) v a := by
  decide +kernel

private def witness (a : Taxon) : ℕ := if a = 2 then 0 else 2

private theorem split_witness_vertices :
    ∀ v, mu (model true) v = witness → v = 2 ∨ v = 3 := by
  decide +kernel

def bridgeProfile (G : Graph) (q : Taxon → ℕ) : Prop :=
  ∃ v, mu G v = q ∧ bridge G v

def stableReticulationProfile (G : Graph) (q : Taxon → ℕ) (a : Taxon) : Prop :=
  ∃ v, mu G v = q ∧ reticulation G v ∧ stable G v a

theorem three_leaf_collision :
    (∀ q, muRepresentation (model false) q = muRepresentation (model true) q) ∧
    (∃ q, bridgeProfile (model false) q ∧ ¬ bridgeProfile (model true) q ∧
      stableReticulationProfile (model false) q 0 ∧
      stableReticulationProfile (model false) q 1 ∧
      ∀ a, ¬ stableReticulationProfile (model true) q a) := by
  constructor
  · intro q
    have equal : mu (model false) = mu (model true) := by
      funext v a
      exact equal_vertex_profiles v a
    simp [muRepresentation, equal]
  · refine ⟨witness, ⟨3, by decide +kernel, lower_bridge⟩, ?_,
      ⟨2, by decide +kernel, by decide, stable_first_a⟩,
      ⟨2, by decide +kernel, by decide, stable_first_b⟩, ?_⟩
    · rintro ⟨v, eq, h⟩
      rcases split_witness_vertices v eq with rfl | rfl
      · exact split_first_no_bridge h
      · exact split_second_no_bridge h
    · rintro a ⟨v, eq, h, _⟩
      rcases split_witness_vertices v eq with rfl | rfl
      · exact (by decide : ¬ reticulation (model true) 2) h
      · exact (by decide : ¬ reticulation (model true) 3) h

end MuBridge
