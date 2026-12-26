module

public import Mathlib

@[expose] public section

open scoped BigOperators

namespace WeightedPaths

/-- Parent and depth data for a finite rooted tree. -/
structure Rooted (N : ℕ) where
  root : Fin N
  parent : Fin N → Fin N
  depth : Fin N → ℕ
  depth_root : depth root = 0
  parent_root : parent root = root
  depth_zero : ∀ v, depth v = 0 → v = root
  parent_depth : ∀ v, v ≠ root → depth (parent v) + 1 = depth v

structure Request (N : ℕ) where
  first : Fin N
  second : Fin N
  different : first ≠ second
  weight : ℝ

def ancestors {N : ℕ} (T : Rooted N) (v : Fin N) : List (Fin N) :=
  (List.range (T.depth v + 1)).map (fun k => (T.parent^[k]) v)

def lca {N : ℕ} (T : Rooted N) (a b : Fin N) : Fin N :=
  (((ancestors T a).filter (fun v => decide (v ∈ ancestors T b))).headD T.root)

def path {N : ℕ} (T : Rooted N) (a b : Fin N) : Finset (Fin N) :=
  let u := lca T a b
  insert u (((ancestors T a).takeWhile (fun v => decide (v ≠ u))).toFinset ∪
    ((ancestors T b).takeWhile (fun v => decide (v ≠ u))).toFinset)

def requestPath {N : ℕ} (T : Rooted N) (r : Request N) : Finset (Fin N) :=
  path T r.first r.second

def requestTop {N : ℕ} (T : Rooted N) (r : Request N) : Fin N :=
  lca T r.first r.second

def packing {N m : ℕ} (T : Rooted N) (R : Fin m → Request N) (P : Finset (Fin m)) : Prop :=
  ∀ i ∈ P, ∀ j ∈ P, i ≠ j → Disjoint (requestPath T (R i)) (requestPath T (R j))

def feasible {N m : ℕ} (T : Rooted N) (R : Fin m → Request N) (p : Fin N → ℝ) : Prop :=
  (∀ v, 0 ≤ p v) ∧
    ∀ i, (R i).weight ≤ ∑ v ∈ requestPath T (R i), p v

def tight {N : ℕ} (T : Rooted N) (r : Request N) (p : Fin N → ℝ) : Prop :=
  (∑ v ∈ requestPath T r, p v) = r.weight

def prices {N m : ℕ} (T : Rooted N) (R : Fin m → Request N) (p : Fin N → ℝ) : Prop :=
  ∀ v, p v = sSup
    ({0} ∪ { q : ℝ | ∃ i, requestTop T (R i) = v ∧
      q = (R i).weight - ∑ x ∈ (requestPath T (R i)).erase v, p x })

def confined {N m : ℕ} (T : Rooted N) (R : Fin m → Request N)
    (P : Finset (Fin m)) (S : Finset (Fin N)) : Prop :=
  ∀ i ∈ P, requestPath T (R i) ⊆ S

noncomputable def optimum {N m : ℕ} (T : Rooted N) (R : Fin m → Request N)
    (S : Finset (Fin N)) : ℝ :=
  sSup { w : ℝ | ∃ P : Finset (Fin m), packing T R P ∧ confined T R P S ∧
    w = ∑ i ∈ P, (R i).weight }

def subtree {N : ℕ} (T : Rooted N) (v : Fin N) : Finset (Fin N) :=
  Finset.univ.filter (fun x => v ∈ ancestors T x)

/-- Theorem 1, certificate bound for every vertex-disjoint packing. -/
theorem certificate_bound {N m : ℕ} (T : Rooted N) (R : Fin m → Request N)
    (p : Fin N → ℝ) (hp : feasible T R p) (P : Finset (Fin m))
    (hP : packing T R P) :
    (∑ i ∈ P, (R i).weight) ≤ ∑ v, p v := by
  calc
    _ ≤ ∑ i ∈ P, ∑ v ∈ requestPath T (R i), p v :=
      Finset.sum_le_sum (fun i _ => hp.2 i)
    _ = ∑ v ∈ P.biUnion (fun i => requestPath T (R i)), p v :=
      (Finset.sum_biUnion hP).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun v _ _ => hp.1 v)

/-- A packing and a feasible price vector with the same total certify optimality. -/
theorem certificate_optimal {N m : ℕ} (T : Rooted N) (R : Fin m → Request N)
    (p : Fin N → ℝ) (hp : feasible T R p) (P : Finset (Fin m))
    (hP : packing T R P) (hmatch : (∑ i ∈ P, (R i).weight) = ∑ v, p v) :
    optimum T R Finset.univ = ∑ i ∈ P, (R i).weight := by
  unfold optimum
  have hPmem : (∑ i ∈ P, (R i).weight) ∈
      {w : ℝ | ∃ Q : Finset (Fin m), packing T R Q ∧ confined T R Q Finset.univ ∧
        w = ∑ i ∈ Q, (R i).weight} :=
    ⟨P, hP, fun i _ => Finset.subset_univ _, rfl⟩
  have hupper : ∀ w ∈ {w : ℝ | ∃ Q : Finset (Fin m),
      packing T R Q ∧ confined T R Q Finset.univ ∧ w = ∑ i ∈ Q, (R i).weight},
      w ≤ ∑ i ∈ P, (R i).weight := by
    rintro w ⟨Q, hQ, _, rfl⟩
    rw [hmatch]
    exact certificate_bound T R p hp Q hQ
  exact le_antisymm (csSup_le ⟨_, hPmem⟩ hupper)
    (le_csSup ⟨_, hupper⟩ hPmem)

/-- A price vector satisfying the postorder equations is feasible. -/
theorem prices_feasible {N m : ℕ} (T : Rooted N) (R : Fin m → Request N)
    (p : Fin N → ℝ) (hp : prices T R p) : feasible T R p := by
  let candidates (v : Fin N) : Set ℝ := {0} ∪ {q | ∃ i,
    requestTop T (R i) = v ∧ q = (R i).weight - ∑ x ∈ (requestPath T (R i)).erase v, p x}
  have finite_candidates (v : Fin N) : (candidates v).Finite := by
    apply (Set.finite_singleton 0).union
    apply (Set.finite_range (fun i => (R i).weight -
      ∑ x ∈ (requestPath T (R i)).erase v, p x)).subset
    rintro q ⟨i, _, hi⟩
    exact ⟨i, hi.symm⟩
  have price_le (v : Fin N) {q : ℝ} (hq : q ∈ candidates v) : q ≤ p v := by
    rw [hp v]
    exact le_csSup (finite_candidates v).bddAbove hq
  refine ⟨fun v => price_le v (Or.inl rfl), ?_⟩
  intro i
  let v := requestTop T (R i)
  have hv : v ∈ requestPath T (R i) := by
    simp [v, requestTop, requestPath, path]
  have hle : (R i).weight - ∑ x ∈ (requestPath T (R i)).erase v, p x ≤ p v :=
    price_le v (Or.inr ⟨i, rfl, rfl⟩)
  rw [← Finset.add_sum_erase (requestPath T (R i)) p hv]
  linarith

/-- Section 3, the root offset that preserves point values across a union. -/
theorem linked_values (oldRoot newRoot below : ℝ) :
    newRoot + ((oldRoot - newRoot) + below) = oldRoot + below := by
  ring

end WeightedPaths
