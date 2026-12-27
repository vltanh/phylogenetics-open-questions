module

public import AllRootMisfits.RootMinimum

@[expose] public section
namespace AllRootMisfits
open scoped BigOperators

variable {I J : Type*} [Fintype I] [Fintype J]

theorem objective_mono (c d : I → J → ℕ) (x : I → J → ℕ)
    (h : ∀ i j, c i j ≤ d i j) : objective c x ≤ objective d x := by
  exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
    Nat.mul_le_mul_left (x i j) (h i j)

theorem objective_add (c d : I → J → ℕ) (x : I → J → ℕ) :
    objective (fun i j => c i j + d i j) x = objective c x + objective d x := by
  simp [objective, Nat.mul_add, Finset.sum_add_distrib]

theorem objective_one (supply : I → ℕ) (demand : J → ℕ) (x : I → J → ℕ)
    (hx : Feasible supply demand x) : objective (fun _ _ => 1) x = ∑ i, supply i := by
  simp only [objective, Nat.mul_one, hx.1]

theorem objective_binary_bound (supply : I → ℕ) (demand : J → ℕ)
    (p x : I → J → ℕ) (hx : Feasible supply demand x) (hp : ∀ i j, p i j ≤ 1) :
    objective p x ≤ ∑ i, supply i := by
  exact (objective_mono p (fun _ _ => 1) x hp).trans_eq (objective_one supply demand x hx)

theorem objective_row_bound (supply : I → ℕ) (demand : J → ℕ)
    (p x : I → J → ℕ) (cap : I → ℕ)
    (hx : Feasible supply demand x) (hp : ∀ i j, p i j ≤ cap i) :
    objective p x ≤ ∑ i, supply i * cap i := by
  have h := objective_mono p (fun i _ => cap i) x hp
  have heq : objective (fun i _ => cap i) x = ∑ i, supply i * cap i := by
    simp only [objective, ← Finset.sum_mul, hx.1]
  exact h.trans_eq heq

theorem one_source_objective (supply : Fin 1 → ℕ) (demand : J → ℕ)
    (cost x : Fin 1 → J → ℕ) (hx : Feasible supply demand x) :
    objective cost x = ∑ j, demand j * cost 0 j := by
  have hx0 (j : J) : x 0 j = demand j := by
    simpa only [Fin.sum_univ_one] using hx.2 j
  simp only [objective, Fin.sum_univ_one, hx0]

theorem objective_zero_iff (p x : I → J → ℕ) :
    objective p x = 0 ↔ ∀ i j, x i j ≠ 0 → p i j = 0 := by
  classical
  have hsum : objective p x = 0 ↔ ∀ i j, x i j * p i j = 0 := by
    simp [objective, Finset.sum_eq_zero_iff]
  rw [hsum]
  constructor
  · intro h i j hx
    exact (Nat.mul_eq_zero.mp (h i j)).resolve_left hx
  · intro h i j
    by_cases hx : x i j = 0
    · simp [hx]
    · simp [h i j hx]

theorem transport_dual_identity (supply : I → ℕ) (demand : J → ℕ)
    (x : I → J → ℕ) (hx : Feasible supply demand x) (u : I → ℤ) (v : J → ℤ) :
    (∑ i, ∑ j, (x i j : ℤ) * (u i + v j)) = dualValue supply demand u v := by
  have hr (i : I) : (∑ j, (x i j : ℤ)) = (supply i : ℤ) := by
    exact_mod_cast hx.1 i
  have hc (j : J) : (∑ i, (x i j : ℤ)) = (demand j : ℤ) := by
    exact_mod_cast hx.2 j
  calc
    (∑ i, ∑ j, (x i j : ℤ) * (u i + v j)) =
        (∑ i, (∑ j, (x i j : ℤ)) * u i) + ∑ j, (∑ i, (x i j : ℤ)) * v j := by
          simp_rw [mul_add, Finset.sum_add_distrib]
          rw [Finset.sum_comm (f := fun i j => (x i j : ℤ) * v j)]
          simp only [Finset.sum_mul]
    _ = dualValue supply demand u v := by simp only [hr, hc, dualValue]

theorem transport_weak_duality (supply : I → ℕ) (demand : J → ℕ)
    (c x : I → J → ℕ) (hx : Feasible supply demand x)
    (u : I → ℤ) (v : J → ℤ) (hdual : ∀ i j, u i + v j ≤ (c i j : ℤ)) :
    dualValue supply demand u v ≤ (objective c x : ℤ) := by
  rw [← transport_dual_identity supply demand x hx u v]
  have h := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) fun j _ =>
      mul_le_mul_of_nonneg_left (hdual i j) (Int.natCast_nonneg (x i j))
  simpa only [objective, Nat.cast_sum, Nat.cast_mul] using h

/-- Integer feasibility and primal-dual equality certify the transportation optimum. -/
theorem certificate_optimal (supply : I → ℕ) (demand : J → ℕ)
    (c x : I → J → ℕ) (u : I → ℤ) (v : J → ℤ)
    (h : Certificate supply demand c x u v) : Optimal supply demand c x := by
  refine ⟨h.1, fun y hy => ?_⟩
  have hl := transport_weak_duality supply demand c y hy u v h.2.1
  rw [← h.2.2] at hl
  exact_mod_cast hl

theorem chooseMin_spec {α : Type*} (score : α → ℕ) (first : α) (rest : List α) :
    chooseMin score first rest ∈ first :: rest ∧
    ∀ x ∈ first :: rest, score (chooseMin score first rest) ≤ score x := by
  induction rest generalizing first with
  | nil => simp [chooseMin]
  | cons a rest ih =>
      obtain ⟨hm, hl⟩ := ih a
      simp only [chooseMin]
      split_ifs with h
      · refine ⟨List.mem_cons_self, ?_⟩
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact le_rfl
        · exact h.trans (hl x hx)
      · refine ⟨List.mem_cons_of_mem _ hm, ?_⟩
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · omega
        · exact hl x hx

theorem chooseRoot_spec {X : Type*} (score : Tree X → ℕ) (l r : Tree X) :
    chooseRoot score l r ∈ allRootings l r ∧
    ∀ t ∈ allRootings l r, score (chooseRoot score l r) ≤ score t := by
  classical
  rw [allRootings_cons]
  exact chooseMin_spec score (.fork l r) _

theorem mapped_root_mem {X A : Type*} [DecidableEq X] (f : X → A)
    (l r t : Tree X) (ht : t ∈ allRootings l r) :
    t.map f ∈ allRootings (l.map f) (r.map f) := by
  rw [allRootings_map]
  exact List.mem_map.mpr ⟨t, ht, rfl⟩

theorem matrix_scan_correct {X A : Type*} [DecidableEq X] [DecidableEq A]
    (zero : A) (character : I → J → X → A) (l r : Tree X) (i : I) (j : J) :
    allScores zero (l.map (character i j)) (r.map (character i j)) =
      (allRootings l r).map (fun t => matrixAt zero character t i j) := by
  rw [allScores_correct, allRootings_map]
  simp [List.map_map, Function.comp_def, matrixAt]

theorem root_matrix_decomposition {X A : Type*} [DecidableEq X] [DecidableEq A]
    (zero : A) (character : I → J → X → A) (l r t : Tree X)
    (ht : t ∈ allRootings l r) :
    matrixAt zero character t =
      fun i j => lowerMatrix zero character l r i j + penaltyMatrix zero character t i j := by
  funext i j
  have hm := mapped_root_mem (character i j) l r t ht
  have hi := pairLower_invariant zero (l.map (character i j))
    (r.map (character i j)) (t.map (character i j)) hm
  simpa only [matrixAt, lowerMatrix, penaltyMatrix, Tree.map, hi] using
    stem_pairLower_decomposition zero (t.map (character i j))

/-- Root search includes a fresh transport optimum for every candidate root. -/
theorem all_root_certificate {X A : Type*} [DecidableEq X] [DecidableEq A]
    (zero : A) (character : I → J → X → A) (l r : Tree X)
    (supply : I → ℕ) (demand : J → ℕ)
    (flow : Tree X → I → J → ℕ) (u : Tree X → I → ℤ) (v : Tree X → J → ℤ)
    (cert : ∀ t ∈ allRootings l r,
      Certificate supply demand (matrixAt zero character t) (flow t) (u t) (v t)) :
    let score := fun t => objective (matrixAt zero character t) (flow t)
    let winner := chooseRoot score l r
    winner ∈ allRootings l r ∧
      ∀ t ∈ allRootings l r, ∀ x, Feasible supply demand x →
        objective (matrixAt zero character winner) (flow winner) ≤
          objective (matrixAt zero character t) x := by
  dsimp only
  obtain ⟨hm, hl⟩ := chooseRoot_spec
    (fun t => objective (matrixAt zero character t) (flow t)) l r
  refine ⟨hm, fun t ht x hx => ?_⟩
  exact (hl t ht).trans
    ((certificate_optimal supply demand _ _ _ _ (cert t ht)).2 x hx)

theorem optimum_binary_bounds (supply : I → ℕ) (demand : J → ℕ)
    (base penalty x y : I → J → ℕ)
    (hp : ∀ i j, penalty i j ≤ 1)
    (hx : Optimal supply demand (fun i j => base i j + penalty i j) x)
    (hy : Optimal supply demand base y) :
    objective base y ≤ objective (fun i j => base i j + penalty i j) x ∧
    objective (fun i j => base i j + penalty i j) x ≤ objective base y + ∑ i, supply i := by
  constructor
  · exact (hy.2 x hx.1).trans
      (objective_mono base (fun i j => base i j + penalty i j) x
        (fun _ _ => Nat.le_add_right _ _))
  · have h := hx.2 y hy.1
    rw [objective_add base penalty y] at h
    have hpen := objective_binary_bound supply demand penalty y hy.1 hp
    omega

theorem optimum_weighted_bounds (supply : I → ℕ) (demand : J → ℕ)
    (base penalty x y : I → J → ℕ) (cap : I → ℕ)
    (hp : ∀ i j, penalty i j ≤ cap i)
    (hx : Optimal supply demand (fun i j => base i j + penalty i j) x)
    (hy : Optimal supply demand base y) :
    objective base y ≤ objective (fun i j => base i j + penalty i j) x ∧
    objective (fun i j => base i j + penalty i j) x ≤
      objective base y + ∑ i, supply i * cap i := by
  constructor
  · exact (hy.2 x hx.1).trans
      (objective_mono base (fun i j => base i j + penalty i j) x
        (fun _ _ => Nat.le_add_right _ _))
  · have h := hx.2 y hy.1
    rw [objective_add base penalty y] at h
    have hpen := objective_row_bound supply demand penalty y cap hy.1 hp
    omega

/-- A sharp mass bound on the difference between any two optimally rematched roots. -/
theorem optimal_root_sensitivity (supply : I → ℕ) (demand : J → ℕ)
    (base p q x y : I → J → ℕ)
    (hp : ∀ i j, p i j ≤ 1) (hq : ∀ i j, q i j ≤ 1)
    (hx : Optimal supply demand (fun i j => base i j + p i j) x)
    (hy : Optimal supply demand (fun i j => base i j + q i j) y) :
    objective (fun i j => base i j + p i j) x ≤
      objective (fun i j => base i j + q i j) y + ∑ i, supply i := by
  have ho := hx.2 y hy.1
  have hb := objective_binary_bound supply demand p y hy.1 hp
  have hbase : objective base y ≤ objective (fun i j => base i j + q i j) y :=
    objective_mono _ _ _ (fun _ _ => Nat.le_add_right _ _)
  rw [objective_add base p y] at ho
  omega

/-- Row cap zero handles unused destination capacity; real rows have cap one. -/
theorem optimal_root_sensitivity_weighted (supply : I → ℕ) (demand : J → ℕ)
    (base p q x y : I → J → ℕ) (cap : I → ℕ)
    (hp : ∀ i j, p i j ≤ cap i)
    (hx : Optimal supply demand (fun i j => base i j + p i j) x)
    (hy : Optimal supply demand (fun i j => base i j + q i j) y) :
    objective (fun i j => base i j + p i j) x ≤
      objective (fun i j => base i j + q i j) y + ∑ i, supply i * cap i := by
  have ho := hx.2 y hy.1
  have hb := objective_row_bound supply demand p y cap hy.1 hp
  have hbase : objective base y ≤ objective (fun i j => base i j + q i j) y :=
    objective_mono _ _ _ (fun _ _ => Nat.le_add_right _ _)
  rw [objective_add base p y] at ho
  omega

/-- Equality to a pairwise-root lower bound requires one common root and a base-optimal flow. -/
theorem lower_bound_attainment (supply : I → ℕ) (demand : J → ℕ)
    (base penalty x y : I → J → ℕ)
    (hx : Feasible supply demand x) (hy : Optimal supply demand base y) :
    objective (fun i j => base i j + penalty i j) x = objective base y ↔
      Optimal supply demand base x ∧ ∀ i j, x i j ≠ 0 → penalty i j = 0 := by
  rw [objective_add]
  constructor
  · intro h
    have hmin := hy.2 x hx
    have heq : objective base x = objective base y := by omega
    have hzero : objective penalty x = 0 := by omega
    exact ⟨⟨hx, fun z hz => by rw [heq]; exact hy.2 z hz⟩,
      (objective_zero_iff penalty x).mp hzero⟩
  · rintro ⟨hopt, hsupp⟩
    have h1 := hopt.2 y hy.1
    have h2 := hy.2 x hx
    have hzero := (objective_zero_iff penalty x).mpr hsupp
    omega

theorem concrete_lower_bound_attainment {X A : Type*} [DecidableEq X] [DecidableEq A]
    (zero : A) (character : I → J → X → A) (l r t : Tree X)
    (ht : t ∈ allRootings l r) (supply : I → ℕ) (demand : J → ℕ)
    (x y : I → J → ℕ) (hx : Feasible supply demand x)
    (hy : Optimal supply demand (lowerMatrix zero character l r) y) :
    objective (matrixAt zero character t) x = objective (lowerMatrix zero character l r) y ↔
      Optimal supply demand (lowerMatrix zero character l r) x ∧
      ∀ i j, x i j ≠ 0 →
        (zero ∈ leafStates (t.map (character i j)) →
          zero ∈ (fitch (t.map (character i j))).states) := by
  rw [root_matrix_decomposition zero character l r t ht]
  rw [lower_bound_attainment supply demand _ _ x y hx hy]
  simp only [penaltyMatrix, flexiblePenalty_eq_zero_iff]

theorem concrete_optimum_bounds {X A : Type*} [DecidableEq X] [DecidableEq A]
    (zero : A) (character : I → J → X → A) (l r t : Tree X)
    (ht : t ∈ allRootings l r) (supply : I → ℕ) (demand : J → ℕ)
    (x y : I → J → ℕ)
    (hx : Optimal supply demand (matrixAt zero character t) x)
    (hy : Optimal supply demand (lowerMatrix zero character l r) y) :
    objective (lowerMatrix zero character l r) y ≤ objective (matrixAt zero character t) x ∧
    objective (matrixAt zero character t) x ≤
      objective (lowerMatrix zero character l r) y + ∑ i, supply i := by
  rw [root_matrix_decomposition zero character l r t ht] at hx ⊢
  exact optimum_binary_bounds supply demand _ _ x y
    (fun i j => flexiblePenalty_le_one zero (t.map (character i j))) hx hy

theorem concrete_root_sensitivity {X A : Type*} [DecidableEq X] [DecidableEq A]
    (zero : A) (character : I → J → X → A) (l r t w : Tree X)
    (ht : t ∈ allRootings l r) (hw : w ∈ allRootings l r)
    (supply : I → ℕ) (demand : J → ℕ) (x y : I → J → ℕ)
    (hx : Optimal supply demand (matrixAt zero character t) x)
    (hy : Optimal supply demand (matrixAt zero character w) y) :
    objective (matrixAt zero character t) x ≤
      objective (matrixAt zero character w) y + ∑ i, supply i := by
  rw [root_matrix_decomposition zero character l r t ht] at hx ⊢
  rw [root_matrix_decomposition zero character l r w hw] at hy ⊢
  exact optimal_root_sensitivity supply demand _ _ _ x y
    (fun i j => flexiblePenalty_le_one zero (t.map (character i j)))
    (fun i j => flexiblePenalty_le_one zero (w.map (character i j))) hx hy

/-- Exact common-root criterion, expressed independently of which optimal flow was returned. -/
theorem concrete_common_root_iff {X A : Type*} [DecidableEq X] [DecidableEq A]
    (zero : A) (character : I → J → X → A) (l r t : Tree X)
    (ht : t ∈ allRootings l r) (supply : I → ℕ) (demand : J → ℕ)
    (x y : I → J → ℕ)
    (hx : Optimal supply demand (matrixAt zero character t) x)
    (hy : Optimal supply demand (lowerMatrix zero character l r) y) :
    objective (matrixAt zero character t) x = objective (lowerMatrix zero character l r) y ↔
      ∃ z, Optimal supply demand (lowerMatrix zero character l r) z ∧
        ∀ i j, z i j ≠ 0 →
          (zero ∈ leafStates (t.map (character i j)) →
            zero ∈ (fitch (t.map (character i j))).states) := by
  constructor
  · intro h
    exact ⟨x, (concrete_lower_bound_attainment zero character l r t ht
      supply demand x y hx.1 hy).mp h⟩
  · rintro ⟨z, hz, hs⟩
    have heq := (concrete_lower_bound_attainment zero character l r t ht
      supply demand z y hz.1 hy).mpr ⟨hz, hs⟩
    have upper := hx.2 z hz.1
    have lower := (concrete_optimum_bounds zero character l r t ht
      supply demand x y hx hy).1
    omega

end AllRootMisfits
