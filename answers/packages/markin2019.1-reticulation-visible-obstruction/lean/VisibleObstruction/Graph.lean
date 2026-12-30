module
public import VisibleObstruction.Tables

@[expose] public section
namespace VisibleObstruction

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- A checked vertex list is a literal directed walk. -/
theorem follows_reach {n : ℕ} {E : Edges n} {u v : Fin n}
    {xs : List (Fin n)} (h : Follows E u xs v) : Reach E u v := by
  induction xs generalizing u with
  | nil =>
    change u = v at h
    subst v
    exact Relation.ReflTransGen.refl
  | cons x xs ih =>
    change (u,x) ∈ E ∧ Follows E x xs v at h
    exact Relation.ReflTransGen.head h.1 (ih h.2)

/-- Transitivity gives completeness and the listed walks give soundness. -/
theorem matrix_reach {n : ℕ} {E : Edges n} {M : Fin n → Finset (Fin n)}
    {P : Fin n → Fin n → List (Fin n)} (h : MatrixCertificate E M P)
    (u v : Fin n) : Reach E u v ↔ v ∈ M u := by
  constructor
  · intro hr
    induction hr with
    | refl => exact h.1 u
    | @tail b c hab hbc ih =>
      exact h.2.2.1 u b c ih (h.2.1 b c hbc)
  · intro hm
    exact follows_reach (h.2.2.2 u v hm)

theorem cluster_of_certificate {n l : ℕ} {E : Edges n}
    {M : Fin n → Finset (Fin n)} {P : Fin n → Fin n → List (Fin n)}
    (h : MatrixCertificate E M P) (leaf : Fin l → Fin n) (v : Fin n) :
    cluster E leaf v = computedCluster M leaf v := by
  classical
  ext x
  simp only [cluster, computedCluster, Finset.mem_filter, Finset.mem_univ, true_and]
  exact matrix_reach h v (leaf x)

theorem clades_of_certificate {n l : ℕ} {E : Edges n}
    {M : Fin n → Finset (Fin n)} {P : Fin n → Fin n → List (Fin n)}
    (h : MatrixCertificate E M P) (leaf : Fin l → Fin n) :
    graphClades E leaf = computedClades M leaf := by
  classical
  have hf : cluster E leaf = computedCluster M leaf :=
    funext (cluster_of_certificate h leaf)
  simp only [graphClades, computedClades, hf]

/-- No directed cycle can have a strictly increasing natural rank. -/
theorem acyclic_of_rank {n : ℕ} {E : Edges n} (rank : Fin n → ℕ)
    (h : ∀ u v, (u,v) ∈ E → rank u < rank v) :
    ∀ v, ¬ Relation.TransGen (Arc E) v v := by
  have inc : ∀ u v, Relation.TransGen (Arc E) u v → rank u < rank v := by
    intro u v hp
    induction hp with
    | single e => exact h _ _ e
    | tail _ e ih => exact lt_trans ih (h _ _ e)
  intro v hp
  exact (Nat.lt_irrefl (rank v)) (inc v v hp)

/-- An arbitrary walk cannot leave a forward-closed vertex set. -/
theorem reach_stays_in {n : ℕ} {E : Edges n} {A : Finset (Fin n)}
    (closed : ∀ u v, u ∈ A → (u,v) ∈ E → v ∈ A)
    {u v : Fin n} (hu : u ∈ A) (hr : Reach E u v) : v ∈ A := by
  induction hr with
  | refl => exact hu
  | tail _ e ih => exact closed _ _ ih e

/-- The displayed-bit capacity is literal: the decoder is defined by actual edge deletion. -/
theorem displays_use_switches {n k l : ℕ} (N : Network n k l) :
    {A : Clades l | ∃ s : Switch k, display N s = A} = Set.range (display N) := by
  rfl

/-- The number of distinct literal displayed clade families is at most `2^k`. -/
theorem display_count_bound {n k l : ℕ} (N : Network n k l) :
    ((Finset.univ : Finset (Switch k)).image (display N)).card ≤ 2 ^ k := by
  classical
  have h := Finset.card_image_le (s := (Finset.univ : Finset (Switch k)))
    (f := display N)
  simpa [Switch, Fintype.card_fun] using h

-- These are small finite certificates, proved by kernel reduction when compiled.
theorem base_certificate : MatrixCertificate witness.edges baseMatrix basePaths := by decide

theorem switching_certificate (s : Switch 2) :
    MatrixCertificate (switching witness s) (switchMatrix s) (switchPaths s) := by
  have hall : ∀ t : Switch 2,
      MatrixCertificate (switching witness t) (switchMatrix t) (switchPaths t) := by decide
  exact hall s

theorem middle_certificate : MatrixCertificate middle.edges middleMatrix middlePaths := by decide

theorem witness_valid : Valid witness := by
  refine ⟨by decide, ?_, ?_⟩
  · intro v
    apply (matrix_reach base_certificate witness.root v).mpr
    exact (show ∀ w : Fin 14, w ∈ baseMatrix witness.root by decide) v
  · apply acyclic_of_rank (fun v : Fin 14 => v.val)
    decide

theorem middle_valid : Valid middle := by
  refine ⟨by decide, ?_, ?_⟩
  · intro v
    apply (matrix_reach middle_certificate middle.root v).mpr
    exact (show ∀ w : Fin 10, w ∈ middleMatrix middle.root by decide) v
  · apply acyclic_of_rank (fun v : Fin 10 => v.val)
    decide

theorem exactly_two_reticulations :
    ((Finset.univ : Finset (Fin 14)).filter (IsRetic witness.edges)).card = 2 := by decide

theorem witness_reticulation_visible : ReticulationVisible witness := by
  intro i
  refine ⟨visibleTips i, ?_⟩
  intro h
  have hclosed : ∀ j : Fin 2, ∀ u v : Fin 14,
      u ∈ avoidingSets j → (u,v) ∈ withoutVertex witness.edges (witness.retic j) →
        v ∈ avoidingSets j := by decide
  have hroot : ∀ j : Fin 2, witness.root ∈ avoidingSets j := by decide
  have hnot : ∀ j : Fin 2, witness.leaf (visibleTips j) ∉ avoidingSets j := by decide
  exact hnot i (reach_stays_in (hclosed i) (hroot i) h)

theorem witness_not_tree_child :
    ∃ v : Fin 14, (children witness.edges v).Nonempty ∧
      ∀ w ∈ children witness.edges v, IsRetic witness.edges w := by
  exact ⟨4, by decide, by decide⟩

theorem witness_display (s : Switch 2) : display witness s = displayTable s := by
  change graphClades (switching witness s) witness.leaf = _
  rw [clades_of_certificate (switching_certificate s) witness.leaf]
  exact (show ∀ t : Switch 2,
    computedClades (switchMatrix t) witness.leaf = displayTable t by decide) s

theorem witness_displays_inputs (i : Fin 3) :
    display witness (chosenSwitches i) = inputTrees i := by
  rw [witness_display]
  exact (show ∀ j : Fin 3, displayTable (chosenSwitches j) = inputTrees j by decide) i

theorem common_cluster_in_inputs : ∀ i : Fin 3, commonCluster ∈ inputTrees i := by decide

theorem distinct_inputs : Function.Injective inputTrees := by decide

theorem input_rf_distances :
    rf (inputTrees 0) (inputTrees 1) = 2 ∧
    rf (inputTrees 0) (inputTrees 2) = 4 ∧
    rf (inputTrees 1) (inputTrees 2) = 2 := by decide

theorem middle_switching (s : Switch 0) : switching middle s = middle.edges := by
  ext e
  simp [switching]

theorem middle_display (s : Switch 0) : display middle s = inputTrees 1 := by
  change graphClades (switching middle s) middle.leaf = _
  rw [middle_switching, clades_of_certificate middle_certificate middle.leaf]
  decide

/-- All four candidate incoming arcs for the common hardwired cluster have bypass walks. -/
theorem witness_not_separated : ¬ Separated witness commonCluster := by
  rintro ⟨u,v,hedge,hcluster,hbridge⟩
  have hc : computedCluster baseMatrix witness.leaf v = commonCluster := by
    rw [← cluster_of_certificate base_certificate witness.leaf v]
    exact hcluster
  have paths : ∀ a b : Fin 14, (a,b) ∈ witness.edges →
      computedCluster baseMatrix witness.leaf b = commonCluster →
      Follows (undirectedAfter witness.edges a b) a (alternatePaths a b) b := by decide
  exact hbridge (follows_reach (paths u v hedge hc))

/-- There is not even one tree arc between two vertices with reticulation children. -/
theorem no_adjacent_retic_tails : ∀ u v : Fin 14,
    ReticTail witness.edges u → ReticTail witness.edges v →
      ¬ TreeArc witness.edges u v := by decide

theorem no_long_order_path {m : ℕ} (hm : 2 ≤ m) (p : Fin m → Fin 14) :
    ¬ OrderPath witness.edges p := by
  intro hp
  let i : Fin m := ⟨0, by omega⟩
  let j : Fin m := ⟨1, by omega⟩
  exact no_adjacent_retic_tails (p i) (p j) (hp.2.1 i) (hp.2.1 j)
    (hp.2.2 i j rfl)

theorem single_order_step_fixed {F : Edges 14}
    (h : ReticulationOrderStep witness.edges F) : F = witness.edges := by
  rcases h with h | ⟨m,hm,p,t,σ,hpath,_⟩
  · exact h.symm
  · exact False.elim (no_long_order_path hm p hpath)

/-- The obstruction concerns every sequence of source reorderings, not one chosen local move. -/
theorem all_order_sequences_fixed {F : Edges 14}
    (h : Relation.ReflTransGen ReticulationOrderStep witness.edges F) : F = witness.edges := by
  induction h with
  | refl => rfl
  | @tail B F _ hstep ih =>
    subst B
    exact single_order_step_fixed hstep

theorem no_separated_reordering {F : Edges 14}
    (h : Relation.ReflTransGen ReticulationOrderStep witness.edges F) :
    ¬ Separated {witness with edges := F} commonCluster := by
  have hf := all_order_sequences_fixed h
  subst F
  exact witness_not_separated

end VisibleObstruction
