import NelpPairs.Extend

/-!
# Pruning to a taxon pair

The vertices kept by `prune` contain every ancestor of either selected leaf.
`Br.start` equips the induced graph with its labels and records how paths,
observations, NELP and tree topology restrict to it.
-/

namespace NelpPairs.Br

open Trace
open scoped Classical

variable {n m : ℕ} {N : Network n m} {a b : Vert n} {x y : Fin m} {p : WeightedPath n}

private theorem kept_weight {l : ℝ} :
    l ∈ (prune N x y).weights a b ↔
      a ∈ (prune N x y).vertices ∧ b ∈ (prune N x y).vertices ∧ l ∈ N.graph.weights a b := by
  unfold prune
  dsimp only
  split
  next h => simp [h.1, h.2]
  next h =>
    simp only [Finset.notMem_empty, false_iff]
    exact fun h' => h ⟨h'.1, h'.2.1⟩

private theorem kept_arc :
    arc (prune N x y) a b ↔
      a ∈ (prune N x y).vertices ∧ b ∈ (prune N x y).vertices ∧ arc N.graph a b := by
  constructor
  · rintro ⟨l, hl⟩
    obtain ⟨ha, hb, h⟩ := kept_weight.mp hl
    exact ⟨ha, hb, l, h⟩
  · rintro ⟨ha, hb, l, h⟩
    exact ⟨l, kept_weight.mpr ⟨ha, hb, h⟩⟩

private theorem kept_parent (hb : b ∈ (prune N x y).vertices) (hab : arc N.graph a b) :
    a ∈ (prune N x y).vertices := by
  obtain ⟨_, p, hp⟩ := Finset.mem_filter.mp hb
  refine Finset.mem_filter.mpr ⟨(N.arcEndpoints _ _ hab).1, ?_⟩
  obtain ⟨l, hl⟩ := hab
  exact ⟨(a, l, b) :: p, hp.imp (fun h => consPath.mpr ⟨rfl, hl, h⟩)
    (fun h => consPath.mpr ⟨rfl, hl, h⟩)⟩

theorem keep_path (hb : b ∈ (prune N x y).vertices) (hp : follows N.graph a b p) :
    a ∈ (prune N x y).vertices ∧ follows (prune N x y) a b p := by
  induction p generalizing a with
  | nil =>
    have h := nilPath.mp hp
    exact ⟨h.symm ▸ hb, nilPath.mpr h⟩
  | cons e p ih =>
    obtain ⟨c, l, d⟩ := e
    obtain ⟨rfl, hl, ht⟩ := consPath.mp hp
    obtain ⟨hd, ht'⟩ := ih ht
    have ha := kept_parent hd ⟨l, hl⟩
    exact ⟨ha, consPath.mpr ⟨rfl, kept_weight.mpr ⟨ha, hd, hl⟩, ht'⟩⟩

theorem label_kept (N : Network n m) (x y : Fin m) :
    N.labels x ∈ (prune N x y).vertices ∧ N.labels y ∈ (prune N x y).vertices :=
  ⟨Finset.mem_filter.mpr ⟨(leaf N x).1, [], .inl (nilPath.mpr rfl)⟩,
    Finset.mem_filter.mpr ⟨(leaf N y).1, [], .inr (nilPath.mpr rfl)⟩⟩

theorem path_of_prune (hp : follows (prune N x y) a b p) : follows N.graph a b p := by
  induction p generalizing a with
  | nil => exact nilPath.mpr (nilPath.mp hp)
  | cons e p ih =>
    obtain ⟨c, l, d⟩ := e
    obtain ⟨rfl, hl, ht⟩ := consPath.mp hp
    exact consPath.mpr ⟨rfl, (kept_weight.mp hl).2.2, ih ht⟩

private theorem kept_sink {G : Graph n} (hs : Sink G a) (hp : follows G a b p) : b = a := by
  cases p with
  | nil => exact (nilPath.mp hp).symm
  | cons e p =>
    obtain ⟨c, l, d⟩ := e
    obtain ⟨rfl, hl, _⟩ := consPath.mp hp
    exact (hs d ⟨l, hl⟩).elim

private theorem prune_leaves (N : Network n m) (x y : Fin m) (v : Vert n) :
    (v ∈ (prune N x y).vertices ∧ Sink (prune N x y) v) ↔
      N.labels x = v ∨ N.labels y = v := by
  obtain ⟨hx, hy⟩ := label_kept N x y
  constructor
  · rintro ⟨hv, hs⟩
    obtain ⟨_, p, h | h⟩ := Finset.mem_filter.mp hv
    · exact .inl (kept_sink hs (keep_path hx h).2)
    exact .inr (kept_sink hs (keep_path hy h).2)
  · rintro (rfl | rfl)
    · exact ⟨hx, fun u hu => (leaf N x).2 u (kept_arc.mp hu).2.2⟩
    exact ⟨hy, fun u hu => (leaf N y).2 u (kept_arc.mp hu).2.2⟩

private theorem prune_network (N : Network n m) (x y : Fin m) (hne : x ≠ y) :
    ∃ P : Network n 2, P.graph = prune N x y ∧ P.labels 0 = N.labels x ∧
      P.labels 1 = N.labels y := by
  let labels : Fin 2 ↪ Vert n := {
    toFun := fun i => if i = 0 then N.labels x else N.labels y
    inj' := by
      intro i j
      fin_cases i <;> fin_cases j <;> simp [hne, hne.symm]
  }
  refine ⟨{
    graph := prune N x y
    labels := labels
    rooted := ?_
    acyclic := ?_
    noIncomingRoot := fun u h => N.noIncomingRoot u (kept_arc.mp h).2.2
    arcEndpoints := fun _ _ h => ⟨(kept_arc.mp h).1, (kept_arc.mp h).2.1⟩
    positive := fun u v l h => N.positive u v l (kept_weight.mp h).2.2
    leaves := ?_
  }, rfl, rfl, rfl⟩
  · obtain ⟨p, hp⟩ := N.rooted.2 _ (leaf N x).1
    refine ⟨(keep_path (label_kept N x y).1 hp).1, ?_⟩
    intro v hv
    obtain ⟨q, hq⟩ := N.rooted.2 v (Finset.mem_filter.mp hv).1
    exact ⟨q, (keep_path hv hq).2⟩
  · intro u hu
    exact N.acyclic u (Relation.TransGen.mono (fun _ _ h => (kept_arc.mp h).2.2) u u hu)
  · intro v
    rw [prune_leaves]
    constructor
    · rintro (hx | hy)
      · exact ⟨0, hx⟩
      exact ⟨1, hy⟩
    · rintro ⟨i, hi⟩
      fin_cases i
      · exact .inl hi
      exact .inr hi

/-- The induced subnetwork on all paths to the selected leaves. -/
theorem start (N : Network n m) (x y : Fin m) (hne : x ≠ y) :
    ∃ P : Network n 2, P.graph = prune N x y ∧
      P.labels 0 = N.labels x ∧ P.labels 1 = N.labels y ∧
      (Nelp N → Nelp P) ∧ (TreeTopology N → TreeTopology P) ∧
      (∀ h p q, PairDisplay P 0 1 h p q ↔ PairDisplay N x y h p q) ∧
      (∀ s : WeightedPath n, follows N.graph N.graph.root (N.labels x) s →
        follows P.graph P.graph.root (P.labels 0) s) := by
  obtain ⟨P, hP, h0, h1⟩ := prune_network N x y hne
  obtain ⟨hx, hy⟩ := label_kept N x y
  refine ⟨P, hP, h0, h1, ?_, ?_, ?_, ?_⟩
  · intro h u v p q hp hq he
    rw [hP] at hp hq
    exact h u v p q (path_of_prune hp) (path_of_prune hq) he
  · intro h v hv ne
    rw [hP] at hv ne ⊢
    obtain ⟨u, hu, uniq⟩ := h v (Finset.mem_filter.mp hv).1 ne
    exact ⟨u, kept_arc.mpr ⟨kept_parent hv hu, hv, hu⟩,
      fun w hw => uniq w (kept_arc.mp hw).2.2⟩
  · intro h p q
    unfold PairDisplay
    rw [hP, h0, h1]
    constructor
    · rintro ⟨a, b, ha, hb, t⟩
      exact ⟨a, b, path_of_prune ha, path_of_prune hb, t⟩
    · rintro ⟨a, b, ha, hb, t⟩
      exact ⟨a, b, (keep_path hx ha).2, (keep_path hy hb).2, t⟩
  · intro s hs
    rw [hP, h0]
    exact (keep_path hx hs).2

end NelpPairs.Br
