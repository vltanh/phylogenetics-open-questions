import NelpPairs.Defs
import NelpPairs.IntegerOrder

namespace NelpPairs.Arith

variable {n m k : ℕ}

def relabel (f : ℝ → ℝ) (e : Step n) : Step n := (e.1, f e.2.1, e.2.2)

lemma relabel_injective {f : ℝ → ℝ} (hf : Function.Injective f) :
    Function.Injective (relabel (n := n) f) := by
  rintro ⟨u, l, v⟩ ⟨u', l', v'⟩ h
  simpa [relabel, hf.eq_iff] using h

/-- Restrict the common relabelling to a network's edge lengths and path sums. -/
structure Preserves (N : Network n m) (f : ℝ → ℝ) (d : ℕ) : Prop where
  inj : Function.Injective f
  lengths : ∀ u v l, l ∈ N.graph.weights u v →
    ∃ a : ℕ, 0 < a ∧ f l = (a : ℝ) ∧ a ^ 2 ≤ d ^ d
  add : ∀ (p : WeightedPath n), p.Nodup →
    (∀ e ∈ p, e.2.1 ∈ N.graph.weights e.1 e.2.2) →
    pathLength (p.map (relabel f)) = f (pathLength p)

private abbrev Index (N : Network n m) := Σ u v, ↥(N.graph.weights u v)

private def weight {N : Network n m} (i : Index N) : ℝ := i.2.2.val

private lemma size_index (N : Network n m) : Fintype.card (Index N) = sizeLengths N := by
  simp [Index, Fintype.card_sigma, sizeLengths]

private def idx (N : Network n m) (e : Step n)
    (h : e.2.1 ∈ N.graph.weights e.1 e.2.2) : Index N := ⟨e.1, e.2.2, e.2.1, h⟩

private lemma idx_inj {N : Network n m} {e e' : Step n} {h h'}
    (he : idx N e h = idx N e' h') : e = e' := by
  exact congrArg (fun i : Index N => (i.1, i.2.2.val, i.2.1)) he

variable {ι : Type} [DecidableEq ι]

/-- A path with distinct steps selects a subset of the edge-length variables. -/
private lemma path_subset (N : Network n m) (E : Index N ↪ ι) (w : ι → ℝ) (f : ℝ → ℝ)
    (hw : ∀ i, w (E i) = weight i)
    (p : WeightedPath n) (hn : p.Nodup) (hp : ∀ e ∈ p, e.2.1 ∈ N.graph.weights e.1 e.2.2) :
    ∃ s : Finset ι, pathLength p = ∑ i ∈ s, w i ∧
      pathLength (p.map (relabel f)) = ∑ i ∈ s, f (w i) ∧
      ∀ i ∈ s, ∃ (e : Step n) (he : e ∈ p), i = E (idx N e (hp e he)) := by
  induction p with
  | nil => exact ⟨∅, by simp [pathLength]⟩
  | cons e p ih =>
    obtain ⟨hne, hn⟩ := List.nodup_cons.mp hn
    let he := hp e List.mem_cons_self
    let a := E (idx N e he)
    obtain ⟨s, hs, hs', hmem⟩ := ih hn (fun b hb => hp b (List.mem_cons_of_mem _ hb))
    have ha : a ∉ s := by
      intro h
      obtain ⟨b, hb, hab⟩ := hmem a h
      exact hne ((idx_inj (E.injective hab)).symm ▸ hb)
    have heq : w a = e.2.1 := hw (idx N e he)
    refine ⟨insert a s, ?_, ?_, ?_⟩
    · rw [Finset.sum_insert ha, heq, ← hs]
      simp [pathLength]
    · rw [Finset.sum_insert ha, heq, ← hs']
      simp [pathLength, relabel]
    · intro i hi
      rcases Finset.mem_insert.mp hi with rfl | h
      · exact ⟨e, List.mem_cons_self, rfl⟩
      · obtain ⟨b, hb, hab⟩ := hmem _ h
        exact ⟨b, List.mem_cons_of_mem _ hb, hab⟩

private lemma preserves_of_sums (N : Network n m) (E : Index N ↪ ι)
    (w : ι → ℝ) (hw : ∀ i, w (E i) = weight i) (f : ℝ → ℝ) (d : ℕ)
    (hf : Function.Injective f)
    (hi : ∀ i, ∃ a : ℕ, 0 < a ∧ f (w i) = (a : ℝ) ∧ a ^ 2 ≤ d ^ d)
    (hs : ∀ s : Finset ι, f (∑ i ∈ s, w i) = ∑ i ∈ s, f (w i)) : Preserves N f d := by
  refine ⟨hf, ?_, ?_⟩
  · intro u v l hl
    let i : Index N := ⟨u, v, l, hl⟩
    have h := hi (E i)
    rw [hw] at h
    exact h
  · intro p hn hp
    obtain ⟨s, h, h', _⟩ := path_subset N E w f hw p hn hp
    rw [h, h', hs]

/-- Each occurrence of a length on an edge is indexed separately, in a common
system for the networks. -/
lemma common_relabelling (N : Network n m) (M : Network k m) :
    let d := sizeLengths N + sizeLengths M
    ∃ f : ℝ → ℝ, Preserves N f d ∧ Preserves M f d := by
  classical
  let w : Index N ⊕ Index M → ℝ := Sum.elim weight weight
  have hw : ∀ i, 0 < w i := by
    rintro (i | i)
    · exact N.positive _ _ _ i.2.2.property
    · exact M.positive _ _ _ i.2.2.property
  obtain ⟨f, hf, hi, hs, _⟩ := integer_order w hw
  rw [Fintype.card_sum, size_index, size_index] at hi
  exact ⟨f, preserves_of_sums N Function.Embedding.inl w (fun _ => rfl) f _ hf hi hs,
    preserves_of_sums M Function.Embedding.inr w (fun _ => rfl) f _ hf hi hs⟩

private lemma reach_step {N : Network n m} {u v : Vert n} {p : WeightedPath n}
    (hp : follows N.graph u v p) (e : Step n) (he : e ∈ p) :
    Relation.TransGen (arc N.graph) u e.2.2 ∧ e.2.1 ∈ N.graph.weights e.1 e.2.2 := by
  induction p generalizing u with
  | nil => simp at he
  | cons a p ih =>
    obtain ⟨rfl, hl, hp⟩ := hp
    have ha : arc N.graph a.1 a.2.2 := ⟨_, hl⟩
    rcases List.mem_cons.mp he with rfl | h
    · exact ⟨.single ha, hl⟩
    · obtain ⟨hreach, hwt⟩ := ih hp h
      exact ⟨.head ha hreach, hwt⟩

private lemma nodup {N : Network n m} {u v : Vert n} {p : WeightedPath n}
    (hp : follows N.graph u v p) : p.Nodup := by
  induction p generalizing u with
  | nil => exact List.nodup_nil
  | cons e p ih =>
    obtain ⟨_, _, hp⟩ := hp
    exact List.nodup_cons.mpr
      ⟨fun h => N.acyclic e.2.2 (reach_step hp e h).1, ih hp⟩

variable {N : Network n m} {u v : Vert n} {p : WeightedPath n} {f : ℝ → ℝ} {d : ℕ}

lemma Preserves.length (h : Preserves N f d) (hp : follows N.graph u v p) :
    pathLength (p.map (relabel f)) = f (pathLength p) :=
  h.add p (nodup hp) fun e he => (reach_step hp e he).2

private noncomputable def shared (p q : WeightedPath n) : WeightedPath n := by
  classical
  exact ((p.zip q).takeWhile (fun a => decide (a.1 = a.2))).map Prod.fst

private lemma shared_sublist (p q : WeightedPath n) : (shared p q).Sublist p := by
  induction p generalizing q with
  | nil => simp [shared]
  | cons e p ih =>
    cases q with
    | nil => simp [shared]
    | cons b q =>
      by_cases h : e = b
      · simpa [shared, List.takeWhile_cons, h] using (ih q).cons_cons b
      · simp [shared, h]

private lemma shared_relabel (hf : Function.Injective f) (p q : WeightedPath n) :
    shared (p.map (relabel f)) (q.map (relabel f)) = (shared p q).map (relabel f) := by
  unfold shared
  simp only [List.zip_map, List.takeWhile_map, List.map_map]
  simp [Function.comp_def, (relabel_injective hf).eq_iff]

lemma Preserves.shared_length (h : Preserves N f d) (hp : follows N.graph u v p)
    (q : WeightedPath n) :
    commonPrefixLength (p.map (relabel f)) (q.map (relabel f)) = f (commonPrefixLength p q) := by
  change pathLength (shared _ _) = f (pathLength (shared _ _))
  rw [shared_relabel h.inj]
  have hs := shared_sublist p q
  exact h.add _ (hs.nodup (nodup hp)) fun e he => (reach_step hp e (hs.subset he)).2

end NelpPairs.Arith
