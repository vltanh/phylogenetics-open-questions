import RootedArcAddition.Subdivision

namespace RootedArcAddition

/-- In a directed forest, two ancestors of one vertex are comparable. -/
theorem comparable_of_common_descendant {V : Type*} (T : V → V → Prop)
    (uniqueParent : ∀ {u v w}, T u w → T v w → u = v)
    {u v w : V} (p : Reach T u w) (q : Reach T v w) :
    Reach T u v ∨ Reach T v u := by
  induction p generalizing v with
  | refl => exact Or.inr q
  | @tail b c p e ih =>
    rcases q.cases_tail with heq | ⟨d, hprefix, hlast⟩
    · subst v
      exact Or.inl (p.tail e)
    · have hbd : b = d := uniqueParent e hlast
      subst d
      exact ih hprefix

/- Data of a finite spanning support arborescence, with a topological ranking.
For the antichain obstruction, uniqueness of parent and absence of extra leaves
suffice; connectivity to the original root is deliberately not needed. -/
/-- Every active vertex of a finite acyclic support forest reaches a labelled leaf. -/
theorem Support.reaches_leaf {E : ℕ → ℕ → Prop} {count n : ℕ}
    (T : Support E count n) (u : ℕ) (hu : u < count) :
    ∃ i : Fin n, Reach T.edge u (T.leafVertex i) := by
  classical
  let S := (Finset.range count).filter (fun v => Reach T.edge u v)
  have huS : u ∈ S := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr hu, Relation.ReflTransGen.refl⟩
  obtain ⟨v, hvS, hmax⟩ := Finset.exists_max_image S T.rank ⟨u, huS⟩
  have hv : v < count := Finset.mem_range.mp (Finset.mem_filter.mp hvS).1
  have huv : Reach T.edge u v := (Finset.mem_filter.mp hvS).2
  have hsink : ∀ w, ¬T.edge v w := by
    intro w hvw
    have hw : w < count := (T.bounded hvw).2
    have hwS : w ∈ S := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr hw, huv.tail hvw⟩
    exact (Nat.not_le_of_lt (T.forward hvw)) (hmax w hwS)
  obtain ⟨i, hi⟩ := T.noExtraLeaf v hv hsink
  exact ⟨i, hi ▸ huv⟩

/-- The leaf assignment used in the antichain theorem is derived from a support
forest, rather than assumed as an unrelated comparison oracle. -/
theorem Support.exists_leaf_assignment {E : ℕ → ℕ → Prop} {count n : ℕ}
    (T : Support E count n) (hn : 0 < n) :
    ∃ leaf : ℕ → Fin n, ∀ u < count, ∀ v < count,
      leaf u = leaf v → Reach E u v ∨ Reach E v u := by
  classical
  let leaf : ℕ → Fin n := fun u =>
    if hu : u < count then Classical.choose (T.reaches_leaf u hu) else ⟨0, hn⟩
  refine ⟨leaf, ?_⟩
  intro u hu v hv heq
  have huleaf : Reach T.edge u (T.leafVertex (leaf u)) := by
    simpa only [leaf, dif_pos hu] using Classical.choose_spec (T.reaches_leaf u hu)
  have hvleaf : Reach T.edge v (T.leafVertex (leaf v)) := by
    simpa only [leaf, dif_pos hv] using Classical.choose_spec (T.reaches_leaf v hv)
  rw [heq] at huleaf
  rcases comparable_of_common_descendant T.edge T.uniqueParent huleaf hvleaf with h | h
  · exact Or.inl (reach_mono (fun {_ _} e => T.subset e) h)
  · exact Or.inr (reach_mono (fun {_ _} e => T.subset e) h)

/-- A completely graph-level ordered-antichain lower bound: every legal sequence
ending in a support arborescence uses at least as many additions as certificate layers. -/
theorem raw_sequence_support_lower_bound {base q n k : ℕ} (hn : 0 < n)
    (A : Fin q → Finset ℕ) (stage : ℕ → ℕ → ℕ → Prop)
    (hbound : ∀ i {v}, v ∈ A i → v < base)
    (hsize : ∀ i, n < (A i).card)
    (hinitial : ∀ i, Antichain (Reach (stage 0)) (A i : Set ℕ))
    (hordered : ∀ i j, i < j →
      Ordered (Reach (stage 0)) (A i : Set ℕ) (A j : Set ℕ))
    (steps : ∀ t < k, RawStep (stage t) (stage (t+1)) (base+2*t))
    (support : Support (stage k) (base+2*k) n) : q ≤ k := by
  obtain ⟨leaf, hleaf⟩ := support.exists_leaf_assignment hn
  apply raw_sequence_lower_bound A stage hbound hsize hinitial hordered steps leaf
  intro i u hu v hv heq
  have hu' := hbound i hu
  have hv' := hbound i hv
  exact hleaf u (by omega) v (by omega) heq

end RootedArcAddition
