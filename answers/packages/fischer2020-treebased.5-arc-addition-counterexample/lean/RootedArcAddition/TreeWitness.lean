import RootedArcAddition.SupportTree

namespace RootedArcAddition

/-- A finite spanning arborescence. The parent axioms and the topological rank
imply that every active vertex is reachable from the specified root. -/
theorem Arborescence.root_reaches {E : ℕ → ℕ → Prop} {count root : ℕ}
    {leaves : Finset ℕ} (T : Arborescence E count root leaves)
    (v : ℕ) (hv : v < count) : Reach T.edge root v := by
  have aux : ∀ r, ∀ v < count, T.rank v = r → Reach T.edge root v := by
    intro r
    induction r using Nat.strong_induction_on with
    | ind r ih =>
      intro v hv hr
      by_cases hroot : v = root
      · subst v; exact .refl
      · obtain ⟨u, huv⟩ := T.parent v hv hroot
        have hru : T.rank u < r := hr ▸ T.forward huv
        exact (ih (T.rank u) hru u (T.bounded huv).1 rfl).tail huv
  exact aux (T.rank v) v hv rfl

def Arborescence.toSupport {E : ℕ → ℕ → Prop} {count root n : ℕ}
    {leaves : Finset ℕ} (T : Arborescence E count root leaves)
    (leaf : Fin n → ℕ) (henum : ∀ u ∈ leaves, ∃ i, u = leaf i) :
    Support E count n where
  edge := T.edge
  subset := T.subset
  bounded := T.bounded
  uniqueParent := T.uniqueParent
  rank := T.rank
  forward := T.forward
  leafVertex := leaf
  noExtraLeaf := by
    intro u hu hsink
    exact henum u ((T.leaf_iff u hu).mp hsink)

/-- A completely explicit certificate for a tree specified by a finite arc table.
All certificate fields quantify over finite sets, so concrete certificates can
be discharged by Lean's kernel-reduced `decide`. -/
def tableArborescence (E : ℕ → ℕ → Prop) (count root : ℕ)
    (leaves : Finset ℕ) (T : Finset (ℕ × ℕ)) (rank : ℕ → ℕ)
    (hsub : ∀ e ∈ T, E e.1 e.2)
    (hbound : ∀ e ∈ T, e.1 < count ∧ e.2 < count)
    (hroot : root < count)
    (hrootnone : ∀ e ∈ T, e.2 ≠ root)
    (hunique : ∀ e ∈ T, ∀ f ∈ T, e.2 = f.2 → e.1 = f.1)
    (hparent : ∀ v ∈ Finset.range count, v ≠ root →
      ∃ u ∈ Finset.range count, (u, v) ∈ T)
    (hforward : ∀ e ∈ T, rank e.1 < rank e.2)
    (hleaf : ∀ u ∈ Finset.range count,
      (∀ e ∈ T, e.1 ≠ u) ↔ u ∈ leaves) :
    Arborescence E count root leaves where
  edge := fun u v => (u, v) ∈ T
  subset := fun h => hsub _ h
  bounded := fun h => hbound _ h
  root_lt := hroot
  root_no_parent := by
    intro u h
    exact hrootnone (u, root) h rfl
  uniqueParent := by
    intro u v w hu hv
    exact hunique (u, w) hu (v, w) hv rfl
  parent := by
    intro v hv hne
    obtain ⟨u, _, huv⟩ := hparent v (Finset.mem_range.mpr hv) hne
    exact ⟨u, huv⟩
  rank := rank
  forward := fun h => hforward _ h
  leaf_iff := by
    intro u hu
    rw [← hleaf u (Finset.mem_range.mpr hu)]
    constructor
    · intro hs e he hfirst
      exact hs e.2 (by simpa only [← hfirst] using he)
    · intro hs v huv
      exact hs (u, v) huv rfl

theorem reach_eq_or_rank_lt {V : Type*} {E : V → V → Prop} (rank : V → ℕ)
    (forward : ∀ {u v}, E u v → rank u < rank v)
    {u v : V} (p : Reach E u v) : u = v ∨ rank u < rank v := by
  induction p with
  | refl => exact Or.inl rfl
  | @tail b c p e ih =>
    right
    rcases ih with rfl | h
    · exact forward e
    · exact lt_trans h (forward e)

theorem reach_antisymmetric_of_rank {V : Type*} {E : V → V → Prop}
    (rank : V → ℕ) (forward : ∀ {u v}, E u v → rank u < rank v)
    {u v : V} (huv : Reach E u v) (hvu : Reach E v u) : u = v := by
  rcases reach_eq_or_rank_lt rank forward huv with h | h
  · exact h
  · rcases reach_eq_or_rank_lt rank forward hvu with h' | h'
    · exact h'.symm
    · exact False.elim ((Nat.lt_asymm h) h')

end RootedArcAddition
