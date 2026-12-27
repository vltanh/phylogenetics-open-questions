module
public import FragmentRefinement.Defs

@[expose] public noncomputable section

namespace FragmentRefinement

variable {X : Type*} [DecidableEq X] {C : Finset X} {lower : ℝ}
  {tip : X → ℝ} {obs : Observations X} {l r t : DepthTree X} {h : ℝ}

lemma DepthTree.nonempty (t : DepthTree X) : t.leaves.Nonempty := by
  induction t with
  | leaf x d => exact ⟨x, Finset.mem_singleton_self _⟩
  | fork _ _ _ hl _ =>
    obtain ⟨x, hx⟩ := hl
    exact ⟨x, Finset.mem_union_left _ hx⟩

private lemma absent {i : X} (hi : i ∉ t.leaves) : t.leafHeight i = none := by
  induction t with
  | leaf x d =>
    have hx : x ≠ i := by rintro rfl; exact hi (Finset.mem_singleton_self _)
    simp [DepthTree.leafHeight, hx]
  | fork _ _ _ hl hr =>
    simp only [DepthTree.leaves, Finset.mem_union, not_or] at hi
    simp [DepthTree.leafHeight, hl hi.1, hr hi.2]

lemma Realizes.children (ht : Realizes C lower tip obs (.fork h l r)) :
    Realizes l.leaves h tip obs l ∧ Realizes r.leaves h tip obs r := by
  obtain ⟨rfl, ⟨_,hd,pl,pr⟩, height, data⟩ := ht
  refine ⟨⟨rfl, pl, ?_, ?_⟩, ⟨rfl, pr, ?_, ?_⟩⟩
  · intro i hi
    have eq := height i (Finset.mem_union_left _ hi)
    rw [DepthTree.leafHeight, absent (Finset.disjoint_left.mp hd hi)] at eq
    cases he : l.leafHeight i with
    | none => simp [he] at eq
    | some d => simpa [he] using eq
  · intro i hi j hj ne v eq
    simpa [DepthTree.lcaHeight, hi, hj] using
      data i (Finset.mem_union_left _ hi) j (Finset.mem_union_left _ hj) ne v eq
  · intro i hi
    simpa [DepthTree.leafHeight, absent (Finset.disjoint_right.mp hd hi)] using
      height i (Finset.mem_union_right _ hi)
  · intro i hi j hj ne v eq
    simpa [DepthTree.lcaHeight, hi, hj, Finset.disjoint_right.mp hd hi] using
      data i (Finset.mem_union_right _ hi) j (Finset.mem_union_right _ hj) ne v eq

lemma Realizes.cross (ht : Realizes C lower tip obs (.fork h l r)) :
    ∀ i ∈ l.leaves, ∀ j ∈ r.leaves, ∀ v, obs i j = some v → v = h := by
  obtain ⟨rfl, ⟨_,hd,_⟩, _, data⟩ := ht
  intro i hi j hj v eq
  have ne : i ≠ j := by rintro rfl; exact Finset.disjoint_left.mp hd hi hj
  simpa [DepthTree.lcaHeight, hi, hj, Finset.disjoint_right.mp hd hj] using
    (data i (Finset.mem_union_left _ hi) j (Finset.mem_union_right _ hj) ne v eq).symm

lemma Realizes.cross_rev (ht : Realizes C lower tip obs (.fork h l r)) :
    ∀ i ∈ l.leaves, ∀ j ∈ r.leaves, ∀ v, obs j i = some v → v = h := by
  obtain ⟨rfl, ⟨_,hd,_⟩, _, data⟩ := ht
  intro i hi j hj v eq
  have ne : i ≠ j := by rintro rfl; exact Finset.disjoint_left.mp hd hi hj
  simpa [DepthTree.lcaHeight, hi, hj, Finset.disjoint_right.mp hd hj,
    Finset.disjoint_left.mp hd hi] using
    (data j (Finset.mem_union_right _ hj) i (Finset.mem_union_left _ hi) ne.symm v eq).symm

lemma Realizes.tip_above (ht : Realizes C lower tip obs t) : ∀ i ∈ C, lower < tip i := by
  induction t generalizing C lower with
  | leaf x d =>
    obtain ⟨rfl, lt, height, _⟩ := ht
    intro i hi
    obtain rfl := Finset.mem_singleton.mp hi
    have he : d = tip i := by simpa [DepthTree.leafHeight] using height i hi
    exact he ▸ (show lower < d from lt)
  | fork h l r hl hr =>
    intro i hi
    rw [← ht.1, DepthTree.leaves, Finset.mem_union] at hi
    have lt : lower < h := ht.2.1.1
    exact lt.trans (hi.elim (hl ht.children.1 i) (hr ht.children.2 i))

lemma Realizes.obs_above (ht : Realizes C lower tip obs t) :
    ∀ i ∈ C, ∀ j ∈ C, i ≠ j → ∀ v, obs i j = some v → lower < v := by
  induction t generalizing C lower with
  | leaf x d =>
    intro i hi j hj ne
    rw [← ht.1, DepthTree.leaves, Finset.mem_singleton] at hi hj
    exact (ne (hi.trans hj.symm)).elim
  | fork h l r hl hr =>
    intro i hi j hj ne v eq
    rw [← ht.1, DepthTree.leaves, Finset.mem_union] at hi hj
    have lt : lower < h := ht.2.1.1
    rcases hi with hi | hi <;> rcases hj with hj | hj
    · exact lt.trans (hl ht.children.1 i hi j hj ne v eq)
    · exact (ht.cross i hi j hj v eq).symm ▸ lt
    · exact (ht.cross_rev j hj i hi v eq).symm ▸ lt
    · exact lt.trans (hr ht.children.2 i hi j hj ne v eq)

lemma Realizes.join (hl : Realizes l.leaves h tip obs l) (hr : Realizes r.leaves h tip obs r)
    (lt : lower < h) (hd : Disjoint l.leaves r.leaves)
    (cross : ∀ i ∈ l.leaves, ∀ j ∈ r.leaves, ∀ v,
      obs i j = some v ∨ obs j i = some v → v = h) :
    Realizes (l.leaves ∪ r.leaves) lower tip obs (.fork h l r) := by
  refine ⟨rfl, ⟨lt,hd,hl.2.1,hr.2.1⟩, ?_, ?_⟩
  · intro i hi
    rcases Finset.mem_union.mp hi with hi | hi
    · simp [DepthTree.leafHeight, hl.2.2.1 i hi]
    · simp [DepthTree.leafHeight, absent (Finset.disjoint_right.mp hd hi), hr.2.2.1 i hi]
  · intro i hi j hj ne v eq
    rcases Finset.mem_union.mp hi with hi | hi <;> rcases Finset.mem_union.mp hj with hj | hj
    · simpa [DepthTree.lcaHeight, hi, hj] using hl.2.2.2 i hi j hj ne v eq
    · simp [DepthTree.lcaHeight, hi, hj, Finset.disjoint_right.mp hd hj,
        cross i hi j hj v (.inl eq)]
    · simp [DepthTree.lcaHeight, hi, hj, Finset.disjoint_right.mp hd hi,
        Finset.disjoint_left.mp hd hj, cross j hj i hi v (.inr eq)]
    · simpa [DepthTree.lcaHeight, hi, hj, Finset.disjoint_right.mp hd hi] using
        hr.2.2.2 i hi j hj ne v eq

end FragmentRefinement
