module

public import Bicomb.ShapeQuartet

@[expose] public noncomputable section

namespace Bicomb
open scoped Classical

namespace Shape

private theorem fork_image (x y : Labels) (a b : Hierarchy) (σ : Equiv.Perm ℕ) :
    (fork x y a b).image (Finset.image σ) =
      fork (x.image σ) (y.image σ) (a.image (Finset.image σ)) (b.image (Finset.image σ)) := by
  simp only [fork, Finset.image_insert, Finset.image_union]

private theorem quartet_image (σ : Equiv.Perm ℕ) (i j k l : ℕ) :
    (quartet i j k l).image (Finset.image σ) = quartet (σ i) (σ j) (σ k) (σ l) := by
  simp only [quartet, fork_image, cherry, Finset.image_insert, Finset.image_singleton]

theorem lift_giraffe {x y : Labels} {a b : Hierarchy}
    (ha : Binary x a) (hb : Binary y b) (hd : Disjoint x y) (hq : HasQuartet x a) :
    ∃ σ : Equiv.Perm ℕ, fiveLabels.image σ ⊆ x ∪ y ∧
      restrictTree (fork x y a b) (fiveLabels.image σ) = giraffe.image (Finset.image σ) := by
  obtain ⟨i, j, k, l, hn, hs, he⟩ := hq
  obtain ⟨m, hm⟩ := tips hb
  have hv : [i,j,k,l,m].Nodup := by
    apply List.Nodup.append (l₁ := [i,j,k,l]) (l₂ := [m]) hn (by simp)
    rw [List.disjoint_left]
    intro z hz hm'
    have hz' : z ∈ ({i,j} ∪ {k,l} : Labels) := by
      simpa only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, or_assoc,
        List.mem_cons, List.not_mem_nil, or_false] using hz
    have hin : z ∈ y := (List.mem_singleton.mp hm').symm ▸ hm
    exact Finset.disjoint_left.mp hd (hs hz') hin
  obtain ⟨σ, hσ⟩ := Represents.map_lists (u := [0,1,2,3,4]) (by decide) hv rfl
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hσ
  obtain ⟨h₀, h₁, h₂, h₃, h₄⟩ := hσ
  have hs₁ : fiveLabels.image σ = ({i,j} ∪ {k,l}) ∪ {m} := by
    rw [show fiveLabels = ({0,1} ∪ {2,3}) ∪ {4} by decide]
    simp only [Finset.image_union, Finset.image_insert, Finset.image_singleton, h₀, h₁, h₂, h₃, h₄]
  have hs₂ : giraffe.image (Finset.image σ) =
      fork ({i,j} ∪ {k,l}) {m} (quartet i j k l) {{m}} := by
    rw [show giraffe = fork ({0,1} ∪ {2,3}) {4} (quartet 0 1 2 3) {{4}} by decide]
    simp only [fork_image, quartet_image, Finset.image_union, Finset.image_insert,
      Finset.image_singleton, h₀, h₁, h₂, h₃, h₄]
  have ht : ({m} : Labels) ⊆ y := Finset.singleton_subset_iff.mpr hm
  refine ⟨σ, ?_⟩
  rw [hs₁, hs₂, restrict_fork ha hb hd hs ht (by simp), he, restrict_tip hb hm]
  exact ⟨Finset.union_subset_union hs ht, rfl⟩

end Shape

/-- The five-leaf obstruction arises by adjoining a tip to a balanced quartet in a root child. -/
theorem bicomb_or_giraffe {x : Labels} {h : Hierarchy} (hb : Binary x h) :
    (∃ w ∈ histories x, tree w = h) ∨
    (∃ σ : Equiv.Perm ℕ, fiveLabels.image σ ⊆ x ∧
      restrictTree h (fiveLabels.image σ) = giraffe.image (Finset.image σ)) := by
  rw [history_iff_represents]
  cases hb with
  | leaf i =>
    left
    exact ⟨[i], [], by simp, by simp, by simp, by simp, by simp [arms, fork, comb]⟩
  | node ha hb hd =>
    rcases Shape.comb_or_quartet ha with hs | hq
    · rcases Shape.comb_or_quartet hb with ht | hq
      · obtain ⟨l, r, hr, _⟩ := Shape.join_single hs ht hd
        exact .inl ⟨l, r, hr⟩
      · right
        rw [Finset.union_comm, Shape.fork_comm]
        exact Shape.lift_giraffe hb ha hd.symm hq
    · exact .inr (Shape.lift_giraffe ha hb hd hq)

theorem giraffe_not_bicomb : ¬ ∃ w ∈ histories fiveLabels, tree w = giraffe := by
  rw [history_iff_represents]
  rintro ⟨l, r, hr⟩
  have hb : ¬ branching fiveLabels giraffe := by unfold branching; decide
  obtain ⟨u, hu⟩ := hr.single_arm (by decide) hb
  have ht : tree (markedWord u []) = giraffe := (tree_markedWord _ _).trans hu.2.2.2.2
  have hw {s : Labels} (hs : s ∈ giraffe) (hc : s.card = 2) : (u.take 2).toFinset = s := by
    have hne : s ≠ u.toFinset ∪ [].toFinset := by
      rw [hu.2.2.2.1]
      exact fun h => (by rw [h] at hc; exact absurd hc (by decide))
    rw [← ht, clade_at_ends _ _ _ (by omega) hne hu.1 hu.2.1, hc] at hs
    exact (hs.resolve_right (by simp)).2
  have h₁ := hw (s := {0,1}) (by decide) (by decide)
  have h₂ := hw (s := {2,3}) (by decide) (by decide)
  exact absurd (h₁.symm.trans h₂) (by decide)

end Bicomb
