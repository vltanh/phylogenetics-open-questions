module
public import TransferRatio.Split
@[expose] public noncomputable section
namespace TransferRatio
open Finset
open scoped Classical
variable {n x y : ℕ} {t u : Tree} {p q : Forest} {a b c v w : Block}


variable {s : Tree}

theorem Tree.onTaxa.marked (h : t.onTaxa n) : (t.mark n).leaves.Nodup := by
  rw [Tree.mark,Tree.leaves,Tree.leaves,List.nodup_append]
  refine ⟨h.1,by simp,?_⟩
  intro x i y j z
  have a := List.mem_singleton.mp j
  exact h.fresh (List.mem_toFinset.mpr ((z.trans a) ▸ i))

theorem IsAF.pass (g : IsAF s t p) (h : t.leaves.Nodup) (e : t.labels = u.labels)
    (i : v ∈ u.clusters) (l : t.restriction v = u.restriction v)
    (r : t.restriction (t.labels \ v) = u.restriction (t.labels \ v))
    (f : ∀ a ∈ p, Side v a) : IsAF s u p := by
  have sub {a} (j : a ∈ p) (w : Disjoint v a) : a ⊆ t.labels \ v :=
    fun _ y => mem_sdiff.mpr ⟨g.symm.sub j y,disjoint_left.mp w.symm y⟩
  refine ⟨g.1.trans e,g.2.1,?_,?_⟩
  · intro a j
    refine ⟨g.ok j,(g.2.2.1 _ j).2.trans ?_⟩
    exact (f a j).elim (agree_cut l) (fun w => agree_cut r (sub j w))
  intro a j b k y
  obtain ⟨d,m,z⟩ := g.2.2.2 _ j _ k y
  refine ⟨d,m,?_⟩
  have x {c : Block} := Apart.transfer (u := u) (c := c) z h (g.ok j) (g.ok k) (g.symm.sub j) (g.symm.sub k)
  rcases f a j with q|q <;> rcases f b k with w|w
  · exact x l q w
  · exact apart_of_cut i q w
  · exact (apart_of_cut i w q).symm
  exact x r (sub j q) (sub k w)

theorem marked_residual (h : t.onTaxa n) (g : u.onTaxa n)
    (e : t.restriction (t.labels \ b) = u.restriction (u.labels \ b)) (i : n ∉ b) :
    (t.mark n).restriction ((t.mark n).labels \ b) =
    (u.mark n).restriction ((t.mark n).labels \ b) := by
  have q : (t.mark n).labels \ b = insert n (t.labels \ b) := by
    ext x
    simp only [mark_labels,mem_sdiff,mem_insert]
    grind
  have d := h.2.trans g.2.symm
  rw [q,agree_new h.fresh d sdiff_subset]
  rwa [← d] at e

theorem IsAF.move (g : IsAF s (t.mark n) p) (m : Transfer n t u) :
    ∃ q, IsAF s (u.mark n) q ∧ q.card ≤ p.card+1 := by
  obtain ⟨h,k,_,b,i,j,_,l,r⟩ := m
  have e := h.2.trans k.2.symm
  have left : (t.mark n).restriction b = (u.mark n).restriction b := by
    rw [restrict_old h.fresh (below i),restrict_old k.fresh (below j),l]
  obtain ⟨q,w,y,z⟩ := g.single_cut h.marked (marker_clusters.mpr (.inr (.inl i)))
  exact ⟨_,w.pass h.marked (by simp [e]) (marker_clusters.mpr (.inr (.inl j))) left
    (marked_residual h k r (fun x => h.fresh (below i x))) z,y⟩

theorem Tree.agree_root (e : t.labels = u.labels) (m : t.clusters = u.clusters) :
    IsAF t u {t.labels} := by
  refine ⟨e,by simp,?_,?_⟩
  · intro a i
    rw [mem_singleton.mp i]
    exact ⟨t.nonempty,by unfold Tree.restriction;rw [m]⟩
  intro a i b j ne
  exact (ne ((mem_singleton.mp i).trans (mem_singleton.mp j).symm)).elim

theorem Steps.forest (p : Steps n t u x) :
    ∃ q, IsAF (t.mark n) (u.mark n) q ∧ q.card ≤ x+1 := by
  induction p with
  | @zero u h g e =>
    have s := h.2.trans g.2.symm
    have k : ∀ a, a ∈ (Tree.mark t n).clusters ↔ a ∈ (Tree.mark u n).clusters := by
      intro a
      rw [marker_clusters,marker_clusters,s,e]
    exact ⟨_,Tree.agree_root (by simp [s]) (Finset.ext k),by simp⟩
  | succ _ m ih =>
    obtain ⟨q,i,j⟩ := ih
    obtain ⟨r,w,z⟩ := i.move m
    exact ⟨_,w,by omega⟩

theorem from_steps (p : Steps n t u x) : optimum (t.mark n) (u.mark n) ≤ x := by
  obtain ⟨q,h,k⟩ := p.forest
  have y := h.lower
  omega

end TransferRatio
