module
public import TransferRatio.Moves
@[expose] public noncomputable section
namespace TransferRatio
open Finset
open scoped Classical
variable {n x y : ℕ} {t u : Tree} {p q : Forest} {a b c v w : Block}


theorem IsAF.cover (h : IsAF t u p) (i : x ∈ t.labels) : ∃ a ∈ p, x ∈ a := by
  rw [← h.2.1] at i
  exact mem_biUnion.mp i

theorem IsAF.avoid (h : IsAF t u p) (i : a ∈ p) (j : b ∈ p) (m : a ≠ b)
    (l : Top t a v) (r : Top t b w) (k : v ⊆ w) : Disjoint v b :=
  l.avoid (h.ok i) (h.2.2.2 _ i _ j m).2.1 r k

theorem IsAF.pick (e : t.leaves.Nodup) (h : IsAF t u p)
    (j : ∃ b ∈ p, n ∉ b) :
    ∃ b ∈ p, ∃ v, Top t b v ∧ n ∉ b ∧ ∀ c ∈ p, n ∉ c → ∀ w, Top t c w → v.card ≤ w.card := by
  let s := t.clusters.filter fun v => ∃ b ∈ p, Top t b v ∧ n ∉ b
  have z : s.Nonempty := by
    obtain ⟨b,i,l⟩ := j
    obtain ⟨v,m⟩ := get_top e (h.ok i) (h.sub i)
    exact ⟨v,mem_filter.mpr ⟨m.1,_,i,m,l⟩⟩
  obtain ⟨v,i,l⟩ := exists_min_image s card z
  obtain ⟨b,o,g,k⟩ := (mem_filter.mp i).2
  exact ⟨_,o,_,g,k,fun c a r w m => l _ (mem_filter.mpr ⟨m.1,_,a,m,r⟩)⟩

theorem below_mark (f : n ∉ b) (h : Top (t.mark n) b v) :
    v ⊆ t.labels := by
  apply h.2.2 t.labels (marker_clusters.mpr (.inr (.inl (at_root _))))
  intro x i
  have k := below h.1 (h.2.1 i)
  rw [mark_labels,mem_insert] at k
  exact k.resolve_left (fun e => f (e ▸ i))

theorem small_pendant (ht : t.onTaxa n) (h : IsAF (t.mark n) u p)
    (j : ∃ b ∈ p, n ∉ b) :
    ∃ b ∈ p, b ∈ t.clusters := by
  obtain ⟨b,i,v,l,f,y⟩ := h.pick ht.marked j
  have g := below_mark f l
  have no : n ∉ v := fun m => ht.fresh (g m)
  have e : v = b := by
    refine Subset.antisymm ?_ l.2.1
    intro x k
    obtain ⟨c,r,s⟩ := h.cover (below l.1 k)
    by_cases m : b = c
    · exact m.symm ▸ s
    obtain ⟨w,z⟩ := get_top ht.marked (h.ok r) (h.sub r)
    have q : ¬v ⊆ w := fun a => disjoint_left.mp (h.avoid i r m l z a) k s
    rcases nested ht.marked l.1 z.1 with a|a|a
    · exact (q a).elim
    · have c0 : n ∉ c := fun x => no (a (z.2.1 x))
      exact (q (eq_of_subset_of_card_le a (y c r c0 w z)).symm.subset).elim
    exact (disjoint_left.mp a k (z.2.1 s)).elim
  refine ⟨b,i,?_⟩
  rw [← e]
  rcases marker_clusters.mp l.1 with z|z|z
  · simp [z] at no
  · exact z
  simp [z] at no

theorem marked_off (ht : t.onTaxa n) (hu : u.onTaxa n) (i : b ∈ t.clusters)
    (d : t.labels = u.labels) (h : IsAF (t.mark n) (u.mark n) p) (j : b ∈ p) :
    t.restriction b = u.restriction b := by
  have m := (h.2.2.1 b j).2
  rwa [restrict_old ht.fresh (below i),restrict_old hu.fresh (d ▸ below i)] at m

theorem pendant_or_equal (ht : t.onTaxa n) (hu : u.onTaxa n)
    (h : IsAF (t.mark n) (u.mark n) p) :
    t.clusters = u.clusters ∨ ∃ b ∈ p, b ∈ t.clusters ∧ b ≠ t.labels := by
  have d := ht.2.trans hu.2.symm
  by_cases j : ∃ b ∈ p, n ∉ b
  · obtain ⟨b,i,m⟩ := small_pendant ht h j
    by_cases s : b = t.labels
    · left
      have z := marked_off ht hu m d h i
      rw [s,restrict_self,d,restrict_self] at z
      exact z
    exact .inr ⟨b,i,m,s⟩
  push Not at j
  obtain ⟨b,i⟩ := h.ne
  have e : b = (t.mark n).labels := by
    refine Subset.antisymm (h.sub i) ?_
    intro x l
    obtain ⟨c,k,a⟩ := h.cover l
    by_cases z : b = c
    · exact z.symm ▸ a
    exact (disjoint_left.mp (h.2.2.2 _ i _ k z).1 (j b i) (j c k)).elim
  have y := (h.2.2.1 b i).2
  rw [e,mark_labels,agree_new ht.fresh d (Subset.refl _),restrict_self,d,restrict_self] at y
  exact .inl y

end TransferRatio
