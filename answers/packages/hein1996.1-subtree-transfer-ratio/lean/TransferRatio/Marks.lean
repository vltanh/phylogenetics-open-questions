module
public import TransferRatio.Clusters
@[expose] public noncomputable section
namespace TransferRatio
open Finset
open scoped Classical
variable {n x y : ℕ} {t u : Tree} {p q : Forest} {a b c v w : Block}


theorem restriction_mem :
    v ∈ t.restriction b ↔ v ≠ ∅ ∧ ∃ w ∈ t.clusters, w ∩ b = v := by
  simp [Tree.restriction]

theorem restricted_sub (h : v ∈ t.restriction b) : v ⊆ b := by
  obtain ⟨_,w,_,rfl⟩ := restriction_mem.mp h
  exact inter_subset_right

theorem restrict_old (f : n ∉ t.labels) (h : b ⊆ t.labels) :
    (t.mark n).restriction b = t.restriction b := by
  ext v
  rw [restriction_mem,restriction_mem,and_congr_right_iff]
  intro ne
  constructor
  · rintro ⟨w,i,rfl⟩
    rcases marker_clusters.mp i with rfl|i|rfl
    · exact ⟨_,at_root t,by rw [inter_eq_right.mpr h,inter_eq_right.mpr
        (h.trans (subset_insert n _))]⟩
    · exact ⟨w,i,rfl⟩
    exfalso
    exact ne (disjoint_iff_inter_eq_empty.mp (disjoint_singleton_left.mpr (fun i => f (h i))))
  rintro ⟨w,i,e⟩
  exact ⟨w,marker_clusters.mpr (.inr (.inl i)),e⟩

theorem restrict_new (f : n ∉ t.labels) (h : b ⊆ t.labels) :
    (t.mark n).restriction (insert n b) =
      insert (insert n b) (insert {n} (t.restriction b)) := by
  have old (w) (i : w ∈ t.clusters) : w ∩ insert n b = w ∩ b := by
    ext z
    have p : n ∉ w := fun e => f (below i e)
    simp only [mem_inter,mem_insert]
    grind
  ext v
  rw [restriction_mem,mem_insert,mem_insert,restriction_mem]
  constructor
  · rintro ⟨ne,w,i,rfl⟩
    rcases marker_clusters.mp i with rfl|i|rfl
    · exact .inl (inter_eq_right.mpr (insert_subset_insert n h))
    · exact .inr (.inr ⟨ne,w,i,(old w i).symm⟩)
    exact .inr (.inl (inter_eq_left.mpr (singleton_subset_iff.mpr (mem_insert_self _ _))))
  rintro (rfl|rfl|⟨ne,w,i,rfl⟩)
  · exact ⟨by simp,_,marker_clusters.mpr (.inl rfl),inter_eq_right.mpr (insert_subset_insert n h)⟩
  · exact ⟨by simp,_,marker_clusters.mpr (.inr (.inr rfl)),
      inter_eq_left.mpr (singleton_subset_iff.mpr (mem_insert_self _ _))⟩
  exact ⟨ne,w,marker_clusters.mpr (.inr (.inl i)),old w i⟩

theorem agree_new (f : n ∉ t.labels) (s : t.labels = u.labels) (h : b ⊆ t.labels) :
    (t.mark n).restriction (insert n b) = (u.mark n).restriction (insert n b) ↔
      t.restriction b = u.restriction b := by
  rw [restrict_new f h,restrict_new (s ▸ f) (s ▸ h)]
  refine ⟨fun e => ?_,fun e => by rw [e]⟩
  ext v
  have k := Finset.ext_iff.mp e v
  simp only [mem_insert] at k
  have g : n ∉ b := fun i => f (h i)
  by_cases i : n ∈ v
  · exact iff_of_false (fun j => g (restricted_sub j i)) (fun j => g (restricted_sub j i))
  have a : v ≠ insert n b := fun j => i (j.symm ▸ mem_insert_self _ _)
  have c : v ≠ {n} := fun j => i (j.symm ▸ mem_singleton_self _)
  simpa [a,c] using k

theorem span_old (f : n ∉ t.labels) (h : b ⊆ t.labels) :
    InSpan (t.mark n) b v ↔ InSpan t b v := by
  constructor
  · rintro ⟨i,e,m⟩
    have a := m _ (marker_clusters.mpr (.inr (.inl (at_root t)))) h
    have z : n ∉ v := fun j => f (a j)
    refine ⟨?_,e,fun w j => m w (marker_clusters.mpr (.inr (.inl j)))⟩
    rcases marker_clusters.mp i with rfl|i|rfl
    · simp at z
    · exact i
    simp at z
  rintro ⟨i,e,m⟩
  refine ⟨marker_clusters.mpr (.inr (.inl i)),e,?_⟩
  intro w j k
  rcases marker_clusters.mp j with rfl|j|rfl
  · exact (below i).trans (subset_insert _ _)
  · exact m w j k
  obtain ⟨x,l⟩ := e
  have a := (mem_inter.mp l).2
  have b := mem_singleton.mp (k a)
  exact (f (b ▸ h a)).elim

theorem span_new (f : n ∉ t.labels) (h : b.Nonempty) (g : b ⊆ t.labels)
    (i : v ∈ t.clusters) :
    InSpan (t.mark n) (insert n b) v ↔ (v ∩ b).Nonempty := by
  constructor
  · rintro ⟨_,⟨a,j⟩,_⟩
    obtain ⟨l,r⟩ := mem_inter.mp j
    exact ⟨a,mem_inter.mpr ⟨l,(mem_insert.mp r).resolve_left (fun e => f (e ▸ below i l))⟩⟩
  intro e
  refine ⟨marker_clusters.mpr (.inr (.inl i)),e.mono (inter_subset_inter (Subset.refl _)
    (subset_insert _ _)),?_⟩
  intro w j k
  rcases marker_clusters.mp j with rfl|j|rfl
  · exact (below i).trans (subset_insert _ _)
  · exact (f (below j (k (mem_insert_self _ _)))).elim
  obtain ⟨x,l⟩ := h
  have a := mem_singleton.mp (k (mem_insert_of_mem l))
  exact (f (a ▸ g l)).elim

theorem span_one (h : x ∈ t.labels) : InSpan t {x} v ↔ v = {x} := by
  constructor
  · rintro ⟨_,⟨a,j⟩,m⟩
    obtain ⟨l,i⟩ := mem_inter.mp j
    have r := mem_singleton.mp i
    exact Subset.antisymm (m _ (at_leaf h) (Subset.refl _))
      (singleton_subset_iff.mpr (r ▸ l))
  rintro rfl
  exact ⟨at_leaf h,by simp,fun _ _ y => y⟩

end TransferRatio
