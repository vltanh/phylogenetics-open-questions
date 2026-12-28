module
public import CherryDeficit.Rows
@[expose] public noncomputable section
namespace CherryDeficit
open List CherryDeficit.Tree

variable {o : List ℕ} {t a b : Tree} {v u : ℕ}

theorem fork_lt (m : labels (fork a b) ⊆ o) (n : (labels (fork a b)).Nodup) :
    o.idxOf (anchor o a) < o.idxOf (anchor o b) ∨ o.idxOf (anchor o b) < o.idxOf (anchor o a) := by
  have x := anchor_mem o a
  have y := anchor_mem o b
  apply lt_or_gt_of_ne
  exact fun h => (nodup_append.mp n).2.2 _ x _ y
    ((idxOf_inj (m (mem_append_left _ x))).mp h)

theorem min_leaf (o : List ℕ) (t : Tree) (m : v ∈ labels t) :
    o.idxOf (anchor o t) ≤ o.idxOf v := by
  induction t with
  | leaf x => simp [labels] at m; simp [m]
  | fork a b ia ib =>
    rw [anchor]
    rcases mem_append.mp m with h|h
    · have := ia h
      by_cases e : o.idxOf (anchor o a) ≤ o.idxOf (anchor o b) <;> simp [e] <;> omega
    have := ib h
    by_cases e : o.idxOf (anchor o a) ≤ o.idxOf (anchor o b) <;> simp [e] <;> omega

theorem labels_targets (o : List ℕ) (t : Tree) (m : labels t ⊆ o) :
    (anchor o t :: (forkLabels o t).map Prod.snd).Perm (labels t) := by
  induction t with
  | leaf => exact Perm.refl _
  | fork a b ia ib =>
    have ma : labels a ⊆ o := fun _ h => m (mem_append_left _ h)
    have mb : labels b ⊆ o := fun _ h => m (mem_append_right _ h)
    have h := (ia ma).append (ib mb)
    simp only [labels,forkLabels,map_cons,map_append,anchor]
    rcases lt_trichotomy (o.idxOf (anchor o a)) (o.idxOf (anchor o b)) with p|p|p
    · rw [ite_eq_left p.le,ite_eq_left p]
      exact (Perm.cons _ perm_middle.symm).trans h
    · rw [ite_eq_left p.le,ite_eq_right p.not_lt]
      have z : anchor o a = anchor o b := (idxOf_inj (ma (anchor_mem o a))).mp p
      rw [z] at h ⊢
      exact (Perm.cons _ perm_middle.symm).trans h
    rw [ite_eq_right p.not_ge,ite_eq_right p.not_gt]
    exact (Perm.swap ..).trans ((Perm.cons _ perm_middle.symm).trans h)

theorem row_nodup (m : labels t ⊆ o) (n : (labels t).Nodup) (u) : (row o t u).Nodup := by
  have h := ((labels_targets o t m).nodup_iff.mpr n).of_cons
  exact h.sublist (Sublist.map Prod.snd filter_sublist)

theorem row_target (h : v ∈ row o t u) : (u,v) ∈ forkLabels o t := by
  obtain ⟨⟨x,y⟩,p,rfl⟩ := mem_map.mp h
  have z : x = u := eq_of_beq (mem_filter.mp p).2
  subst u
  exact (mem_filter.mp p).1

theorem map_unique {α β : Type} {x y : α} {f : α → β} {l : List α}
    (h : (l.map f).Nodup) (a : x ∈ l) (b : y ∈ l) (e : f x = f y) : x = y := by
  induction l with
  | nil => simp at a
  | cons v l ih =>
    obtain ⟨no,h'⟩ := nodup_cons.mp h
    rcases mem_cons.mp a with rfl|ax <;> rcases mem_cons.mp b with rfl|byy
    · rfl
    · exact (no (mem_map.mpr ⟨_,byy,e.symm⟩)).elim
    · exact (no (mem_map.mpr ⟨_,ax,e⟩)).elim
    exact ih h' ax byy

theorem target_unique (m : labels t ⊆ o) (n : (labels t).Nodup)
    {w} (a : v ∈ row o t u) (b : v ∈ row o t w) : u = w := by
  have h := ((labels_targets o t m).nodup_iff.mpr n).of_cons
  have eq : (u,v) = (w,v) := by
    exact map_unique h (row_target a) (row_target b) rfl
  exact (Prod.mk.inj eq).1

end CherryDeficit
