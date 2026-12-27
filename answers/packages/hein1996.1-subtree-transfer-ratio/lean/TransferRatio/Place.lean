module
public import TransferRatio.Relocate
@[expose] public noncomputable section
namespace TransferRatio
open Finset
open scoped Classical
variable {n x y : ℕ} {t u : Tree} {p q : Forest} {a b c v w : Block}


variable {s : Tree}

structure Placement (n : ℕ) (t u : Tree) (p : Forest) (b c : Block) (s : Tree) : Prop where
  made : ∃ w, Replant n t b w s
  agree : (s.mark n).restriction (b ∪ c) = (u.mark n).restriction (b ∪ c)
  sep : ∀ a ∈ p, b ≠ a → c ≠ a → Apart (s.mark n) (b ∪ c) a

theorem add_mark (i : b ∈ t.clusters) (x : ℕ) : b ∈ (t.mark x).clusters :=
  marker_clusters.mpr (.inr (.inl i))

theorem elabels (h : t.onTaxa n) (g : s.onTaxa n) : (t.mark n).labels = (s.mark n).labels := by
  simp [h.2,g.2]

theorem place_marker (ht : t.onTaxa n) (hu : u.onTaxa n)
    (h : IsAF (t.mark n) (u.mark n) p)
    (marker : ({n} : Block) ∈ p) (i : b ∈ p) (m : b ∈ t.clusters) (d : b ≠ t.labels) :
    ∃ s, Placement n t u p b {n} s := by
  have a := below m
  have y : (t.labels \ b).Nonempty :=
    sdiff_nonempty.mpr (fun j => d (Subset.antisymm a j))
  obtain ⟨s,w,r,v⟩ := relocated ht m d _ y (Subset.refl _)
  have e := ht.2.trans hu.2.symm
  have g := ht.2.trans r.tax.2.symm
  refine ⟨_,⟨_,r⟩,?_,?_⟩
  · rw [union_comm,singleton_union,agree_new r.tax.fresh (g.symm.trans e) (below r.child)]
    exact r.inside.symm.trans (marked_off ht hu m e h i)
  intro c k j z
  have o : n ∉ c := disjoint_left.mp (h.2.2.2 _ marker _ k z).1 (mem_singleton_self _)
  have s1 : c ⊆ t.labels \ b := by
    intro x l
    obtain ⟨v,k⟩ := mem_sdiff.mp (outside_sub h i k j l)
    rw [mark_labels,mem_insert] at v
    exact mem_sdiff.mpr ⟨v.resolve_left (fun y => o (y ▸ l)),k⟩
  have n1 : n ∉ w := fun l => r.tax.fresh (below r.host l)
  exact (apart_of_cut (add_mark r.host n) (s1.trans v.2.1)
    (disjoint_union_right.mpr ⟨r.dis.symm,disjoint_singleton_right.mpr n1⟩)).symm

theorem place (ht : t.onTaxa n) (hu : u.onTaxa n) (h : IsAF (t.mark n) (u.mark n) p)
    (i : b ∈ p) (m : b ∈ t.clusters) (d : b ≠ t.labels)
    (j : c ∈ p) (ne : b ≠ c) (l : b ∈ (u.mark n).restriction (b ∪ c)) :
    ∃ s, Placement n t u p b c s := by
  by_cases marker : c = {n}
  · rw [marker];exact place_marker ht hu h (marker ▸ j) i m d
  have no : n ∉ b := fun l => ht.fresh (below m l)
  have g := (h.2.2.2 _ i _ j ne).1
  obtain ⟨z,k⟩ := joint_exists hu.marked l (h.symm.sub i) (h.symm.sub j) (h.ok j) g
  have zn := trace_nonempty k.right
  have f := joint_fresh k hu no marker (h.symm.sub j)
  have y : z ⊆ t.labels \ b := by
    intro x l
    obtain ⟨v,q⟩ := mem_sdiff.mp (outside_sub h i j ne (k.sub l))
    rw [mark_labels,mem_insert] at v
    exact mem_sdiff.mpr ⟨v.resolve_left (fun e => f (e ▸ l)),q⟩
  obtain ⟨s,w,r,v⟩ := relocated ht m d _ zn y
  have q := v.mark zn f
  have e := r.keep ht h i j ne
  have za : z ∈ (s.mark n).restriction c := by
    rw [e]
    have y1 := subtrace (show c ⊆ b ∪ c from subset_union_right) k.right
      (by rw [inter_eq_left.mpr k.sub];exact zn)
    rwa [inter_eq_left.mpr k.sub] at y1
  have a := q.joint za r.tax.marked (add_mark r.child n) (add_mark r.branch n) g r.dis
  refine ⟨s,⟨_,r⟩,a.agree k ((r.left ht).symm.trans (h.2.2.1 _ i).2) e,?_⟩
  intro v1 k1 y1 l1
  have same := elabels ht r.tax
  exact q.preserve zn k.sub r.tax.marked (add_mark r.branch n) r.dis
    (same ▸ h.sub j) (same ▸ h.sub k1) (h.ok k1)
    (h.2.2.2 b i _ k1 y1).1 (r.save ht h i j ne k1 y1 l1)

end TransferRatio
