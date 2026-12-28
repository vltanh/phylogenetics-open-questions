module
public import TransferRatio.Paint
@[expose] public noncomputable section
namespace TransferRatio
open Finset
open scoped Classical
variable {n x y : ℕ} {t u : Tree} {p q : Forest} {a b c v w : Block}


variable {s l r : Tree} {f : ℕ → Block}

def OpenView (t : Tree) (p : Forest) (s : Tree) (b : Block) :=
  (s.labels ∩ b).Nonempty ∧
    ∀ c ∈ p, c ≠ b → ∀ v ∈ s.clusters, InSpan t c v → ¬ b ⊆ v

theorem owner_view (h : t.leaves.Nodup) (z : Within s t)
    (g : IsAF t u p) (i : b ∈ p) (j : c ∈ p)
    (k : InSpan t c s.labels) : OpenView t p s b ↔ b = c := by
  constructor
  · rintro ⟨e,l⟩
    rcases span_or_cover h z.here e with m|m
    · exact common_color g j i k m
    by_contra o
    exact l c j (Ne.symm o) _ (at_root _) k m
  rintro rfl
  refine ⟨k.2.1,?_⟩
  intro c y o v m l r
  have eq := Subset.antisymm (below m) (k.2.2 v (z.inc m) r)
  exact o (common_color g i y k (eq ▸ l))

theorem child_view (z : Within (.fork l r) t)
    (m : ∀ c ∈ p, ¬InSpan t c (l.labels ∪ r.labels)) (_i : b ∈ p) :
    OpenView t p l b → OpenView t p (.fork l r) b := by
  rintro ⟨j,k⟩
  refine ⟨j.mono (inter_subset_inter (by rw [fork_labels];exact subset_union_left) (Subset.refl _)),?_⟩
  intro c q y v a w o
  rw [Tree.clusters,mem_insert,mem_union] at a
  rcases a with a|a|a
  · exact m c q (a ▸ w)
  · exact k c q y v a w o
  obtain ⟨x,f⟩ := j
  obtain ⟨f1,f2⟩ := mem_inter.mp f
  exact disjoint_left.mp (split_tree z.ok).2.2 f1 (below a (o f2))

theorem view_swap : OpenView t p (.fork l r) b ↔ OpenView t p (.fork r l) b := by
  unfold OpenView
  rw [fork_labels,fork_labels,union_comm,fork_comm]

theorem children_view (z : Within (.fork l r) t)
    (m : ∀ c ∈ p, ¬InSpan t c (l.labels ∪ r.labels)) (i : b ∈ p) :
    OpenView t p (.fork l r) b ↔ OpenView t p l b ∨ OpenView t p r b := by
  constructor
  · rintro ⟨j,k⟩
    rw [fork_labels,union_inter_distrib_right] at j
    obtain ⟨x,f⟩ := j
    rcases mem_union.mp f with w|w
    · exact .inl ⟨⟨x,w⟩,fun _ a b _ v =>
        k _ a b _ (mem_insert_of_mem (mem_union.mpr (.inl v)))⟩
    exact .inr ⟨⟨x,w⟩,fun _ a b _ v =>
      k _ a b _ (mem_insert_of_mem (mem_union.mpr (.inr v)))⟩
  rintro (a|a)
  · exact child_view z m i a
  exact view_swap.mpr (child_view z.flip (by rwa [union_comm]) i a)

theorem combine_view (l r : Tree) (f : ℕ → Block) :
    (scan f (.fork l r)).visible = match (scan f (.fork l r)).paint with
      | none => (scan f l).visible ∪ (scan f r).visible
      | some (c,_) => {c} := by rw [scan];rfl

theorem scan_correct (h : t.leaves.Nodup) (g : IsAF t u p) (m : Indexes t p f)
    (z : Within s t) (i : b ∈ p) : b ∈ (scan f s).visible ↔ OpenView t p s b := by
  induction s with
  | leaf x =>
    have a := (paints h g m z (f x) 1).mp rfl
    rw [owner_view h z g i a.1 a.2.1,scan]
    exact mem_singleton
  | fork l r a b1 =>
    rw [combine_view]
    cases q : (scan f (.fork l r)).paint with
    | none =>
      have d (c) (j : c ∈ p) : ¬InSpan t c (l.labels ∪ r.labels) := by
        rw [← fork_labels]
        intro y
        have e := (paints h g m z c _).mpr ⟨j,y,rfl⟩
        rw [q] at e
        contradiction
      rw [children_view z d i,← a z.child,← b1 z.flip.child]
      exact mem_union
    | some v =>
      obtain ⟨c,n⟩ := v
      have y := (paints h g m z c n).mp q
      rw [owner_view h z g i y.1 y.2.1]
      exact mem_singleton

theorem scan_visible (h : t.leaves.Nodup) (g : IsAF t u p) (m : Indexes t p f)
    (i : b ∈ p) : b ∈ (scan f t).visible ↔ Visible t p b := by
  rw [scan_correct h g m ⟨h,Subset.refl _,fun _ j _ => j⟩ i]
  constructor
  · exact fun z _ j a _ l => z.2 _ j a _ l.1 l
  intro z
  exact ⟨by rw [inter_eq_right.mpr (g.sub i)];exact g.ok i,fun _ j a _ _ => z _ j a _⟩

theorem receivers (n : ℕ) (t u : Tree) (ht : t.onTaxa n) (hu : u.onTaxa n)
    (p : Forest) (hp : IsAF t u p) (f : ℕ → Block) (m : Indexes t p f) (b : Block) (hb : b ∈ p) :
    b ∈ (scan f t).visible ∩ (scan f u).visible ↔
      IsAF (t.mark n) (u.mark n) (attach p b n) := by
  have e : Indexes u p f := by unfold Indexes;rw [← hp.1];exact m
  rw [mem_inter,scan_visible ht.1 hp m hb,scan_visible hu.1 hp.symm e hb,attach_iff n t u ht hu p hp b hb]

end TransferRatio
