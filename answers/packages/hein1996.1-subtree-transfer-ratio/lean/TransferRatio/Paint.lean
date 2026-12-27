module
public import TransferRatio.View
@[expose] public noncomputable section
namespace TransferRatio
open Finset
open scoped Classical
variable {n x y : ℕ} {t u : Tree} {p q : Forest} {a b c v w : Block}


variable {s l r : Tree} {f : ℕ → Block}

theorem common_color (g : IsAF t u p) (j : b ∈ p) (i : a ∈ p)
    (m : InSpan t b v) (k : InSpan t a v) : a = b := by
  by_contra z
  exact (g.2.2.2 a i b j z).2.1 v k m

theorem one_signal (h : t.leaves.Nodup) (z : Within (.fork l r) t) (g : IsAF t u p)
    (j : b ∈ p) (i : InSpan t b (l.labels ∪ r.labels))
    {w : Signal} (e : Reports p l.labels (OpenAt l.labels) w) :
    (w = none ∧ l.labels ∩ b = ∅) ∨
      (w = some (b,(l.labels ∩ b).card) ∧ (l.labels ∩ b).Nonempty) := by
  by_cases k : (l.labels ∩ b).Nonempty
  · exact .inr ⟨(e _ _).mpr ⟨j,open_left z i k,rfl⟩,k⟩
  left
  refine ⟨?_,not_nonempty_iff_eq_empty.mp k⟩
  cases w with
  | none => rfl
  | some x =>
    obtain ⟨a,m⟩ := x
    obtain ⟨u,o,_⟩ := (e a m).mp rfl
    have d := common_color g j u i (crosses_child h z o)
    exact (k (d ▸ o.1)).elim

theorem fork_reports (h : t.leaves.Nodup) (z : Within (.fork l r) t) (g : IsAF t u p)
    {v w : Signal} (a : Reports p l.labels (OpenAt l.labels) v)
    (d : Reports p r.labels (OpenAt r.labels) w) :
    Reports p (l.labels ∪ r.labels) (fun b => InSpan t b (l.labels ∪ r.labels)) (combine v w) := by
  have sound (b) (j : b ∈ p) (i : InSpan t b (l.labels ∪ r.labels)) :
      combine v w = some (b,((l.labels ∪ r.labels) ∩ b).card) := by
    have x := one_signal h z g j i a
    have y := one_signal h z.flip g j (by rwa [union_comm]) d
    have e := i.2.1
    rw [union_inter_distrib_right] at e ⊢
    rw [card_union_of_disjoint ((split_tree z.ok).2.2.mono inter_subset_left inter_subset_left)]
    rcases x with ⟨x,m⟩|⟨x,m⟩ <;> rcases y with ⟨y,n⟩|⟨y,n⟩
    · simp [m,n] at e
    · simp [x,y,combine,m]
    · simp [x,y,combine,n]
    simp [x,y,combine]
  intro b n
  constructor
  · intro e
    have ex : ∃ c ∈ p, InSpan t c (l.labels ∪ r.labels) := by
      cases v with
      | some q =>
        obtain ⟨c,k⟩ := q
        have x := (a _ _).mp rfl
        exact ⟨_,x.1,(parent_span h z).mpr (.inl x.2.1)⟩
      | none =>
        rw [combine] at e
        have x := (d _ _).mp e
        exact ⟨_,x.1,(parent_span h z).mpr (.inr x.2.1)⟩
    obtain ⟨c,j,i⟩ := ex
    rw [sound c j i] at e
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj e)
    exact ⟨j,i,rfl⟩
  rintro ⟨j,i,rfl⟩
  exact sound b j i

theorem paints (h : t.leaves.Nodup) (g : IsAF t u p) (m : Indexes t p f) (z : Within s t) :
    Reports p s.labels (fun b => InSpan t b s.labels) (scan f s).paint := by
  induction s with
  | leaf x =>
    have a := z.here
    rw [leaf_labels] at a
    have l := m x (below a (mem_singleton_self _))
    have i : InSpan t (f x) {x} :=
      ⟨a,⟨x,mem_inter.mpr ⟨mem_singleton_self _,l.2⟩⟩,fun _ _ k => singleton_subset_iff.mpr (k l.2)⟩
    intro b n
    rw [leaf_labels,scan]
    have k : (({x} : Block) ∩ f x).card = 1 := by
      rw [inter_eq_left.mpr (singleton_subset_iff.mpr l.2),card_singleton]
    constructor
    · intro e
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj e)
      exact ⟨l.1,i,k.symm⟩
    rintro ⟨j,v,rfl⟩
    rw [common_color g l.1 j i v,k]
  | fork l r a b =>
    rw [fork_labels]
    exact fork_reports h z g (passed h z.child.here (a z.child))
      (passed h z.flip.child.here (b z.flip.child))

end TransferRatio
