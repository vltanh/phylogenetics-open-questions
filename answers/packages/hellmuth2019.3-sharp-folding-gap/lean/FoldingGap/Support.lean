module

public import FoldingGap.GeneDefs

@[expose] public section

noncomputable section
namespace FoldingGap
open Finset
open scoped Classical BigOperators

namespace Gene

variable {I S : Type} {T : Gene I S} {i j : I} {a b : S} [Fintype S]

theorem Good.root (ok : T.Good) : T.Mixed T.root := by
  simpa only [Mixed,ok.top,card_univ] using ok.species

theorem Good.subset (ok : T.Good) (e : j ∈ T.branch i) : T.colors j ⊆ T.colors i :=
  fun a h => (ok.support i a).mpr (Or.inr ⟨j,e,h⟩)

theorem Good.up (ok : T.Good) (e : j ∈ T.branch i) (h : T.Mixed j) : T.Mixed i :=
  h.trans (card_le_card (ok.subset e))

theorem Good.single (ok : T.Good) (h : ¬ T.Mixed i) : ∃ a, T.colors i = {a} := by
  have pos := card_pos.mpr (ok.nonempty i)
  unfold Mixed at h
  exact card_eq_one.mp (by omega)

omit [Fintype S] in
theorem single_pure (h : T.colors i = {a}) : ¬ T.Mixed i := by
  simp [Mixed,h]

theorem Good.pure_child (ok : T.Good) (hi : T.colors i = {a}) (e : j ∈ T.branch i) :
    T.colors j = {a} := by
  have sub := ok.subset e
  rw [hi] at sub
  obtain ⟨b,hb⟩ := ok.nonempty j
  rw [mem_singleton.mp (sub hb)] at hb
  exact Subset.antisymm sub (singleton_subset_iff.mpr hb)

theorem Good.child_in (ok : T.Good) {X : Finset S} (h : T.childColor i X) :
    X.Nonempty ∧ X ⊆ T.colors i := by
  rcases h with ⟨a,p,rfl⟩|⟨j,e,rfl⟩
  · exact ⟨singleton_nonempty _,singleton_subset_iff.mpr ((ok.support i _).mpr (.inl p))⟩
  · exact ⟨ok.nonempty j,ok.subset e⟩

theorem Good.at_speciation (ok : T.Good) (well : T.well) (sp : T.spec i) : T.Mixed i := by
  by_contra no
  obtain ⟨s,eq⟩ := ok.single no
  obtain ⟨X,Y,h,g,ne⟩ := well i sp
  have force (Z) (hz : T.childColor i Z) : Z = {s} := by
    obtain ⟨⟨a,p⟩,sub⟩ := ok.child_in hz
    rw [eq] at sub
    rw [mem_singleton.mp (sub p)] at p
    exact Subset.antisymm sub (singleton_subset_iff.mpr p)
  exact ne ((force _ h).trans (force _ g).symm)

theorem Good.unique (ok : T.Good) {p q : I}
    (e : i ∈ T.branch p) (f : i ∈ T.branch q) : p = q :=
  (ok.parent i (fun a => ok.noParent p (a ▸ e))).unique e f

variable [Fintype I]

omit [Fintype S] in
theorem tick_le (T : Gene I S) (i : I) : T.tick i ≤ T.tickBound :=
  le_sup (f := T.tick) (mem_univ i)

theorem child_drop (ok : T.Good) (e : j ∈ T.branch i) :
    T.tickBound - T.tick j < T.tickBound - T.tick i := by
  have := tick_le T j
  have := ok.increasing i j e
  omega

omit [Fintype I] in
theorem Good.occurs [Fintype I] {i : I} (ok : T.Good) (ha : a ∈ T.colors i) :
    ∃ j, Relation.ReflTransGen T.step i j ∧ a ∈ T.buds j := by
  rcases (ok.support i a).mp ha with p|⟨j,e,h⟩
  · exact ⟨i,.refl,p⟩
  obtain ⟨k,path,hk⟩ := ok.occurs h
  exact ⟨k,path.head e,hk⟩
termination_by T.tickBound - T.tick i
decreasing_by exact child_drop ok e

theorem Good.colors_iff (ok : T.Good) :
    a ∈ T.colors i ↔ ∃ j, Relation.ReflTransGen T.step i j ∧ a ∈ T.buds j := by
  refine ⟨ok.occurs,?_⟩
  rintro ⟨j,path,p⟩
  have sub : T.colors j ⊆ T.colors i := by
    clear p
    induction path with
    | refl => exact Subset.refl _
    | tail _ e ih => exact (ok.subset e).trans ih
  exact sub ((ok.support j _).mpr (.inl p))

omit [Fintype I] in
theorem Good.desc_site [Fintype I] (ok : T.Good) {i : I} (live : T.Mixed i) (ha : a ∈ T.colors i) :
    ∃ j : T.Core, T.port j a ∧ Relation.ReflTransGen T.step i j.val := by
  rcases (ok.support i a).mp ha with h|⟨j,e,h⟩
  · exact ⟨⟨i,live⟩,.inl h,.refl⟩
  by_cases m : T.Mixed j
  · obtain ⟨k,u,v⟩ := ok.desc_site m h
    exact ⟨k,u,v.head e⟩
  obtain ⟨s,p⟩ := ok.single m
  rw [p,mem_singleton] at h
  subst s
  exact ⟨⟨i,live⟩,.inr ⟨j,e,p⟩,.refl⟩
termination_by T.tickBound - T.tick i
decreasing_by exact child_drop ok e

theorem Good.positive (ok : T.Good) (a : S) : 1 ≤ T.d a := by
  obtain ⟨j,p,_⟩ := ok.desc_site ok.root (show a ∈ T.colors T.root by rw [ok.top]; simp)
  exact card_pos.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,p⟩⟩

end Gene

end FoldingGap
