module

public import RestrictedLCA.TemplateDefs
public import RestrictedLCA.Level

@[expose] public noncomputable section

open RestrictedLCA
open scoped Classical

namespace RestrictedLCAProof

variable {X : Type} {C : Set (Set X)} {A B D : Set X}

lemma kernel_nested (h : LevelLaw C) (ha : A ∈ C) (hb : B ∈ C) (ht : Touch A B)
    (hd : D ∈ C) (hi : (A ∩ B ∩ D).Nonempty) (hn : ¬(A ∩ B) ⊆ D) : D ⊆ A := by
  by_contra h'
  obtain ⟨x, ⟨hxa, _⟩, hxd⟩ := hi
  have he : Touch A D := ⟨⟨x,hxa,hxd⟩,fun hh => hn (Set.inter_subset_left.trans hh),h'⟩
  exact hn (by rw [h _ ha _ hb _ hd ht he]; exact Set.inter_subset_right)

lemma kernel_overlap (h : LevelLaw C) (ha : A ∈ C) (hb : B ∈ C) (ht : Touch A B)
    (hd : D ∈ C) (hi : (A ∩ B ∩ D).Nonempty) (hn : ¬(A ∩ B) ⊆ D) : D ⊆ A ∩ B := by
  refine Set.subset_inter (kernel_nested h ha hb ht hd hi hn) ?_
  rw [Set.inter_comm A B] at hi hn
  exact kernel_nested h hb ha (touch_swap ht) hd hi hn

lemma from_intersections (h : LevelLaw C) (ha : A ∈ Intersections C)
    (hb : B ∈ Intersections C) (ht : Touch A B) : A ∈ C := by
  rcases ha with ha | ⟨P,hp,Q,hq,hpq,rfl⟩
  · exact ha
  exfalso
  apply ht.2.2
  rcases hb with hb | ⟨R,hr,S,hs,_,rfl⟩
  · exact kernel_overlap h hp hq hpq hb ht.1 ht.2.1
  obtain ⟨x,hx,hxr,hxs⟩ := ht.1
  by_cases he : P ∩ Q ⊆ R
  · have hn : ¬ P ∩ Q ⊆ S := fun u => ht.2.1 (Set.subset_inter he u)
    exact Set.inter_subset_right.trans (kernel_overlap h hp hq hpq hs ⟨x,hx,hxs⟩ hn)
  exact Set.inter_subset_left.trans (kernel_overlap h hp hq hpq hr ⟨x,hx,hxr⟩ he)

theorem meet_completion {X : Type} (C : Set (Set X)) (h : LevelLaw C) :
    Meets (Intersections C) ∧ LevelLaw (Intersections C) ∧
      (GallLaw C → GallLaw (Intersections C)) := by
  refine ⟨?_,?_,?_⟩
  · intro A ha B hb hi
    by_cases hab : A ⊆ B
    · rwa [Set.inter_eq_left.mpr hab]
    by_cases hba : B ⊆ A
    · rwa [Set.inter_eq_right.mpr hba]
    have ht : Touch A B := ⟨hi,hab,hba⟩
    exact .inr ⟨A,from_intersections h ha hb ht, B,
      from_intersections h hb ha (touch_swap ht),ht,rfl⟩
  · intro A ha B hb D hd hab had
    exact h A (from_intersections h ha hb hab) B (from_intersections h hb ha (touch_swap hab))
      D (from_intersections h hd ha (touch_swap had)) hab had
  · intro g A ha B hb D hd hab had
    exact g A (from_intersections h ha hb hab) B (from_intersections h hb ha (touch_swap hab))
      D (from_intersections h hd ha (touch_swap had)) hab had

theorem table_completion {X : Type} (C : Set (Set X)) (gall : Bool)
    (P : Set (X × X)) (T : X × X → Set X) (ht : ∀ p ∈ P, T p ∈ C) :
    (LevelLaw C ∧ (gall = true → GallLaw C) ∧
      ∀ p ∈ P, ClusterJoin C p.1 p.2 (T p)) ↔
    ∃ F, C ⊆ F ∧ Meets F ∧ LevelLaw F ∧ (gall = true → GallLaw F) ∧
      ∀ p ∈ P, ClusterJoin F p.1 p.2 (T p) := by
  constructor
  · rintro ⟨h,hg,hj⟩
    obtain ⟨hm,hl,hc⟩ := meet_completion C h
    exact ⟨Intersections C,fun _ ha => Or.inl ha,hm,hl,fun e => hc (hg e),
      fun p hp => intersection_join C _ _ _ (hj p hp)⟩
  · rintro ⟨F,hf,_,hl,hg,hj⟩
    refine ⟨fun a ha b hb d hd => hl a (hf ha) b (hf hb) d (hf hd),
      fun e a ha b hb d hd => hg e a (hf ha) b (hf hb) d (hf hd),?_⟩
    intro p hp
    have h := hj p hp
    exact ⟨ht p hp,h.2.1,h.2.2.1,fun u hu => h.2.2.2 u (hf hu)⟩

end RestrictedLCAProof
