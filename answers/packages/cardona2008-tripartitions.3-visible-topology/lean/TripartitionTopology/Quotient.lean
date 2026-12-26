module

public import TripartitionTopology.Profiles

@[expose] public section

open Finset
open scoped Classical

namespace TripartitionTopology

variable {n : ℕ} {N : Network n}

private theorem visible_key_nonempty (P : N.VisibleClass) : P.val.2.Nonempty := by
  obtain ⟨u, hu, h⟩ := P.property
  exact h ▸ hu

private theorem class_relation_iff (R : N.Vertex → N.Vertex → Prop)
    (hself : ∀ u, R u u) (F : Profile n → Profile n → Prop)
    (hF : ∀ u v, N.Visible u → N.Visible v → N.profile u ≠ N.profile v →
      (R u v ↔ F (N.profile u) (N.profile v)))
    (P Q : N.VisibleClass) :
    (∃ u v, N.profile u = P.val ∧ N.profile v = Q.val ∧ R u v) ↔
      P.val = Q.val ∨ F P.val Q.val := by
  constructor
  · rintro ⟨u, v, eu, ev, hr⟩
    by_cases he : P.val = Q.val
    · exact Or.inl he
    · have hu : (N.profile u).2.Nonempty := by rw [eu]; exact visible_key_nonempty P
      have hv : (N.profile v).2.Nonempty := by rw [ev]; exact visible_key_nonempty Q
      have hf := (hF u v hu hv (fun h => he (eu.symm.trans (h.trans ev)))).mp hr
      exact Or.inr (by simpa only [eu, ev] using hf)
  · rintro (he | hf)
    · obtain ⟨u, _, hu⟩ := P.property
      exact ⟨u, u, hu, hu.trans he, hself _⟩
    · by_cases he : P.val = Q.val
      · obtain ⟨u, _, hu⟩ := P.property
        exact ⟨u, u, hu, hu.trans he, hself _⟩
      · obtain ⟨u, hu, eu⟩ := P.property
        obtain ⟨v, hv, ev⟩ := Q.property
        refine ⟨u, v, eu, ev, (hF u v hu hv (fun h => he (eu.symm.trans (h.trans ev)))).mpr ?_⟩
        simpa only [eu, ev] using hf

theorem class_reaches_formula (hN : N.Valid) (P Q : N.VisibleClass) :
    N.classReaches P Q ↔ P.val = Q.val ∨ Q.val.1 ⊂ P.val.1 ∨
      (Q.val.1 = P.val.1 ∧ Q.val.2 ⊂ P.val.2) :=
  class_relation_iff N.Reaches reaches_self
    (fun P Q => Q.1 ⊂ P.1 ∨ (Q.1 = P.1 ∧ Q.2 ⊂ P.2))
    (fun u v hu hv hk => (visible_order_formulas N hN u v hu hv hk).1) P Q

theorem class_dominates_formula (hN : N.Valid) (P Q : N.VisibleClass) :
    N.classDominates P Q ↔ P.val = Q.val ∨ Q.val.2 ⊂ P.val.2 ∨
      (Q.val.2 = P.val.2 ∧ Q.val.1 ⊂ P.val.1) :=
  class_relation_iff N.Dominates dominates_self
    (fun P Q => Q.2 ⊂ P.2 ∨ (Q.2 = P.2 ∧ Q.1 ⊂ P.1))
    (fun u v hu hv hk => (visible_order_formulas N hN u v hu hv hk).2) P Q

theorem recover_reachability_labels (hN : N.Valid) (P : N.VisibleClass) (i : Fin n) :
    (∃ Q, N.classReaches P Q ∧ N.markedIn i Q) ↔ i ∈ P.val.1 := by
  constructor
  · rintro ⟨Q, ⟨u, v, eu, ev, hr⟩, hm⟩
    have hv := congrArg Prod.fst (ev.trans hm.symm)
    rw [label_profile hN i] at hv
    have hi : i ∈ N.cluster v := by rw [show N.cluster v = {i} from hv]; simp
    exact eu ▸ reaches_cluster_subset hr hi
  · intro hi
    obtain ⟨u, _, hu⟩ := P.property
    have hi' : i ∈ (N.profile u).1 := by rwa [hu]
    exact ⟨labelClass N i, ⟨u, N.label i, hu, rfl, (mem_cluster_iff _ _).mp hi'⟩, rfl⟩

theorem recover_domination_labels (hN : N.Valid) (P : N.VisibleClass) (i : Fin n) :
    (∃ Q, N.classDominates P Q ∧ N.markedIn i Q) ↔ i ∈ P.val.2 := by
  constructor
  · rintro ⟨Q, ⟨u, v, eu, ev, hd⟩, hm⟩
    have hv := congrArg Prod.snd (ev.trans hm.symm)
    rw [label_profile hN i] at hv
    have hi : i ∈ N.strictCluster v := by rw [show N.strictCluster v = {i} from hv]; simp
    exact eu ▸ dominates_cluster_subset hd hi
  · intro hi
    obtain ⟨u, _, hu⟩ := P.property
    have hi' : i ∈ (N.profile u).2 := by rwa [hu]
    exact ⟨labelClass N i, ⟨u, N.label i, hu, rfl, (mem_strict_cluster_iff _ _).mp hi'⟩, rfl⟩

def idealFor (N : Network n) (C : Finset (Fin n)) : Set N.VisibleClass :=
  {Q | Q.val.1 ⊆ C}

theorem invisible_ideal_eq (hN : N.Valid) (v : N.Vertex) :
    N.invisibleIdeal v = idealFor N (N.cluster v) := by
  ext Q
  change (∀ i, (∃ P, N.classReaches Q P ∧ N.markedIn i P) → N.Reaches v (N.label i)) ↔
    Q.val.1 ⊆ N.cluster v
  simp only [recover_reachability_labels hN, ← mem_cluster_iff]
  rfl

theorem idealFor_injective (hN : N.Valid) : Function.Injective (idealFor N) := by
  intro C D h
  ext i
  have hi := Set.ext_iff.mp h (labelClass N i)
  change (N.profile (N.label i)).1 ⊆ C ↔ (N.profile (N.label i)).1 ⊆ D at hi
  simpa [label_profile hN] using hi

theorem invisible_support_iff (hn : 0 < n) (hN : N.Valid) (C : Finset (Fin n)) :
    N.HasIdeal (idealFor N C) ↔ (C, ∅) ∈ N.arcSupport := by
  constructor
  · rintro ⟨v, hv, he⟩
    have hc := idealFor_injective hN ((invisible_ideal_eq hN v).symm.trans he)
    have ha : N.strictCluster v = ∅ := Finset.not_nonempty_iff_eq_empty.mp hv
    refine (arc_support_iff hN _).mpr ⟨v, ?_, Prod.ext hc ha⟩
    intro hr
    apply hv
    rw [hr]
    exact ⟨⟨0, hn⟩, (mem_strict_cluster_iff _ _).mpr (dominates_root _)⟩
  · intro hs
    obtain ⟨v, _, he⟩ := (arc_support_iff hN _).mp hs
    have hc : N.cluster v = C := congrArg Prod.fst he
    have ha : N.strictCluster v = ∅ := congrArg Prod.snd he
    exact ⟨v, Finset.not_nonempty_iff_eq_empty.mpr ha, by rw [invisible_ideal_eq hN, hc]⟩

theorem image_ideal {M : Network n} (f : N.VisibleClass ≃ M.VisibleClass)
    (hf : ∀ P, (f P).val = P.val) (C : Finset (Fin n)) :
    f '' idealFor N C = idealFor M C := by
  ext Q
  constructor
  · rintro ⟨P, hp, rfl⟩
    change (f P).val.1 ⊆ C
    rwa [hf]
  · intro hq
    refine ⟨f.symm Q, ?_, f.apply_symm_apply Q⟩
    change (f.symm Q).val.1 ⊆ C
    rw [← hf (f.symm Q), f.apply_symm_apply]
    exact hq

end TripartitionTopology
