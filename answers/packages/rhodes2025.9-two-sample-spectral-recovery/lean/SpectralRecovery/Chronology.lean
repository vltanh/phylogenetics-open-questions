module

public import SpectralRecovery.Schedule
public import SpectralRecovery.Assembly
public import SpectralRecovery.Tracking

set_option autoImplicit false

@[expose] public section

namespace SpectralRecovery
noncomputable section
open scoped Classical

open Kernel History

namespace Dated

variable {E : Type*} [Fintype E] (G : Dated E)

theorem birth_age (i : E) : G.birth i ∈ ages G.birth :=
  Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩

theorem zero_age : 0 ∈ ages G.birth :=
  (G.source G.leaf).mpr rfl ▸ G.birth_age G.leaf

theorem past_prev (t : ℝ) (ht : 0 < t) :
    G.prev t ht ∈ ages G.birth ∧ G.prev t ht < t := by
  have h : G.prev t ht ∈ G.past t := Finset.max'_mem _ _
  exact Finset.mem_filter.mp h

theorem prev_le (t : ℝ) (ht : 0 < t) (u : ℝ) (hu : u ∈ ages G.birth)
    (hlt : u < t) : u ≤ G.prev t ht :=
  Finset.le_max' _ _ (Finset.mem_filter.mpr ⟨hu,hlt⟩)

theorem prev_nonneg (t : ℝ) (ht : 0 < t) : 0 ≤ G.prev t ht :=
  G.prev_le t ht 0 G.zero_age ht

theorem past_card (t : ℝ) (ht : 0 < t) :
    (G.past t).card = (G.past (G.prev t ht)).card + 1 := by
  have h := G.past_prev t ht
  have hset : G.past t = insert (G.prev t ht) (G.past (G.prev t ht)) := by
    ext x
    simp only [past, Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨ha,hb⟩
      rcases (G.prev_le t ht x ha hb).eq_or_lt with rfl | hl
      · exact Or.inl rfl
      exact Or.inr ⟨ha,hl⟩
    rintro (rfl | ⟨ha,hb⟩)
    · exact h
    exact ⟨ha,hb.trans h.2⟩
  rw [hset, Finset.card_insert_of_notMem (by simp [past])]

theorem chronological_induction (M : ℝ → Prop) (base : M 0)
    (step : ∀ t, ∀ ht : 0 < t, M (G.prev t ht) → M t) :
    ∀ t, 0 ≤ t → M t := by
  suffices h : ∀ n : ℕ, ∀ t, (G.past t).card = n → 0 ≤ t → M t from
    fun t ht => h _ t rfl ht
  intro n
  induction n with
  | zero =>
      intro t hn ht
      rcases ht.eq_or_lt with h | h
      · exact h ▸ base
      rw [G.past_card t h] at hn
      omega
  | succ n ih =>
      intro t hn ht
      rcases ht.eq_or_lt with h | h
      · exact h ▸ base
      rw [G.past_card t h] at hn
      exact step t h (ih _ (Nat.succ.inj hn) (G.prev_nonneg t h))

theorem seed : G.post 0 = initial G.leaf := by
  have hp : G.past 0 = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro u hu
    obtain ⟨hm,ht⟩ := Finset.mem_filter.mp hu
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hm
    exact ht.not_ge (G.start i)
  simp [post, hp, compute]

theorem advance (t : ℝ) (ht : 0 < t) : G.post t = G.step t (G.pre t ht) := by
  rw [post, G.past_card t ht, compute, dite_eq_left ht]
  rfl

theorem seed_live : G.live 0 = {G.leaf} := by
  ext i
  simp only [live, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  constructor
  · intro h
    exact (G.source i).mp (le_antisymm h.1 (G.start i))
  intro h
  have hs := (G.source i).mpr h
  exact ⟨hs.le, fun d hd => hs ▸ G.duration i d hd⟩

theorem mem_pre (t : ℝ) (ht : 0 < t) (i : E) :
    i ∈ G.live (G.prev t ht) ↔ G.birth i < t ∧ ∀ d, G.death i = some d → t ≤ d := by
  simp only [live, Finset.mem_filter, Finset.mem_univ, true_and]
  have hp := (G.past_prev t ht).2
  constructor
  · intro h
    refine ⟨h.1.trans_lt hp, fun d hd => ?_⟩
    exact le_of_not_gt (fun hlt => (h.2 _ hd).not_ge (G.prev_le t ht d
      (G.attached i d hd) hlt))
  intro h
  exact ⟨G.prev_le t ht _ (G.birth_age i) h.1, fun d hd => hp.trans_le (h.2 _ hd)⟩

theorem in_live (t : ℝ) (ht : 0 < t) :
    oldEdges G.death t ⊆ G.live (G.prev t ht) := by
  intro i hi
  have hd := (Finset.mem_filter.mp hi).2
  exact (G.mem_pre t ht i).mpr ⟨G.duration i t hd, fun d hd' =>
    (Option.some.inj (hd.symm.trans hd')).le⟩

theorem out_fresh (t : ℝ) (ht : 0 < t) :
    ∀ i ∈ newEdges G.birth t, i ∉ G.live (G.prev t ht) := by
  intro i hi hm
  exact ((G.mem_pre t ht i).mp hm).1.ne (Finset.mem_filter.mp hi).2

theorem live_update (t : ℝ) (ht : 0 < t) :
    G.live t = (G.live (G.prev t ht) \ oldEdges G.death t) ∪ newEdges G.birth t := by
  ext i
  simp only [Finset.mem_union, Finset.mem_sdiff, G.mem_pre t ht i]
  simp only [live, oldEdges, newEdges, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hb,hd⟩
    rcases hb.eq_or_lt with he | he
    · exact Or.inr he
    exact Or.inl ⟨⟨he, fun d h => (hd d h).le⟩, fun h => (lt_irrefl t) (hd t h)⟩
  rintro (⟨⟨hb,hd⟩,hn⟩ | hb)
  · exact ⟨hb.le, fun d h => lt_of_le_of_ne (hd d h) (fun he => hn (he.symm ▸ h))⟩
  exact ⟨hb.le, fun d h => hb ▸ G.duration i d h⟩

theorem live_unchanged (t : ℝ) (ht : 0 < t) (hn : t ∉ ages G.birth) :
    G.live t = G.live (G.prev t ht) := by
  have hin : oldEdges G.death t = ∅ :=
    Finset.eq_empty_of_forall_notMem (fun i hi => hn
      (G.attached i t (Finset.mem_filter.mp hi).2))
  have hout : newEdges G.birth t = ∅ :=
    Finset.eq_empty_of_forall_notMem (fun i hi => hn
      (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,(Finset.mem_filter.mp hi).2⟩))
  simp [G.live_update t ht, hin, hout]

theorem live_birth (i : E) : i ∈ G.live (G.birth i) := by
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,le_rfl, G.duration i⟩

theorem linked : Linked G.records := by
  exact ⟨G.zero_age, G.attached⟩

theorem endpoints : profileEndpoints G.records = ages G.birth := by
  apply Finset.Subset.antisymm
  · intro u hu
    rcases Finset.mem_union.mp hu with h | h
    · exact h
    obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp h
    change u ∈ (match G.death i with | none => (∅ : Finset ℝ) | some d => {d}) at hi
    cases h : G.death i with
    | none => simp [h] at hi
    | some d =>
        have hu' : u = d := by simpa [h] using hi
        exact hu'.symm ▸ G.attached i d h
  exact Finset.subset_union_left

end Dated

end
end SpectralRecovery
