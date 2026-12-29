module

public import SoftCluster.PairDefs
public import SoftCluster.Quotient

@[expose] public section

namespace SoftCluster

variable {α β : Type*} [Fintype α] [DecidableEq β]

@[simp] theorem mem_inverse (f : α → β) (x : α) (B : Finset β) :
    x ∈ inverse f B ↔ f x ∈ B := by simp [inverse]

theorem image_stable {F : Finset (Finset α)} {f : α → β} (hf : Partition F f)
    {A : Finset α} (ha : Stable F A) : Stable (relabel f F) (A.image f) := by
  intro D hd
  obtain ⟨C, hc, rfl⟩ := Finset.mem_image.mp hd
  rcases ha C hc with h | h | h
  · exact Or.inl (Finset.image_mono f h)
  · exact Or.inr (Or.inl (Finset.image_mono f h))
  right
  by_cases hd : Disjoint (A.image f) (C.image f)
  · exact Or.inr hd
  obtain ⟨b, hb, hbc⟩ := Finset.not_disjoint_iff.mp hd
  obtain ⟨x, hx, hxb⟩ := Finset.mem_image.mp hb
  obtain ⟨y, hy, hyb⟩ := Finset.mem_image.mp hbc
  have hx' : x ∈ inverse f {b} := by simp [hxb]
  have hy' : y ∈ inverse f {b} := by simp [hyb]
  rcases hf.2 b C hc with hsub | hsub | hdis
  · exact False.elim (Finset.disjoint_left.mp h hx (hsub hx'))
  · left
    intro z hz
    obtain ⟨z, hzc, rfl⟩ := Finset.mem_image.mp hz
    have he := Finset.mem_singleton.mp ((mem_inverse _ _ _).mp (hsub hzc))
    exact he.symm ▸ hb
  · exact False.elim (Finset.disjoint_left.mp hdis hy' hy)

theorem inverse_stable {F : Finset (Finset α)} {f : α → β} (hf : Partition F f)
    {B : Finset β} (hb : Stable (relabel f F) B) : Stable F (inverse f B) := by
  intro C hc
  rcases hb (C.image f) (Finset.mem_image.mpr ⟨C, hc, rfl⟩) with h | h | h
  · by_cases hsub : C ⊆ inverse f B
    · exact Or.inr (Or.inl hsub)
    left
    intro x hx
    have hxb := (mem_inverse _ _ _).mp hx
    obtain ⟨y, hy, he⟩ := Finset.mem_image.mp (h hxb)
    rcases hf.2 (f x) C hc with hs | hs | hd
    · exact hs (by simp)
    · apply False.elim
      apply hsub
      intro z hz
      rw [mem_inverse, Finset.mem_singleton.mp ((mem_inverse _ _ _).mp (hs hz))]
      exact hxb
    · exact False.elim (Finset.disjoint_left.mp hd (by simp [he]) hy)
  · right
    left
    exact fun x hx => (mem_inverse _ _ _).mpr (h (Finset.mem_image_of_mem f hx))
  · right
    right
    exact Finset.disjoint_left.mpr fun x hx hy =>
      Finset.disjoint_left.mp h ((mem_inverse _ _ _).mp hx) (Finset.mem_image_of_mem f hy)

theorem partition_step {F : Finset (Finset α)} {f : α → β} (hf : Partition F f)
    {A : Finset β} (ha : Stable (relabel f F) A) (hn : A.Nonempty) :
    Partition F (collapse A ∘ f) ∧
      relabel (collapse A ∘ f) F = quotientFamily A (relabel f F) := by
  constructor
  · refine ⟨(collapse_surjective A hn).comp hf.1, ?_⟩
    intro t
    cases t with
    | none =>
      have he : inverse (collapse A ∘ f) {none} = inverse f A := by ext x; simp
      rw [he]
      exact inverse_stable hf ha
    | some t =>
      have he : inverse (collapse A ∘ f) {some t} = inverse f {t.val} := by
        ext x
        simp only [mem_inverse, Finset.mem_singleton, Function.comp_apply]
        constructor
        · intro h
          rw [← collapse_outside A t] at h
          exact (collapse_equal h).resolve_left (fun h => t.property h.2)
        · intro h
          rw [h, collapse_outside]
      rw [he]
      exact hf.2 t.val
  · unfold relabel quotientFamily
    rw [Finset.image_image]
    apply Finset.image_congr
    intro C _
    simp [push, Finset.image_image]

variable [DecidableEq α]

theorem partition_id (F : Finset (Finset α)) : Partition F id ∧ relabel id F = F := by
  constructor
  · refine ⟨Function.surjective_id, ?_⟩
    intro a
    have he : inverse id {a} = ({a} : Finset α) := by ext x; simp
    rw [he]
    exact stable_singleton F a
  · have he : Finset.image (id : α → α) = id := by funext x; simp
    simp [relabel, he]

theorem image_close [Fintype β] {F : Finset (Finset α)} {f : α → β} (hf : Partition F f)
    (A : Finset α) :
    (close F A).image f = close (relabel f F) (A.image f) := by
  apply Finset.Subset.antisymm
  · have spec := closure_spec (relabel f F) (A.image f)
    have bound := (closure_spec F A).2.2 _ (inverse_stable hf spec.2.1)
      (fun _ hx => (mem_inverse _ _ _).mpr (spec.1 (Finset.mem_image_of_mem f hx)))
    intro b hb
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hb
    exact (mem_inverse _ _ _).mp (bound hx)
  · exact (closure_spec _ _).2.2 _ (image_stable hf (closure_spec F _).2.1)
      (Finset.image_mono f (closure_spec F A).1)

end SoftCluster
