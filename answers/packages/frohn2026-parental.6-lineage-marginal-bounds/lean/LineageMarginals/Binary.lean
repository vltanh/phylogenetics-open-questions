module

public import LineageMarginals.Exact

@[expose] public noncomputable section

open Finset

namespace LineageMarginals

variable {N : Network} {S : Finset ℕ} {P : Finset Pin} {label : ℕ → ℕ}
    {x : Configuration} {s v : ℕ}

lemma color_subset (s : ℕ) (x : Configuration) (v : ℕ) : classes s x v ⊆ {0,1} := by
  intro t ht
  obtain ⟨u,_,rfl⟩ := mem_image.mp ht
  unfold classOf
  split <;> simp

lemma color_row (s : ℕ) (h : (x.states v).Nonempty) : classLabel s x v := by
  have hs := color_subset s x v
  have hh : (classes s x v).Nonempty := h.image _
  have hcard : (classes s x v).card ≤ 2 :=
    (card_le_card hs).trans (by decide)
  refine ⟨hs,hh,le_min hcard card_image_le, min_le_left _ _,?_⟩
  intro eq
  have hsub : x.states v ⊆ {s} := by
    intro t ht
    have h' : classOf s t ∈ classes s x v := mem_image_of_mem _ ht
    by_contra hn
    rw [eq] at h'
    simp [classOf] at h'
    exact hn (mem_singleton.mpr h')
  have ha := card_le_card hsub
  rw [card_singleton] at ha
  have hb := card_pos.mpr h
  unfold cappedSize
  omega

lemma capped_sum (A : Finset ℕ) (f : ℕ → ℕ) :
    min 2 (∑ j ∈ A, f j) ≤ ∑ j ∈ A, min 2 (f j) := by
  induction A using Finset.induction_on with
  | empty => simp
  | @insert a b ha ih =>
    rw [sum_insert ha,sum_insert ha]
    omega

lemma no_extra_charge (N : Network) (s : ℕ) (x : Configuration) (v : ℕ) :
    classCost N s x v ≤ charge N x v := by
  unfold classCost charge
  split
  · exact le_rfl
  apply le_trans _ (card_image_le (f := classOf s)
    (s := x.states v \ (N.parents v).biUnion x.states))
  apply card_le_card
  intro c hc
  obtain ⟨hm,hn⟩ := mem_sdiff.mp hc
  obtain ⟨t,ht,rfl⟩ := mem_image.mp hm
  refine mem_image.mpr ⟨t,mem_sdiff.mpr ⟨ht,?_⟩,rfl⟩
  intro he
  obtain ⟨u,hu,he⟩ := mem_biUnion.mp he
  exact hn (mem_biUnion.mpr ⟨u,hu,mem_image_of_mem _ he⟩)

/-- `thm:binary` A distinguished state and a capped size preserve pins and bound the charges. -/
theorem state_projection (N : Network) (S : Finset ℕ) (label : ℕ → ℕ)
    (P : Finset Pin) (x : Configuration) (hx : legal N S label P x) (s : ℕ) :
    (∀ v ∈ N.nodes,
      classLabel s x v ∧
      (v = N.root → cappedSize x v = 1) ∧
      (v ∈ N.leaves → classes s x v = {classOf s (label v)} ∧ cappedSize x v = 1) ∧
      (v ≠ N.root → cappedSize x v ≤ ∑ u ∈ N.parents v, cappedSize x u)) ∧
    (∀ v, 1 ∈ classes s x v ↔ s ∈ x.states v) ∧
    (∑ v ∈ N.nodes, classCost N s x v) ≤ globalCost N x := by
  refine ⟨?_,?_,sum_le_sum fun v _ => no_extra_charge N s x v⟩
  · intro v hv
    obtain ⟨hn,hr,hl,hcap⟩ := hx.2.1 v hv
    refine ⟨color_row s hn,fun h => by simp [cappedSize,hr h],?_,?_⟩
    · intro h
      simp [classes,cappedSize,hl h]
    intro h
    exact (min_le_min_left _ (hcap h)).trans (capped_sum _ _)
  intro v
  simp [classes,classOf]

end LineageMarginals
