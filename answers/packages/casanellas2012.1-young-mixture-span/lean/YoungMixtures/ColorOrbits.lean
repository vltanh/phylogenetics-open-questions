import YoungMixtures.Defs

noncomputable section
open scoped BigOperators Classical

namespace YoungMixtures

variable {B C I : Type} [Fintype B] [Fintype C] [Fintype I]

/-- The order is color-preserving coarsening of the equality partition. -/
theorem pattern_le_iff (color : B → C) (w x : I → B) :
    pattern color w ≤ pattern color x ↔
      (∀ i, color (w i) = color (x i)) ∧
      (∀ i j, w i = w j → x i = x j) := by
  constructor
  · rintro ⟨hc,hr⟩
    refine ⟨fun i => congrFun hc i, ?_⟩
    intro i j hij
    have hm : (i,j) ∈ (patternKey color w).2 := by simp [patternKey, hij]
    have hx := hr hm
    change (i,j) ∈ (patternKey color x).2 at hx
    simpa [patternKey] using hx
  · rintro ⟨hc,hr⟩
    refine ⟨funext hc, ?_⟩
    rintro ⟨i,j⟩ hij
    change (i,j) ∈ (patternKey color w).2 at hij
    change (i,j) ∈ (patternKey color x).2
    have h : w i = w j := by simpa [patternKey] using hij
    simpa [patternKey] using hr i j h

theorem pattern_eq_iff (color : B → C) (w x : I → B) :
    pattern color w = pattern color x ↔
      (∀ i, color (w i) = color (x i)) ∧
      (∀ i j, w i = w j ↔ x i = x j) := by
  rw [le_antisymm_iff, pattern_le_iff, pattern_le_iff]
  constructor
  · rintro ⟨⟨hc,hf⟩,⟨_,hb⟩⟩
    exact ⟨hc, fun i j => ⟨hf i j, hb i j⟩⟩
  · rintro ⟨hc,he⟩
    exact ⟨⟨hc,fun i j => (he i j).mp⟩,⟨fun i => (hc i).symm,fun i j => (he i j).mpr⟩⟩

theorem swap_mem_young (color : B → C) (a b : B) (hab : color a = color b) :
    Equiv.swap a b ∈ youngGroup color := by
  intro z
  by_cases hza : z = a
  · subst z
    simpa using hab.symm
  · by_cases hzb : z = b
    · subst z
      simpa using hab
    · rw [Equiv.swap_apply_of_ne_of_ne hza hzb]

/-- Extend a finite color-preserving partial matching by successive transpositions.
This avoids assumptions on how many distinct states a word uses in each block. -/
theorem color_matching_extension (color : B → C) (w x : I → B)
    (hc : ∀ i, color (w i) = color (x i))
    (he : ∀ i j, w i = w j ↔ x i = x j) (s : Finset I) :
    ∃ g : Equiv.Perm B, g ∈ youngGroup color ∧ ∀ i ∈ s, g (w i) = x i := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1, (youngGroup color).one_mem, by simp⟩
  | @insert i s hi ih =>
      obtain ⟨g,hg,hs⟩ := ih
      let τ := Equiv.swap (g (w i)) (x i)
      have hτ : τ ∈ youngGroup color :=
        swap_mem_young color _ _ ((hg (w i)).trans (hc i))
      refine ⟨τ * g, (youngGroup color).mul_mem hτ hg, ?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact Equiv.swap_apply_left _ _
      · change τ (g (w j)) = x j
        rw [hs j hj]
        by_cases hji : w j = w i
        · have hxji : x j = x i := (he j i).mp hji
          have hgi : g (w i) = x i := by simpa [hji, hxji] using hs j hj
          simp [τ, hgi, hxji]
        · have hxa : x j ≠ g (w i) := by
            rw [← hs j hj]
            exact g.injective.ne hji
          have hxb : x j ≠ x i := fun h => hji ((he j i).mpr h)
          exact Equiv.swap_apply_of_ne_of_ne hxa hxb

theorem pattern_eq_iff_young_orbit (color : B → C) (w x : I → B) :
    pattern color w = pattern color x ↔
      ∃ g : Equiv.Perm B, g ∈ youngGroup color ∧ g ∘ w = x := by
  constructor
  · intro h
    obtain ⟨hc,he⟩ := (pattern_eq_iff color w x).mp h
    obtain ⟨g,hg,hs⟩ := color_matching_extension color w x hc he Finset.univ
    exact ⟨g,hg,funext (fun i => hs i (Finset.mem_univ i))⟩
  · rintro ⟨g,hg,rfl⟩
    apply (pattern_eq_iff color w (g ∘ w)).mpr
    refine ⟨fun i => (hg (w i)).symm, ?_⟩
    intro i j
    exact ⟨congrArg g, fun hh => g.injective hh⟩

theorem pattern_young_action (color : B → C) (g : Equiv.Perm B)
    (hg : g ∈ youngGroup color) (x : I → B) :
    pattern color (g ∘ x) = pattern color x :=
  ((pattern_eq_iff_young_orbit color x (g ∘ x)).mpr ⟨g,hg,rfl⟩).symm

variable {K : Type} [Field K]

theorem invariant_iff_pattern_constant (color : B → C) (p : Tensor B I K) :
    TensorInvariant (youngGroup color) p ↔
      ∀ w x, pattern color w = pattern color x → p w = p x := by
  constructor
  · intro h w x he
    obtain ⟨g,hg,rfl⟩ := (pattern_eq_iff_young_orbit color w x).mp he
    exact (h g hg w).symm
  · intro h g hg x
    exact h _ _ (pattern_young_action color g hg x)

end YoungMixtures
