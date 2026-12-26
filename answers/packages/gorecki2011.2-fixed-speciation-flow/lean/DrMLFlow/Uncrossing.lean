import DrMLFlow.Source

set_option autoImplicit false

namespace DrMLFlow.Input

variable {n : ℕ} (I : Input n)

@[simp] theorem swapped_left (f : Fin n → Path) (u v : Fin n) :
    swapped f u v u = f v := by simp [swapped]

@[simp] theorem swapped_right (f : Fin n → Path) (u v : Fin n) :
    swapped f u v v = f u := by simp [swapped]

theorem swapped_other (f : Fin n → Path) {u v g : Fin n} (hu : g ≠ u) (hv : g ≠ v) :
    swapped f u v g = f g := by
  simp [swapped, Equiv.swap_apply_of_ne_of_ne hu hv]

theorem inversion_facts {specs : Finset (Fin n)} {f : Fin n → Path}
    (hf : I.Relaxed specs f) {u v : Fin n} (huv : I.Anc u v)
    (hinv : ¬Prefix (f u) (f v)) :
    u ∈ I.duplicates specs ∧ v ∈ I.duplicates specs ∧ Prefix (f v) (f u) ∧
      (f v).length < (f u).length ∧ u ≠ v := by
  have hne : u ≠ v := by
    intro h; subst v; exact hinv (prefix_refl _)
  have hupper : Prefix (f u) (I.mu v) := prefix_trans (hf.upper u) (I.mu_monotone huv)
  have hreverse : Prefix (f v) (f u) := by
    rcases prefixes_comparable hupper (hf.upper v) with h | h
    · exact (hinv h).elim
    · exact h
  have hdepth : (f v).length < (f u).length := by
    apply prefix_strict_length hreverse
    intro h
    apply hinv
    rw [h]
    exact prefix_refl _
  have hv : v ∈ I.duplicates specs := by
    by_contra h
    exact hinv (by simpa [hf.fixed v h] using hupper)
  have hu : u ∈ I.duplicates specs := by
    by_contra h
    have heq := hf.fixed u h
    by_cases hint : u ∈ I.internal
    · have hs : u ∈ specs := by simpa [duplicates, hint] using h
      have hstrict := hf.strict u hs v huv hne
      rw [← heq] at hstrict
      omega
    · have : v = u := I.leaf_maximal u hint v huv
      exact hne this.symm
  exact ⟨hu, hv, hreverse, hdepth, hne⟩

theorem inversion_swap_relaxed {specs : Finset (Fin n)} {f : Fin n → Path}
    (hf : I.Relaxed specs f) {u v : Fin n} (huv : I.Anc u v)
    (hinv : ¬Prefix (f u) (f v)) : I.Relaxed specs (swapped f u v) := by
  obtain ⟨hu, hv, hreverse, hdepth, hne⟩ := I.inversion_facts hf huv hinv
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro g
    exact hf.range (Equiv.swap u v g)
  · intro g
    by_cases hgu : g = u
    · subst g; simpa using prefix_trans hreverse (hf.upper u)
    by_cases hgv : g = v
    · subst g; simpa using prefix_trans (hf.upper u) (I.mu_monotone huv)
    · rw [swapped_other f hgu hgv]; exact hf.upper g
  · intro g hg
    have hgu : g ≠ u := by intro h; subst g; exact hg hu
    have hgv : g ≠ v := by intro h; subst g; exact hg hv
    rw [swapped_other f hgu hgv]
    exact hf.fixed g hg
  · intro a ha g hag hneq
    by_cases hgu : g = u
    · subst g
      have hav : a ≠ v := by
        intro h; subst a
        exact (Finset.mem_sdiff.mp hv).2 ha
      simpa using hf.strict a ha v (I.anc_trans hag huv) hav
    by_cases hgv : g = v
    · subst g
      have h := hf.strict a ha v hag hneq
      simp only [swapped_right]
      omega
    · rw [swapped_other f hgu hgv]
      exact hf.strict a ha g hag hneq

theorem swap_preserves_counts {specs : Finset (Fin n)} (f : Fin n → Path) {u v : Fin n}
    (hu : u ∈ I.duplicates specs) (hv : v ∈ I.duplicates specs) :
    I.SameCounts specs (swapped f u v) f := by
  intro s
  have hmem : ∀ g, Equiv.swap u v g ∈ I.duplicates specs ↔ g ∈ I.duplicates specs := by
    intro g
    by_cases hgu : g = u
    · subst g; simp [hu, hv]
    by_cases hgv : g = v
    · subst g; simp [hu, hv]
    · simp [Equiv.swap_apply_of_ne_of_ne hgu hgv]
  calc
    I.histogram specs (swapped f u v) s =
        ∑ g : Fin n, if Equiv.swap u v g ∈ I.duplicates specs ∧ f (Equiv.swap u v g) = s
          then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro g hg
      simp only [histogram, swapped, hmem]
      by_cases hd : g ∈ I.duplicates specs ∧ f (Equiv.swap u v g) = s <;> simp [hd]
    _ = I.histogram specs f s := by
      exact Equiv.sum_comp (Equiv.swap u v)
        (fun g => if g ∈ I.duplicates specs ∧ f g = s then (1 : ℕ) else 0)

theorem priority_strict {u v : Fin n} (huv : I.Anc u v) (hne : u ≠ v) :
    I.priority v < I.priority u := by
  have haddr : I.address u ≠ I.address v := fun h => hne (I.address_injective h)
  have hd := prefix_strict_length huv haddr
  have hu := I.depth_lt_cap u
  have hv := I.depth_lt_cap v
  unfold priority
  omega

theorem potential_swap_identity (f : Fin n → Path) {u v : Fin n} (hne : u ≠ v) :
    I.potential (swapped f u v) + I.priority u * (f u).length + I.priority v * (f v).length =
    I.potential f + I.priority u * (f v).length + I.priority v * (f u).length := by
  have hp : ∀ g : Fin n,
      I.priority g * (swapped f u v g).length +
        (if g = u then I.priority u * (f u).length else 0) +
        (if g = v then I.priority v * (f v).length else 0) =
      I.priority g * (f g).length +
        (if g = u then I.priority u * (f v).length else 0) +
        (if g = v then I.priority v * (f u).length else 0) := by
    intro g
    by_cases hgu : g = u
    · subst g; simp [hne, Nat.add_comm]
    by_cases hgv : g = v
    · subst g; simp [hne, Ne.symm hne, Nat.add_comm]
    · simp [swapped_other f hgu hgv, hgu, hgv]
  have hsum := Finset.sum_congr (s₁ := Finset.univ) (s₂ := Finset.univ) rfl
    (fun g (_ : g ∈ Finset.univ) => hp g)
  simpa [potential, Finset.sum_add_distrib] using hsum

theorem inversion_lowers_potential {specs : Finset (Fin n)} {f : Fin n → Path}
    (hf : I.Relaxed specs f) {u v : Fin n} (huv : I.Anc u v)
    (hinv : ¬Prefix (f u) (f v)) : I.potential (swapped f u v) < I.potential f := by
  obtain ⟨hu, hv, hreverse, hdepth, hne⟩ := I.inversion_facts hf huv hinv
  have hweight := I.priority_strict huv hne
  have hid := I.potential_swap_identity f hne
  have hp : (0 : ℤ) <
      ((I.priority u : ℤ) - I.priority v) * (((f u).length : ℤ) - (f v).length) := by
    exact mul_pos (by omega) (by omega)
  have hz : (I.potential (swapped f u v) : ℤ) +
        I.priority u * (f u).length + I.priority v * (f v).length =
      (I.potential f : ℤ) + I.priority u * (f v).length + I.priority v * (f u).length := by
    exact_mod_cast hid
  have hout : (I.potential (swapped f u v) : ℤ) < I.potential f := by nlinarith
  exact_mod_cast hout

end DrMLFlow.Input
