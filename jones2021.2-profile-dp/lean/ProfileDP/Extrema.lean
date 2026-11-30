import ProfileDP.Defs

namespace ProfileDP
noncomputable section

variable {A B : Type*} [Fintype A] [Nonempty A] [Fintype B] [Nonempty B]

theorem low_le (f : A → ℤ) (a : A) : low f ≤ f a := by
  classical
  exact Finset.min'_le _ _ (Finset.mem_image.mpr ⟨a, Finset.mem_univ a, rfl⟩)

theorem low_attained (f : A → ℤ) : ∃ a, f a = low f := by
  classical
  obtain ⟨a, _, ha⟩ := Finset.mem_image.mp
    (Finset.min'_mem (Finset.univ.image f) (Finset.univ_nonempty.image f))
  exact ⟨a, ha⟩

theorem le_low (f : A → ℤ) (c : ℤ) (h : ∀ a, c ≤ f a) : c ≤ low f := by
  obtain ⟨a, ha⟩ := low_attained f
  rw [← ha]
  exact h a

theorem le_high (f : A → ℤ) (a : A) : f a ≤ high f := by
  classical
  exact Finset.le_max' _ _ (Finset.mem_image.mpr ⟨a, Finset.mem_univ a, rfl⟩)

theorem high_attained (f : A → ℤ) : ∃ a, f a = high f := by
  classical
  obtain ⟨a, _, ha⟩ := Finset.mem_image.mp
    (Finset.max'_mem (Finset.univ.image f) (Finset.univ_nonempty.image f))
  exact ⟨a, ha⟩

theorem high_le (f : A → ℤ) (c : ℤ) (h : ∀ a, f a ≤ c) : high f ≤ c := by
  obtain ⟨a, ha⟩ := high_attained f
  rw [← ha]
  exact h a

theorem low_mono {f g : A → ℤ} (h : ∀ a, f a ≤ g a) : low f ≤ low g := by
  apply le_low
  intro a
  exact (low_le f a).trans (h a)

theorem low_const (c : ℤ) : low (fun _ : A => c) = c := by
  apply le_antisymm
  · exact low_le _ (Classical.choice inferInstance)
  · exact le_low _ _ (fun _ => le_rfl)

theorem low_shift (f : A → ℤ) (c : ℤ) :
    low (fun a => f a + c) = low f + c := by
  apply le_antisymm
  · obtain ⟨a, ha⟩ := low_attained f
    simpa [ha] using low_le (fun a => f a + c) a
  · exact le_low _ _ (fun a => add_le_add_right (low_le f a) c)

theorem low_product_sum (f : A → ℤ) (g : B → ℤ) :
    low (fun ab : A × B => f ab.1 + g ab.2) = low f + low g := by
  apply le_antisymm
  · obtain ⟨a, ha⟩ := low_attained f
    obtain ⟨b, hb⟩ := low_attained g
    simpa [ha, hb] using low_le (fun ab : A × B => f ab.1 + g ab.2) (a, b)
  · exact le_low _ _ (fun ab => add_le_add (low_le f ab.1) (low_le g ab.2))

theorem low_product (f : A → B → ℤ) :
    low (fun ab : A × B => f ab.1 ab.2) = low (fun a => low (f a)) := by
  apply le_antisymm
  · obtain ⟨a, ha⟩ := low_attained (fun a => low (f a))
    obtain ⟨b, hb⟩ := low_attained (f a)
    have hl := low_le (fun ab : A × B => f ab.1 ab.2) (a, b)
    simpa [hb, ha] using hl
  · apply le_low
    intro ab
    exact (low_le (fun a => low (f a)) ab.1).trans (low_le (f ab.1) ab.2)

theorem normalize_nonneg (f : A → ℤ) (a : A) : 0 ≤ normalized f a := by
  exact sub_nonneg.mpr (low_le f a)

theorem normalize_zero (f : A → ℤ) : ∃ a, normalized f a = 0 := by
  obtain ⟨a, ha⟩ := low_attained f
  exact ⟨a, by simp [normalized, ha]⟩

theorem normalize_reconstruct (f : A → ℤ) (a : A) :
    f a = low f + normalized f a := by
  simp [normalized]

theorem normalize_span (f : A → ℤ) (D : ℤ)
    (h : ∀ a b, f a ≤ f b + D) : ∀ a, normalized f a ≤ D := by
  obtain ⟨b, hb⟩ := low_attained f
  intro a
  have ha := h a b
  unfold normalized
  omega

theorem max_min_identity (u : A → B → ℤ) {C : Type*} [Fintype C] [Nonempty C]
    (v : A → C → ℤ) :
    high (fun ac : A × C => low (fun b => u ac.1 b - v ac.1 ac.2)) =
      high (fun a => low (u a) - low (v a)) := by
  apply le_antisymm
  · apply high_le
    intro ac
    have hv := low_le (v ac.1) ac.2
    have hu := low_shift (u ac.1) (-v ac.1 ac.2)
    have hi := le_high (fun a => low (u a) - low (v a)) ac.1
    simp only [sub_eq_add_neg] at *
    omega
  · apply high_le
    intro a
    obtain ⟨c, hc⟩ := low_attained (v a)
    have hh := le_high
      (fun ac : A × C => low (fun b => u ac.1 b - v ac.1 ac.2)) (a, c)
    rw [show (fun b => u a b - v a c) = (fun b => u a b + (-v a c)) by rfl,
      low_shift, hc] at hh
    simpa [sub_eq_add_neg] using hh

theorem high_abs (f : A → ℤ) :
    high (fun a => |f a|) = max (high f) (high (fun a => -f a)) := by
  apply le_antisymm
  · apply high_le
    intro a
    rw [abs_le]
    constructor
    · have ha := le_high (fun a => -f a) a
      have hm := le_max_right (high f) (high (fun a => -f a))
      omega
    · exact (le_high f a).trans (le_max_left _ _)
  · apply max_le
    · exact high_le _ _ (fun a => (le_abs_self (f a)).trans (le_high _ a))
    · exact high_le _ _ (fun a => (neg_le_abs (f a)).trans (le_high _ a))

end
end ProfileDP
