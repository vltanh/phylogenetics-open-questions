module

public import ResistanceKalmanson.BoxDefs
public import ResistanceKalmanson.Forest

@[expose] public section

noncomputable section
namespace ResistanceKalmanson

open SimpleGraph Finset Function
attribute [local instance] Classical.propDecidable
variable {V : Type*} [Fintype V] [DecidableEq V]

lemma weight_interpolate (F : SimpleGraph V) (w : Sym2 V → ℝ) (e : Sym2 V) (a b : ℝ) :
    (b-a) * weight F w =
      (b-w e) * weight F (update w e a) + (w e-a) * weight F (update w e b) := by
  unfold weight
  by_cases h : e ∈ F.edgeFinset
  · have hu (c : ℝ) : ∏ f ∈ F.edgeFinset, update w e c f =
        (∏ f ∈ F.edgeFinset.erase e, w f) * c := by
      rw [← prod_erase_mul _ _ h, update_self]
      congr 1
      exact prod_congr rfl fun _ hf => update_of_ne (mem_erase.mp hf).1 _ _
    rw [hu, hu, ← prod_erase_mul _ _ h]
    ring
  · have hu (c : ℝ) : ∏ f ∈ F.edgeFinset, update w e c f = ∏ f ∈ F.edgeFinset, w f := by
      exact prod_congr rfl fun f hf => update_of_ne (show f ≠ e from fun he => h (he ▸ hf)) _ _
    rw [hu, hu]
    ring

theorem mass_interpolate (G : SimpleGraph V) (w : Sym2 V → ℝ) (e : Sym2 V)
    (a b : ℝ) (i j k l : V) :
    (b-a) * pairingMass G w i j k l =
      (b-w e) * pairingMass G (update w e a) i j k l +
      (w e-a) * pairingMass G (update w e b) i j k l := by
  classical
  unfold pairingMass
  rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro F _
  by_cases h : pairing F i j k l
  · simpa only [ite_eq_left h] using weight_interpolate F w e a b
  · simp [h]

lemma interpolate_order {G : SimpleGraph V} (hG : G.Connected)
    (w : Sym2 V → ℝ) (hw : PositiveWeights G w) (e : Sym2 V)
    (a b : ℝ) (ha : a ≤ w e) (hb : w e ≤ b)
    (h₀ : PositiveWeights G (update w e a)) (h₁ : PositiveWeights G (update w e b))
    {n : ℕ} (t : Fin n → V)
    (p : KalmansonOrder (resistance G (update w e a)) t)
    (q : KalmansonOrder (resistance G (update w e b)) t) :
    KalmansonOrder (resistance G w) t := by
  rcases ha.eq_or_lt with h | h
  · simpa [h] using p
  intro i j k l ij jk kl
  have f := (fixed_weight_criterion hG h₀ _ _ _ _).mp (p i j k l ij jk kl)
  have g := (fixed_weight_criterion hG h₁ _ _ _ _).mp (q i j k l ij jk kl)
  apply (fixed_weight_criterion hG hw _ _ _ _).mpr
  have hdiff := sub_pos.mpr (h.trans_le hb)
  constructor
  · apply le_of_mul_le_mul_left _ hdiff
    simp only [mass_interpolate G w e a b]
    exact add_le_add (mul_le_mul_of_nonneg_left f.1 (sub_nonneg.mpr hb))
      (mul_le_mul_of_nonneg_left g.1 (sub_nonneg.mpr ha))
  · apply le_of_mul_le_mul_left _ hdiff
    simp only [mass_interpolate G w e a b]
    exact add_le_add (mul_le_mul_of_nonneg_left f.2 (sub_nonneg.mpr hb))
      (mul_le_mul_of_nonneg_left g.2 (sub_nonneg.mpr ha))

theorem box_iff {G : SimpleGraph V} (hG : G.Connected)
    (l u : Sym2 V → ℝ) (hl : PositiveWeights G l)
    (hu : ∀ e ∈ G.edgeFinset, l e ≤ u e) {n : ℕ} (t : Fin n → V) :
    (∀ w, Box G l u w → KalmansonOrder (resistance G w) t) ↔
      ∀ w, Extreme G l u w → KalmansonOrder (resistance G w) t := by
  constructor
  · intro all w hw
    apply all
    intro e he
    rcases hw e he with h | h
    · rw [h]
      exact ⟨le_rfl, hu e he⟩
    · rw [h]
      exact ⟨hu e he, le_rfl⟩
  · intro verts
    have pos : ∀ w, Box G l u w → PositiveWeights G w :=
      fun w b e he => (hl e he).trans_le (b e he).1
    have step : ∀ s : Finset (Sym2 V), s ⊆ G.edgeFinset →
        ∀ w, Box G l u w →
          (∀ e ∈ G.edgeFinset, e ∉ s → w e = l e ∨ w e = u e) →
          KalmansonOrder (resistance G w) t := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        intro _ w _ ext
        exact verts w fun e he => ext e he (notMem_empty _)
      | @insert e s _ ih =>
        intro sub w b ext
        have he := sub (mem_insert_self e s)
        have ss := (insert_subset_iff.mp sub).2
        have fix (c : ℝ) (h : c = l e ∨ c = u e) :
            PositiveWeights G (update w e c) ∧
            KalmansonOrder (resistance G (update w e c)) t := by
          have inside : Box G l u (update w e c) := by
            intro f hf
            by_cases eq : f = e
            · rw [eq, update_self]
              rcases h with rfl | rfl
              · exact ⟨le_rfl, hu e he⟩
              · exact ⟨hu e he, le_rfl⟩
            · rw [update_of_ne eq]
              exact b f hf
          refine ⟨pos _ inside, ih ss _ inside ?_⟩
          intro f hf out
          by_cases eq : f = e
          · rw [eq, update_self]
            exact h
          · rw [update_of_ne eq]
            exact ext f hf (by simp [eq, out])
        obtain ⟨p, a⟩ := fix _ (Or.inl rfl)
        obtain ⟨q, d⟩ := fix _ (Or.inr rfl)
        exact interpolate_order hG w (pos w b) e _ _ (b e he).1 (b e he).2 p q t a d
    exact fun w b => step _ (Subset.refl _) w b fun _ he hn => (hn he).elim

end ResistanceKalmanson
