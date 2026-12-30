module

public import StickyStar.Defs

@[expose] public section

namespace StickyStar
variable {I X : Type*} [Fintype I] [Nonempty I] [Fintype X] [DecidableEq X] [Nontrivial X]

theorem le_fmax (f : I → ℝ) (i : I) : f i ≤ fmax f :=
  Finset.le_sup' f (Finset.mem_univ i)

theorem fmin_le (f : I → ℝ) (i : I) : fmin f ≤ f i :=
  Finset.inf'_le f (Finset.mem_univ i)

theorem fmax_le (f : I → ℝ) (c : ℝ) (h : ∀ i, f i ≤ c) : fmax f ≤ c :=
  Finset.sup'_le Finset.univ_nonempty f (fun i _ => h i)

theorem le_fmin (f : I → ℝ) (c : ℝ) (h : ∀ i, c ≤ f i) : c ≤ fmin f :=
  Finset.le_inf' Finset.univ_nonempty f (fun i _ => h i)

theorem fmax_attained (f : I → ℝ) : ∃ i, fmax f = f i := by
  rcases Finset.exists_mem_eq_sup' Finset.univ_nonempty f with ⟨i, _, hi⟩
  exact ⟨i, hi⟩

theorem fmin_attained (f : I → ℝ) : ∃ i, fmin f = f i := by
  rcases Finset.exists_mem_eq_inf' Finset.univ_nonempty f with ⟨i, _, hi⟩
  exact ⟨i, hi⟩

theorem oscillation_nonneg (v : Array X) : 0 ≤ oscillation v := by
  obtain ⟨e⟩ := (inferInstance : Nonempty (Edge X))
  have h₁ := le_fmax (fun p : Edge X => v p.1.1 p.1.2) e
  have h₂ := fmin_le (fun p : Edge X => v p.1.1 p.1.2) e
  unfold oscillation
  linarith

theorem difference_le_oscillation (v : Array X) {a b c d : X}
    (hab : a ≠ b) (hcd : c ≠ d) : v a b - v c d ≤ oscillation v := by
  have h₁ := le_fmax (fun p : Edge X => v p.1.1 p.1.2) ⟨(a,b),hab⟩
  have h₂ := fmin_le (fun p : Edge X => v p.1.1 p.1.2) ⟨(c,d),hcd⟩
  unfold oscillation
  change v a b ≤ _ at h₁
  change _ ≤ v c d at h₂
  linarith

theorem abs_difference_le_oscillation (v : Array X) {a b c d : X}
    (hab : a ≠ b) (hcd : c ≠ d) : |v a b - v c d| ≤ oscillation v := by
  have h₁ := difference_le_oscillation v hab hcd
  have h₂ := difference_le_oscillation v hcd hab
  exact abs_le.mpr ⟨by linarith, h₁⟩

theorem oscillation_zero_iff (v : Array X) :
    oscillation v = 0 ↔ ∃ c : ℝ, ∀ a b, a ≠ b → v a b = c := by
  constructor
  · intro hz
    obtain ⟨e⟩ := (inferInstance : Nonempty (Edge X))
    refine ⟨v e.1.1 e.1.2, ?_⟩
    intro a b hab
    have h := abs_difference_le_oscillation v hab e.2
    rw [hz] at h
    exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm h (abs_nonneg _)))
  · rintro ⟨c, hc⟩
    rcases fmax_attained (fun p : Edge X => v p.1.1 p.1.2) with ⟨e, he⟩
    rcases fmin_attained (fun p : Edge X => v p.1.1 p.1.2) with ⟨f, hf⟩
    unfold oscillation
    rw [he, hf, hc _ _ e.2, hc _ _ f.2, sub_self]

theorem rootMin_le (v : Array X) {r x : X} (hx : x ≠ r) : rootMin v r ≤ v r x :=
  fmin_le (fun y : {y : X // y ≠ r} => v r y.1) ⟨x, hx⟩

theorem rootMin_attained (v : Array X) (r : X) :
    ∃ x, x ≠ r ∧ rootMin v r = v r x := by
  rcases fmin_attained (fun x : {x : X // x ≠ r} => v r x.1) with ⟨x,hx⟩
  exact ⟨x.1,x.2,hx⟩

theorem support_abs_bound (v : Array X) {r a b : X} (h : Active r a b) :
    |v a b - rootMin v r| ≤ oscillation v := by
  rcases rootMin_attained v r with ⟨x,hx,heq⟩
  rw [heq]
  exact abs_difference_le_oscillation v h.2.2 (Ne.symm hx)

omit [Fintype X] [DecidableEq X] [Nontrivial X] in
theorem active_rotate {r a b : X} : Active r a b ↔ Active a b r := by
  constructor
  · rintro ⟨hra,hrb,hab⟩
    exact ⟨hab,Ne.symm hra,Ne.symm hrb⟩
  · rintro ⟨hab,har,hbr⟩
    exact ⟨Ne.symm har,Ne.symm hbr,hab⟩

omit [DecidableEq X] [Nontrivial X] in
theorem tripleSum_congr (f g : X → X → X → ℝ)
    (h : ∀ r a b, Active r a b → f r a b = g r a b) : tripleSum f = tripleSum g := by
  classical
  unfold tripleSum
  apply Finset.sum_congr rfl
  intro r _
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  by_cases ha : Active r a b
  · simp only [ite_eq_left ha, h r a b ha]
  · simp only [ite_eq_right ha]

omit [DecidableEq X] [Nontrivial X] in
theorem tripleSum_add (f g : X → X → X → ℝ) :
    tripleSum (fun r a b => f r a b + g r a b) = tripleSum f + tripleSum g := by
  classical
  simp only [tripleSum, ite_add_zero, Finset.sum_add_distrib]

omit [DecidableEq X] [Nontrivial X] in
theorem tripleSum_smul (c : ℝ) (f : X → X → X → ℝ) :
    tripleSum (fun r a b => c * f r a b) = c * tripleSum f := by
  classical
  simp only [tripleSum, mul_ite, mul_zero, Finset.mul_sum]

omit [DecidableEq X] [Nontrivial X] in
theorem tripleSum_sub (f g : X → X → X → ℝ) :
    tripleSum (fun r a b => f r a b - g r a b) = tripleSum f - tripleSum g := by
  calc
    tripleSum (fun r a b => f r a b - g r a b) =
        tripleSum (fun r a b => f r a b + (-1) * g r a b) := by
      apply tripleSum_congr
      intro r a b _
      ring
    _ = tripleSum f + tripleSum (fun r a b => (-1) * g r a b) :=
      tripleSum_add f _
    _ = tripleSum f + (-1) * tripleSum g := by rw [tripleSum_smul]
    _ = tripleSum f - tripleSum g := by ring

omit [DecidableEq X] [Nontrivial X] in
theorem tripleSum_mono (f g : X → X → X → ℝ)
    (h : ∀ r a b, Active r a b → f r a b ≤ g r a b) : tripleSum f ≤ tripleSum g := by
  classical
  apply Finset.sum_le_sum
  intro r _
  apply Finset.sum_le_sum
  intro a _
  apply Finset.sum_le_sum
  intro b _
  by_cases ha : Active r a b
  · simpa only [ite_eq_left ha] using h r a b ha
  · simp only [ite_eq_right ha, le_refl]

omit [DecidableEq X] [Nontrivial X] in
theorem tripleSum_nonneg (f : X → X → X → ℝ)
    (h : ∀ r a b, Active r a b → 0 ≤ f r a b) : 0 ≤ tripleSum f := by
  have hh := tripleSum_mono (fun _ _ _ => 0) f h
  simpa [tripleSum] using hh

omit [DecidableEq X] [Nontrivial X] in
theorem term_le_tripleSum (f : X → X → X → ℝ)
    (h : ∀ r a b, Active r a b → 0 ≤ f r a b)
    {r a b : X} (ha : Active r a b) : f r a b ≤ tripleSum f := by
  classical
  let g := fun r a b => if Active r a b then f r a b else 0
  have hg : ∀ r a b, 0 ≤ g r a b := by
    intro r a b
    dsimp [g]
    split_ifs with hab
    · exact h r a b hab
    · exact le_refl 0
  have h₁ : g r a b ≤ ∑ c, g r a c :=
    Finset.single_le_sum (fun c _ => hg r a c) (Finset.mem_univ b)
  have h₂ : (∑ c, g r a c) ≤ ∑ x, ∑ c, g r x c :=
    Finset.single_le_sum (fun x _ => Finset.sum_nonneg (fun c _ => hg r x c))
      (Finset.mem_univ a)
  have h₃ : (∑ x, ∑ c, g r x c) ≤ ∑ y, ∑ x, ∑ c, g y x c :=
    Finset.single_le_sum (fun y _ => Finset.sum_nonneg (fun x _ =>
      Finset.sum_nonneg (fun c _ => hg y x c))) (Finset.mem_univ r)
  simpa only [g, ite_eq_left ha, tripleSum] using h₁.trans (h₂.trans h₃)

omit [DecidableEq X] [Nontrivial X] in
theorem tripleSum_rotate (f : X → X → X → ℝ) :
    tripleSum f = tripleSum (fun r a b => f b r a) := by
  classical
  unfold tripleSum
  calc
    _ = ∑ a, ∑ r, ∑ b, if Active r a b then f r a b else 0 := Finset.sum_comm
    _ = ∑ a, ∑ b, ∑ r, if Active r a b then f r a b else 0 := by
      apply Finset.sum_congr rfl
      intro a _
      exact Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro r _
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      rw [propext (active_rotate (r := b) (a := r) (b := a))]

end StickyStar
