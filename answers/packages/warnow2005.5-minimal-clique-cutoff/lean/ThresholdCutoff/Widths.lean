module

public import ThresholdCutoff.Model
public import ThresholdCutoff.Base

@[expose] public section

open ThresholdCutoff Finset

namespace ThresholdCutoffProof


variable {X : Type} {D d : Distance X} {Q R : ThresholdCutoff.Rel X} {a b c e : X}


theorem width_le {r : ℚ} :
    width d a b c e ≤ r ↔ d a b ≤ r ∧ d a c ≤ r ∧ d a e ≤ r ∧
      d b c ≤ r ∧ d b e ≤ r ∧ d c e ≤ r := by
  simp only [width,quartetWidth,max_le_iff]
  tauto

theorem width_push {r t : ℚ} (h : Distinct a b c e) (h₀ : width d a b c e ≤ r)
    (h₁ : ∀ x y, thresholdEdge d r x y → thresholdEdge D t x y) : width D a b c e ≤ t := by
  have hp (x y) (h : x ≠ y) (hw : d x y ≤ r) := (h₁ x y ⟨h,hw⟩).2
  rw [width_le] at h₀ ⊢
  unfold Distinct at h
  exact ⟨hp _ _ h.1 h₀.1,hp _ _ h.2.1 h₀.2.1,hp _ _ h.2.2.1 h₀.2.2.1,
    hp _ _ h.2.2.2.1 h₀.2.2.2.1,hp _ _ h.2.2.2.2.1 h₀.2.2.2.2.1,
    hp _ _ h.2.2.2.2.2 h₀.2.2.2.2.2⟩

theorem width_observed (d : Distance X) (h : Distinct a b c e) :
    ∃ x y, x ≠ y ∧ width d a b c e = d x y := by
  have hmax (x y : ℚ) : max x y = x ∨ max x y = y := max_choice _ _
  have H : ∀ x y, x ≠ y → ∃ a b, a ≠ b ∧ d x y = d a b := fun x y h => ⟨x,y,h,rfl⟩
  have hor (p q : ℚ) (u : ∃ x y, x ≠ y ∧ p = d x y)
      (v : ∃ x y, x ≠ y ∧ q = d x y) : ∃ x y, x ≠ y ∧ max p q = d x y := by
    rcases hmax p q with h|h
    · rwa [h]
    rwa [h]
  exact hor _ _ (hor _ _ (H _ _ h.1) (H _ _ h.2.1))
    (hor _ _ (H _ _ h.2.2.1) (hor _ _ (H _ _ h.2.2.2.1)
      (hor _ _ (H _ _ h.2.2.2.2.1) (H _ _ h.2.2.2.2.2))))

theorem input_push {r t : ℚ}
    (h₁ : ∀ x y, thresholdEdge d r x y → thresholdEdge d t x y)
    (h : Input d r a b c e) : Input d t a b c e :=
  ⟨h.1,width_push h.1 h.2.1 h₁,h.2.2⟩

variable [Fintype X]

theorem round_down (d : Distance X) (r : ℚ) (hn : ∃ x y, thresholdEdge d r x y) :
    ∃ t, (∃ x y, x ≠ y ∧ t = d x y) ∧ t ≤ r ∧
      ∀ x y, thresholdEdge d r x y → thresholdEdge d t x y := by
  classical
  let S := univ.filter fun p : X × X => thresholdEdge d r p.1 p.2
  obtain ⟨x,y,h⟩ := hn
  obtain ⟨p,hp,hmax⟩ := S.exists_max_image (fun p => d p.1 p.2)
    (by exact ⟨(x,y),mem_filter.mpr ⟨mem_univ _,h⟩⟩)
  obtain ⟨ha,hb⟩ := (mem_filter.mp hp).2
  exact ⟨_,⟨p.1,p.2,ha,rfl⟩,hb,fun x y he =>
    ⟨he.1,hmax (x,y) (mem_filter.mpr ⟨mem_univ _,he⟩)⟩⟩

theorem first_exists (d : Distance X) (test : ℚ → Prop) (r : ℚ)
    (hw : ∃ x y, x ≠ y ∧ r = d x y) (h : test r) :
    ∃ q, firstAt d test q := by
  classical
  let S := univ.filter fun p : X × X => p.1 ≠ p.2 ∧ test (d p.1 p.2)
  obtain ⟨x,y,hxy,rfl⟩ := hw
  obtain ⟨p,hp,hmin⟩ := S.exists_min_image (fun p => d p.1 p.2)
    (by exact ⟨(x,y),mem_filter.mpr ⟨mem_univ _,hxy,h⟩⟩)
  obtain ⟨ha,hb⟩ := (mem_filter.mp hp).2
  exact ⟨_,⟨p.1,p.2,ha,rfl⟩,hb,fun x y hn he =>
    hmin (x,y) (mem_filter.mpr ⟨mem_univ _,hn,he⟩)⟩

end ThresholdCutoffProof
