module

public import StickyStar.Finite

@[expose] public section

namespace StickyStar
variable {X : Type*} [Fintype X] [DecidableEq X] [Nontrivial X]

theorem triOsc_nonneg (x y z : ℝ) : 0 ≤ triOsc x y z := by
  have h₁ : min x (min y z) ≤ x := min_le_left _ _
  have h₂ : x ≤ max x (max y z) := le_max_left _ _
  unfold triOsc
  linarith

theorem abs_sub_le_triOsc (x y z : ℝ) : |x-y| ≤ triOsc x y z := by
  have hx₁ : min x (min y z) ≤ x := min_le_left _ _
  have hy₁ : min x (min y z) ≤ y := (min_le_right _ _).trans (min_le_left _ _)
  have hx₂ : x ≤ max x (max y z) := le_max_left _ _
  have hy₂ : y ≤ max x (max y z) := (le_max_left _ _).trans (le_max_right _ _)
  unfold triOsc
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- The three pairwise minima remove exactly the triangle's range. -/
theorem triOsc_le_bracket (x y z p q r : ℝ)
    (hpx : p ≤ x) (hpy : p ≤ y) (hqx : q ≤ x)
    (hqz : q ≤ z) (hry : r ≤ y) (hrz : r ≤ z) :
    triOsc x y z ≤ x+y+z-p-q-r := by
  simp only [triOsc, max_def, min_def]
  split_ifs <;> linarith

omit [DecidableEq X] [Nontrivial X] in
theorem triangleSum_nonneg (v : Array X) : 0 ≤ triangleSum v :=
  tripleSum_nonneg _ (fun _ _ _ _ => triOsc_nonneg _ _ _)

omit [Nontrivial X] in
theorem incident_difference_bound (v : Array X) {r a b : X}
    (hra : r ≠ a) (hrb : r ≠ b) : |v r a - v r b| ≤ triangleSum v := by
  by_cases hab : a = b
  · subst b
    simpa only [sub_self, abs_zero] using triangleSum_nonneg v
  · have bound : triOsc (v r a) (v r b) (v a b) ≤ triangleSum v :=
      term_le_tripleSum (fun i j k => triOsc (v i j) (v i k) (v j k))
        (fun i j k _ => triOsc_nonneg (v i j) (v i k) (v j k))
        (r := r) (a := a) (b := b) ⟨hra, hrb, hab⟩
    exact (abs_sub_le_triOsc (v r a) (v r b) (v a b)).trans bound

omit [Nontrivial X] in
theorem any_difference_bound (v : Array X) (hs : Symmetric v)
    {a b c d : X} (hab : a ≠ b) (hcd : c ≠ d) :
    |v a b - v c d| ≤ 2 * triangleSum v := by
  by_cases hac : a = c
  · subst c
    have h := incident_difference_bound v hab hcd
    have h₀ := triangleSum_nonneg v
    linarith
  · have h₁ := incident_difference_bound v hab hac
    have h₂ := incident_difference_bound v (Ne.symm hac) hcd
    rw [← hs a c] at h₂
    have h₃ := abs_sub_le (v a b) (v a c) (v c d)
    linarith

theorem oscillation_le_triangles (v : Array X) (hs : Symmetric v) :
    oscillation v ≤ 2 * triangleSum v := by
  rcases fmax_attained (fun p : Edge X => v p.1.1 p.1.2) with ⟨e,he⟩
  rcases fmin_attained (fun p : Edge X => v p.1.1 p.1.2) with ⟨f,hf⟩
  have h := any_difference_bound v hs e.2 f.2
  have h' := le_abs_self (v e.1.1 e.1.2 - v f.1.1 f.1.2)
  unfold oscillation
  rw [he,hf]
  exact h'.trans h

theorem triangle_bracket (v : Array X) (hs : Symmetric v)
    {r a b : X} (h : Active r a b) :
    triOsc (v r a) (v r b) (v a b) ≤
      (v a b-rootMin v r) + (v b r-rootMin v a) + (v r a-rootMin v b) := by
  have hra := rootMin_le v (Ne.symm h.1)
  have hrb := rootMin_le v (Ne.symm h.2.1)
  have har := rootMin_le v h.1
  have hab := rootMin_le v (Ne.symm h.2.2)
  have hbr := rootMin_le v h.2.1
  have hba := rootMin_le v h.2.2
  rw [hs a r] at har
  rw [hs b r] at hbr
  rw [hs b a] at hba
  have ht := triOsc_le_bracket (v r a) (v r b) (v a b)
    (rootMin v r) (rootMin v a) (rootMin v b) hra hrb har hab hbr hba
  rw [hs b r]
  linarith

theorem triangles_le_support (v : Array X) (hs : Symmetric v) :
    triangleSum v ≤ 3 * supportSum v := by
  let f : X → X → X → ℝ := fun r a b => v a b-rootMin v r
  have hrot₁ := tripleSum_rotate f
  have hrot₂ := tripleSum_rotate (fun r a b => f b r a)
  have ht := tripleSum_mono
    (fun r a b => triOsc (v r a) (v r b) (v a b))
    (fun r a b => f r a b + f b r a + f a b r)
    (fun r a b h => by
      have hb := triangle_bracket v hs h
      dsimp [f]
      linarith)
  rw [tripleSum_add, tripleSum_add] at ht
  change triangleSum v ≤ tripleSum f + tripleSum (fun r a b => f b r a) +
    tripleSum (fun r a b => f a b r) at ht
  change tripleSum (fun r a b => f b r a) = tripleSum (fun r a b => f a b r) at hrot₂
  change triangleSum v ≤ 3 * tripleSum f
  linarith

/-- A dimension-independent lower bound for the sum of supports. -/
theorem support_coercive (v : Array X) (hs : Symmetric v) :
    oscillation v / 6 ≤ supportSum v := by
  have h₁ := oscillation_le_triangles v hs
  have h₂ := triangles_le_support v hs
  linarith

end StickyStar
