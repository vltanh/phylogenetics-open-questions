import StickyStar.Gap

namespace StickyStar

noncomputable def combHeight {n : ℕ} (r a b x : Fin n) : ℝ :=
  if x = r then 2 else if x = a ∨ x = b then 1
  else 1 + ((x.val : ℝ)+1)/((n : ℝ)+1)

noncomputable def combFamily (n : ℕ) : Family (Fin n) :=
  fun r a b x y => max (combHeight r a b x) (combHeight r a b y)

theorem interior_height {n : ℕ} (x : Fin n) :
    1 < 1+((x.val : ℝ)+1)/((n : ℝ)+1) ∧
      1+((x.val : ℝ)+1)/((n : ℝ)+1) < 2 := by
  have hn : 0 < (n : ℝ)+1 := by positivity
  have hx₀ : 0 < (x.val : ℝ)+1 := by positivity
  have hxcast : (x.val : ℝ) < (n : ℝ) := by exact_mod_cast x.isLt
  have hx₁ : (x.val : ℝ)+1 < (n : ℝ)+1 := by linarith
  have hp := div_pos hx₀ hn
  have hq := (div_lt_one hn).mpr hx₁
  constructor <;> linarith

theorem comb_height_bounds {n : ℕ} (r a b x : Fin n) :
    1 ≤ combHeight r a b x ∧ combHeight r a b x ≤ 2 := by
  unfold combHeight
  split_ifs
  · constructor <;> norm_num
  · constructor <;> norm_num
  · have h := interior_height x
    constructor <;> linarith

theorem comb_height_root {n : ℕ} (r a b : Fin n) : combHeight r a b r = 2 := by
  simp [combHeight]

theorem comb_height_cherry {n : ℕ} {r a b : Fin n} (h : Active r a b) :
    combHeight r a b a = 1 ∧ combHeight r a b b = 1 := by
  constructor
  · simp [combHeight, Ne.symm h.1]
  · simp [combHeight, Ne.symm h.2.1]

theorem comb_height_interior {n : ℕ} (r a b x : Fin n)
    (hxr : x ≠ r) (hxa : x ≠ a) (hxb : x ≠ b) :
    1 < combHeight r a b x ∧ combHeight r a b x < 2 := by
  simpa [combHeight, hxr, hxa, hxb] using interior_height x

theorem comb_height_injective {n : ℕ} (r a b x y : Fin n)
    (hxr : x ≠ r) (hxa : x ≠ a) (hxb : x ≠ b)
    (hyr : y ≠ r) (hya : y ≠ a) (hyb : y ≠ b)
    (heq : combHeight r a b x = combHeight r a b y) : x = y := by
  have hn : (n : ℝ)+1 ≠ 0 := by positivity
  simp only [combHeight, if_neg hxr, if_neg hyr,
    if_neg (not_or.mpr ⟨hxa,hxb⟩), if_neg (not_or.mpr ⟨hya,hyb⟩)] at heq
  have hh : ((x.val : ℝ)+1)/((n : ℝ)+1) =
      ((y.val : ℝ)+1)/((n : ℝ)+1) := by linarith
  have he : (x.val : ℝ)+1 = (y.val : ℝ)+1 := (div_left_inj₀ hn).mp hh
  apply Fin.ext
  have hv : (x.val : ℝ) = (y.val : ℝ) := by linarith
  exact_mod_cast hv

theorem max_height_ultrametric {X : Type*} (h : X → ℝ) :
    Ultrametric (fun x y => max (h x) (h y)) := by
  constructor
  · intro a b
    exact max_comm _ _
  · intro a b c _ _ _
    apply max_le
    · exact (le_max_left (h a) (h c)).trans (le_max_left _ _)
    · exact (le_max_left (h b) (h c)).trans (le_max_right _ _)

theorem comb_ultrametric (n : ℕ) (r a b : Fin n) :
    Ultrametric (combFamily n r a b) := max_height_ultrametric _

theorem comb_extremes (n : ℕ) :
    Extremes (combFamily n) (fun _ _ _ => 1) (fun _ _ _ => 2) := by
  constructor
  · intro r a b _ x y _
    exact (comb_height_bounds r a b x).1.trans (le_max_left _ _)
  · intro r a b _ x y _
    exact max_le (comb_height_bounds r a b x).2 (comb_height_bounds r a b y).2
  · intro r a b h
    rcases comb_height_cherry h with ⟨ha,hb⟩
    simp only [combFamily, ha, hb, max_self]
  · intro r a b _ x _
    have hx := (comb_height_bounds r a b x).2
    simp only [combFamily, comb_height_root, max_eq_left hx]

theorem unit_error_zero {X : Type*} [Fintype X] :
    coefficientError (fun _ _ _ : X => 1) (fun _ _ _ => 1) (fun _ _ _ => 2) = 0 := by
  have hz : |2 * (1 : ℝ) * (2 - 1) - 2| = 0 := by norm_num
  simp only [coefficientError, hz, tripleSum, ite_self, Finset.sum_const_zero]

theorem explicit_gap (n : ℕ) [Nontrivial (Fin n)] (v : Array (Fin n))
    (hs : Symmetric v) :
    objective (combFamily n) (fun _ _ _ => 1) (fun _ _ => 0) + oscillation v/3 ≤
      objective (combFamily n) (fun _ _ _ => 1) v := by
  have h := robust_gap (combFamily n) (fun _ _ _ => 1) (fun _ _ _ => 2)
    (fun _ _ _ => 1) (comb_extremes n) (fun _ _ _ _ => by norm_num) v hs
  rw [unit_error_zero] at h
  nlinarith

theorem explicit_unique_star (n : ℕ) [Nontrivial (Fin n)] (v : Array (Fin n))
    (hs : Symmetric v)
    (hbest : objective (combFamily n) (fun _ _ _ => 1) v ≤
      objective (combFamily n) (fun _ _ _ => 1) (fun _ _ => 0)) :
    ∃ c : ℝ, ∀ a b, a ≠ b → v a b = c := by
  exact unique_star (combFamily n) (fun _ _ _ => 1) (fun _ _ _ => 2)
    (fun _ _ _ => 1) (comb_extremes n) (fun _ _ _ _ => by norm_num)
    (by rw [unit_error_zero]; norm_num) v hs hbest

end StickyStar
