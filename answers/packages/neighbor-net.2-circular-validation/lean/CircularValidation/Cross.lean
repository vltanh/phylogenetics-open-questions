module

public import CircularValidation.Mass

set_option autoImplicit false

@[expose] public section

namespace CircularValidation
noncomputable section
open Finset
open scoped Classical

variable {n : ℕ} {d o f : Distance n} {p q u v : Chord n} {x y a b c e : Fin n}
  {ε η : ℝ} {t : Quartet n} {w z : Chord n → ℝ}


lemma gap_form (d : Distance n) (t : Quartet n) :
    gap d t =
      max (firstSum d t) (max (diagonal d t) (thirdSum d t)) -
      max (min (firstSum d t) (diagonal d t))
        (max (min (firstSum d t) (thirdSum d t)) (min (diagonal d t) (thirdSum d t))) :=
  rfl

lemma gap_nn (d : Distance n) (t : Quartet n) : 0 ≤ gap d t := by
  rw [gap_form]
  exact sub_nonneg.mpr (max_le ((min_le_left _ _).trans (le_max_left _ _))
    (max_le ((min_le_left _ _).trans (le_max_left _ _))
      (((min_le_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _))))

lemma diag_top (h : firstSum d t ≤ diagonal d t) (k : thirdSum d t ≤ diagonal d t) :
    gap d t = min (diagonal d t - firstSum d t) (diagonal d t - thirdSum d t) := by
  rw [gap_form,max_eq_left k,max_eq_right h,min_eq_left h,min_eq_right k,
    max_eq_right (min_le_right _ _)]
  rcases le_total (firstSum d t) (thirdSum d t) with f|f
  · rw [max_eq_right f,min_eq_right (by linarith)]
  · rw [max_eq_left f,min_eq_left (by linarith)]

lemma gap_cycle (h : ∀ p ∈ chords n, 0 ≤ w p) (e : alternate t.a t.c t.b t.e) :
    gap (reconstruct w) t = 2 * min (total w (ll t)) (total w (rr t)) := by
  obtain ⟨l,r⟩ := total_diff w t
  have y : total w (mm t) = 0 := total_zero _ (no_side e)
  rw [y,sub_zero] at l r
  rw [diag_top (by linarith [total_nn h (ll t)]) (by linarith [total_nn h (rr t)]),l,r]
  rcases le_total (total w (ll t)) (total w (rr t)) with m|m
  · rw [min_eq_left m,min_eq_left (by linarith)]
  · rw [min_eq_right m,min_eq_right (by linarith)]

lemma witness_dir (h : ∀ p ∈ chords n, 0 ≤ w p)
    (d : p.1 < q.1) (a : q.1 < p.2) (b : p.2 < q.2) :
    (witness p q).distinct ∧
      2 * min (w p) (w q) ≤ gap (reconstruct w) (witness p q) := by
  obtain ⟨g,u,v,j⟩ := witness_pattern d a b
  rw [witness,ite_eq_left d]
  refine ⟨g,?_⟩
  rw [gap_cycle h j]
  exact mul_le_mul_of_nonneg_left (min_le_min
    (le_total_of h (chord_iff.mpr (d.trans a)) u)
    (le_total_of h (chord_iff.mpr (a.trans b)) v)) (by norm_num)

/-- `lem:witness` An alternating pair contributes to opposite quartet patterns. -/
theorem Proof.crossing_quartet_lower_bound {n : ℕ} (d : Distance n) (hc : circular d)
    (p q : Chord n) (hp : p ∈ chords n) (hq : q ∈ chords n) (hx : crossing p q) :
    (witness p q).distinct ∧
      2 * min (coefficient d p) (coefficient d q) ≤ gap d (witness p q) := by
  obtain ⟨w,t,rfl⟩ := hc
  rw [coefficient_rec _ hp,coefficient_rec _ hq]
  rcases hx with ⟨d,a,b⟩|⟨d,a,b⟩
  · exact witness_dir t d a b
  · have y : witness p q = witness q p := by simp [witness,d,d.asymm]
    rw [y,min_comm]
    exact witness_dir t d a b

lemma crossing_from_gap (h : ∀ p ∈ chords n, 0 ≤ w p)
    (e : gap (reconstruct w) t ≠ 0) :
    ∃ p ∈ chords n, ∃ q ∈ chords n, crossing p q ∧ 0 < w p ∧ 0 < w q := by
  have a := total_nn h (ll t)
  have b := total_nn h (mm t)
  have c := total_nn h (rr t)
  by_cases d : 0 < total w (ll t)
  · obtain ⟨p,i,x,f⟩ := total_pos w d
    by_cases k : 0 < total w (mm t)
    · obtain ⟨q,j,y,g⟩ := total_pos w k
      exact ⟨p,i,q,j,has_cross f g,x,y⟩
    by_cases k' : 0 < total w (rr t)
    · obtain ⟨q,j,y,g⟩ := total_pos w k'
      have f' : side (inside p) t.a t.b t.e t.c := by unfold ll side at *; tauto
      exact ⟨p,i,q,j,has_cross f' g,x,y⟩
    obtain ⟨l,r⟩ := total_diff w t
    apply False.elim
    apply e
    rw [diag_top (by linarith) (by linarith),min_eq_right (by linarith)]
    linarith
  by_cases j : 0 < total w (mm t)
  · obtain ⟨p,i,x,g⟩ := total_pos w j
    by_cases k : 0 < total w (rr t)
    · obtain ⟨q,l,y,f⟩ := total_pos w k
      have g' : side (inside p) t.a t.c t.e t.b := by unfold mm side at *;tauto
      exact ⟨p,i,q,l,has_cross g' (rr_swap f),x,y⟩
    obtain ⟨l,r⟩ := total_diff w t
    apply False.elim
    apply e
    have y : diagonal (reconstruct w) t ≤ thirdSum (reconstruct w) t := by linarith
    have z : firstSum (reconstruct w) t = thirdSum (reconstruct w) t := by linarith
    rw [gap_form,z,max_eq_right y,min_eq_left y,min_eq_right y,min_self,max_self,
      max_eq_left y,max_eq_right y,sub_self]
  obtain ⟨l,r⟩ := total_diff w t
  apply False.elim
  apply e
  rw [diag_top (by linarith) (by linarith),min_eq_left (by linarith)]
  linarith

end
end CircularValidation
