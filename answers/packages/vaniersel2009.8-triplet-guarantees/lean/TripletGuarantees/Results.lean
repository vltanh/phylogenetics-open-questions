module
public import TripletGuarantees.Defs
public section
namespace TripletGuarantees
open Finset
open scoped Classical BigOperators

/-- Endpoint bound for the edge-side partition in the limiting optimization. -/
theorem partition_endpoint (beta L w : ℝ) (b : 0 ≤ beta) (xs : List ℝ)
    (nonneg : ∀ x ∈ xs, 0 ≤ x) (sum : xs.sum = w) :
    (xs.map (fun x => beta*x^3-L*x^2/2)).sum ≤ max 0 (beta*w^3-L*w^2/2) := by
  by_cases hw : 0 < w
  · let cap := max 0 (beta*w^2-L*w/2)
    have hcoeff (x : ℝ) (hx : x ∈ xs) : beta*x^3-L*x^2/2 ≤ x * cap := by
      have hx0 := nonneg x hx
      have hxs : x ≤ xs.sum := List.single_le_sum nonneg x hx
      have hxw : x ≤ w := sum ▸ hxs
      have hp : beta * x * (w - x) * w ≥ 0 := by positivity
      have hf : w * (beta*x^2 - L*x/2) ≤ x * (beta*w^2 - L*w/2) := by
        linarith only [show x * (beta*w^2 - L*w/2) - w * (beta*x^2 - L*x/2) =
          beta * x * (w - x) * w by ring, hp]
      have hcap : x * (beta*w^2 - L*w/2) ≤ w * cap := calc
        _ ≤ x * cap := mul_le_mul_of_nonneg_left (le_max_right 0 _) hx0
        _ ≤ w * cap := mul_le_mul_of_nonneg_right hxw (le_max_left 0 _)
      have hg : beta*x^2 - L*x/2 ≤ cap := by
        apply le_of_not_gt
        intro h
        have h' : w * (beta*x^2 - L*x/2) ≤ w * cap := by
          simpa only [mul_comm cap w] using hf.trans hcap
        exact (not_lt_of_ge h') (mul_lt_mul_of_pos_left h hw)
      calc
        _ = x * (beta*x^2 - L*x/2) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hg hx0
    have hsum (ys : List ℝ) (hsub : ∀ x ∈ ys, x ∈ xs) :
        (ys.map (fun x => beta*x^3-L*x^2/2)).sum ≤ ys.sum * cap := by
      induction ys with
      | nil => simp
      | cons x ys ih =>
        simp only [List.map_cons, List.sum_cons, add_mul]
        exact add_le_add (hcoeff x (hsub _ (List.mem_cons_self ..)))
          (ih (fun y hy => hsub _ (List.mem_cons_of_mem _ hy)))
    calc
      _ ≤ xs.sum * cap := hsum xs (fun _ hx => hx)
      _ = _ := by rw [sum]; simp [cap, mul_max_of_nonneg, hw.le]; ring_nf
  · have hzero (x : ℝ) (hx : x ∈ xs) : x = 0 := by
      have hxs : x ≤ xs.sum := List.single_le_sum nonneg x hx
      rw [sum] at hxs
      exact le_antisymm (hxs.trans (le_of_not_gt hw)) (nonneg x hx)
    have hf : (xs.map (fun x => beta*x^3-L*x^2/2)).sum = 0 := by
      apply List.sum_eq_zero
      intro z hz
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hz
      simp [hzero x hx]
    rw [hf]
    exact le_max_left _ _

/-- Explicit evaluation of the recursive two-path expression. -/
theorem rail_at_three : rail 3 (1/5) = 121/183 := by
  norm_num [rail]

/-- Explicit evaluation of the recursive two-path expression. -/
theorem rail_at_four : rail 4 (1/6) = 113/159 := by
  norm_num [rail]

/-- Explicit evaluation of the recursive two-path expression. -/
theorem rail_at_five : rail 5 (1/7) = 379/507 := by
  norm_num [rail]

/-- Arithmetic bound on the rail deficit for the chosen group probabilities. -/
theorem rail_deficit_le (k : ℕ) (hk : 3 ≤ k) : 1 - rail k (1 / ((k : ℝ) + 2)) ≤ 2 / k := by
  have hk' : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hp : (0 : ℝ) < k := by linarith
  have hb : (0 : ℝ) < (k : ℝ) + 2 := by positivity
  have hc : (0 : ℝ) < ((k : ℝ) + 2)^3 - k := by nlinarith [sq_nonneg (k : ℝ), pow_nonneg hp.le 3]
  have hr : 1 - rail k (1 / ((k : ℝ) + 2)) =
      (2 * (k : ℝ)^2 + 6*k + 16/3) / (((k : ℝ) + 2)^3 - k) := by
    simp only [rail, sub_sub_cancel]
    field_simp [hb.ne', hc.ne']
    ring
  rw [hr, div_le_div_iff₀ hc hp]
  nlinarith [sq_nonneg (k : ℝ)]

/-- Arithmetic bound on the missing-resolution contribution from pair peeling. -/
theorem peeled_deficit_ge (k : ℕ) (hk : 3 ≤ k) : 1 / (80 * (k : ℝ)) ≤ peeled k := by
  let s : ℕ := sideBound k
  have hs : 1 ≤ s := by dsimp [s, sideBound]; omega
  have hsk : s ≤ 5*k := by dsimp [s, sideBound]; omega
  have hsr : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hskr : (s : ℝ) ≤ 5 * (k : ℝ) := by exact_mod_cast hsk
  have hk' : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hp : 0 < (4*s).choose 3 := Nat.choose_pos (by omega)
  have hpr : (0 : ℝ) < ((4*s).choose 3 : ℕ) := by exact_mod_cast hp
  unfold peeled
  change 1 / (80 * (k : ℝ)) ≤ (3*(s:ℝ)^2-s)/(3*((4*s).choose 3 : ℝ))
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hc : ((4*s).choose 3 : ℝ) ≤ (4*(s:ℝ))^3 / 6 := by
    have hfac : (Nat.factorial 3 : ℝ) = 6 := by norm_num [Nat.factorial]
    simpa only [Nat.cast_mul, Nat.cast_ofNat, hfac] using
      (Nat.choose_le_pow_div (α := ℝ) 3 (4*s))
  have hn : 2 * (s : ℝ)^2 ≤ 3*(s:ℝ)^2-s := by
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ s by positivity) (sub_nonneg.mpr hsr)]
  calc
    _ ≤ 32 * (s : ℝ)^3 := by nlinarith [hc]
    _ ≤ (2*(s:ℝ)^2) * (80 * (k:ℝ)) := by
      nlinarith [mul_nonneg (sq_nonneg (s:ℝ)) (sub_nonneg.mpr hskr)]
    _ ≤ _ := mul_le_mul_of_nonneg_right hn (by positivity)

/-- The explicit construction and peeling bounds imply the deficit order. -/
theorem deficit_order_of_bounds
    (railBound : ∀ k : ℕ, 3 ≤ k → rail k (1 / ((k : ℝ) + 2)) ≤ tau k)
    (peelBound : ∀ k : ℕ, 3 ≤ k → tau k ≤ 1 - peeled k) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ k : ℕ, 3 ≤ k →
      c/(k:ℝ) ≤ 1-tau k ∧ 1-tau k ≤ C/(k:ℝ) := by
  refine ⟨1/80, 2, by norm_num, by norm_num, fun k hk => ⟨?_, ?_⟩⟩
  · rw [div_div]
    exact (peeled_deficit_ge k hk).trans (by linarith [peelBound k hk])
  · exact (by linarith [railBound k hk] : 1-tau k ≤ 1 - rail k (1 / ((k : ℝ)+2))).trans
      (rail_deficit_le k hk)

/-- The substitution bracket has the stated width for every valid success fraction. -/
theorem finite_bracket_width (m : ℕ) (hm : 3 ≤ m) (f : ℝ) (hlo : 1/3 ≤ f) (hhi : f ≤ 1) :
    0 ≤ f - (((m : ℝ)-2)*f+1)/(m+1) ∧
    f - (((m : ℝ)-2)*f+1)/(m+1) ≤ 2/(m+1) := by
  have hm' : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hp : 0 < (m : ℝ) + 1 := by linarith
  have h : f - (((m : ℝ)-2)*f+1)/(m+1) = (3*f-1)/(m+1) := by
    field_simp
    ring
  rw [h]
  exact ⟨div_nonneg (by linarith) hp.le, div_le_div_of_nonneg_right (by linarith) hp.le⟩

/-- Uniform substitution gives the lower endpoint after solving its recurrence. -/
theorem uniform_substitution (m : ℝ) (hm : 3 ≤ m) (f t : ℝ)
    (h : t = ((m-1)*(m-2)*f+(m-1)+t)/m^2) :
    t = ((m-2)*f+1)/(m+1) := by
  have hm0 : 0 < m := by linarith
  have hden : 0 < m+1 := by linarith
  have hm1 : 0 < m-1 := by linarith
  have hsq : m^2 ≠ 0 := by positivity
  have hmult : t * m^2 = (m-1)*(m-2)*f+(m-1)+t :=
    (eq_div_iff hsq).mp h
  apply (eq_div_iff hden.ne').mpr
  have hzero : (m-1) * (t*(m+1)-((m-2)*f+1)) = 0 := by
    linear_combination hmult
  rcases mul_eq_zero.mp hzero with hleft | hright
  · exact (hm1.ne' hleft).elim
  · linarith

/-- The distinct pairs removed by peeling charge this many missing resolutions. -/
theorem peeling_sum (s : ℕ) :
    (∑ i ∈ range s, (4*(s:ℤ) - 2*(i:ℤ) - 2)) = 3*(s:ℤ)^2-s := by
  have hi : ∀ q : ℕ, (∑ i ∈ range q, 2*(i:ℤ)) = (q:ℤ) * (q-1) := by
    intro q
    induction q with
    | zero => simp
    | succ q ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, hi]
  simp
  ring

/-- The score counts a subset of the supplied triplets. -/
theorem score_le_card (N : Network) (T : Finset Triple) : score N T ≤ T.card := by
  unfold score
  exact Finset.card_filter_le _ _

/-- An upper bound for the score on any fixed nonempty input bounds the full guarantee. -/
theorem tau_le_score_bound (k n : ℕ) (hn : 3 ≤ n) (T : Finset Triple)
    (hT : T ⊆ profile n) (hne : T.Nonempty) (u : ℕ)
    (h : ∀ N, Valid N n k → score N T ≤ u) : tau k ≤ (u : ℝ) / T.card := by
  unfold tau
  apply Real.sSup_le
  · intro p hp
    obtain ⟨N, hN, hscore⟩ := hp.2 n hn T hT hne
    apply (le_div_iff₀ (by exact_mod_cast hne.card_pos)).mpr
    exact hscore.trans (by exact_mod_cast h N hN)
  · positivity

set_option maxRecDepth 10000 in
set_option maxHeartbeats 800000 in
/-- The geometric construction and finite exact extremum imply the level-three interval. -/
theorem level_three_of_bounds (railBound : rail 3 (1/5) ≤ tau 3)
    (scoreBound : ∀ N, Valid N 12 3 → score N (profile 12) ≤ 497) :
    121/183 ≤ tau 3 ∧ tau 3 ≤ 497/660 := by
  refine ⟨rail_at_three ▸ railBound, ?_⟩
  have hcard : (profile 12).card = 660 := by decide
  have hnonempty : (profile 12).Nonempty := Finset.card_pos.mp (by omega)
  have h := tau_le_score_bound 3 12 (by decide) (profile 12) (by rfl) hnonempty 497 scoreBound
  rwa [hcard] at h

/-- Degree counting gives the side bound for a root of outdegree two. -/
theorem generator_side_bound (k r s t : ℕ) (hr : r ≤ k) (hs : s ≤ r)
    (balance : t + 2*r + s = 2 + 2*t + r) :
    t + 2*r + s ≤ 5*k-1 := by omega

end TripletGuarantees
