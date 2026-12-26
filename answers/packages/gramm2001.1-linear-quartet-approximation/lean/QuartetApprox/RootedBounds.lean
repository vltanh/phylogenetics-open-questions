module
public import QuartetApprox.Backbone
public import QuartetApprox.ProfileRequests
@[expose] public section
namespace QuartetApprox

theorem score_le_choose (arity n : Nat) (data : Profile) (t : Tree Nat) :
    score arity n data t≤ n.choose arity := by
  have h := List.length_filter_le (fun q => tag t q != data q) (choose arity (List.range n))
  simpa only [score,choose_length,List.length_range] using h

theorem rooted_score_bound (n : Nat) (data : Profile) (t : Tree Nat) :
    (score 3 n data t : ℚ)≤(n:ℚ)^3/6 := by
  have hs : (score 3 n data t : ℚ)≤ n.choose 3 := by exact_mod_cast score_le_choose 3 n data t
  have hc := Nat.choose_le_pow_div (α := ℚ) 3 n
  norm_num at hc
  exact hs.trans hc

theorem high_error_branch (m g : Nat) (data : Profile) (T : Tree Nat)
    (ε C : ℚ) (pos : 0<ε) (density : C*(m:ℚ)^2≤ g) (scale : 1/6≤ε*C) :
    (score 3 m data T : ℚ)≤ε*m*g := by
  have hscore := rooted_score_bound m data T
  have hscaled := mul_le_mul_of_nonneg_left density (show (0:ℚ)≤ε*m by positivity)
  have hscale := mul_le_mul_of_nonneg_right scale (show (0:ℚ)≤(m:ℚ)^3 by positivity)
  nlinarith

/-- A fixed source backbone parameter makes every allowed attachment group
small enough for the requested rooted linear coefficient. -/
theorem backbone_group_coefficient (m b k : Nat) (hb : 0< b) (hm : 2*b≤ m)
    (ε : ℚ) (coefficient : 8≤ε*b) (group : k≤4*((m+b-1)/b)) :
    (k:ℚ)≤ε*m := by
  have hdiv : ((m+b-1)/b)*b≤ m+b :=
    (Nat.div_mul_le_self (m+b-1) b).trans (Nat.sub_le (m+b) 1)
  have hgroup : k*b≤8*m := by nlinarith
  have hg : (k:ℚ)*b≤8*m := by exact_mod_cast hgroup
  have hscaled := mul_le_mul_of_nonneg_right coefficient (show (0:ℚ)≤ m by positivity)
  have hbQ : (0:ℚ)< b := by exact_mod_cast hb
  apply le_of_mul_le_mul_right (a := (b:ℚ)) _ hbQ
  nlinarith

/-- The original backbone error bound yields a fixed correction budget in
the source's low-error regime. -/
theorem correction_budget (m b g bad R : Nat) (hm : 0< m)
    (C : ℚ) (density : (g:ℚ)≤ C*(m:ℚ)^2)
    (rounding : 12*(b:ℚ)^2*C≤ R) (sample : m^2*bad≤12*b^2*g) : bad≤ R := by
  have hs : (m:ℚ)^2*bad≤12*(b:ℚ)^2*g := by exact_mod_cast sample
  have hscaled := mul_le_mul_of_nonneg_left density (show (0:ℚ)≤12*(b:ℚ)^2 by positivity)
  have hmQ : (0:ℚ)< m := by exact_mod_cast hm
  have hcancel : (bad:ℚ)≤12*(b:ℚ)^2*C := by
    apply le_of_mul_le_mul_left (a := (m:ℚ)^2) _ (by positivity)
    nlinarith
  exact_mod_cast hcancel.trans rounding

theorem source_parameters (ε : ℚ) (pos : 0<ε) :
    ∃ (b R : Nat) (C : ℚ), 2≤ b ∧ 8≤ε*b ∧ 1≤ C ∧ 1/6≤ε*C ∧ 12*(b:ℚ)^2*C≤ R := by
  obtain ⟨b,hb⟩ := exists_nat_gt (max (2:ℚ) (8/ε))
  have hb2 : 2≤ b := by
    have h := (le_max_left (2:ℚ) (8/ε)).trans hb.le
    exact_mod_cast h
  have hbε : 8≤ε*b := by
    have hdiv := (le_max_right (2:ℚ) (8/ε)).trans hb.le
    have hmul := (div_le_iff₀ pos).mp hdiv
    simpa only [mul_comm] using hmul
  let C : ℚ := max 1 (1/(6*ε))
  have hC : 1≤ C := le_max_left _ _
  have hεC : 1/6≤ε*C := by
    have hdiv : 1/(6*ε)≤ C := le_max_right _ _
    have hmul := (div_le_iff₀ (show 0<6*ε by positivity)).mp hdiv
    nlinarith
  obtain ⟨R,hR⟩ := exists_nat_ge (12*(b:ℚ)^2*C)
  exact ⟨b,R,C,hb2,hbε,hC,hεC,hR⟩

end QuartetApprox
