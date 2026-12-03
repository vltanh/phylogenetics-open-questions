import PatternFPTAS.Defs
noncomputable section
open scoped BigOperators
namespace PatternFPTAS

lemma kernel_nonneg (hu : 0 ≤ u) (hu1 : u ≤ 1) (a b : Fin r) :
    0 ≤ kernel r u a b := by
  have hs : 0 ≤ 1-u := sub_nonneg.mpr hu1
  unfold kernel
  split_ifs <;> positivity

lemma kernel_row (hr : 0 < r) (u : ℝ) (a : Fin r) :
    ∑ b, kernel r u a b = 1 := by
  classical
  have hr0 : (r : ℝ) ≠ 0 := by positivity
  simp only [kernel, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp
  <;> ring

lemma kernel_column (hr : 0 < r) (u : ℝ) (b : Fin r) :
    ∑ a, kernel r u a b = 1 := by
  classical
  have hr0 : (r : ℝ) ≠ 0 := by positivity
  simp only [kernel, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp
  <;> ring

lemma step_nonneg (hu : 0 ≤ u) (hu1 : u ≤ 1)
    (hx : ∀ j a, 0 ≤ x j a) : ∀ j a, 0 ≤ step u x j a := by
  intro j a
  exact Finset.sum_nonneg (fun b _ => mul_nonneg (kernel_nonneg hu hu1 a b) (hx j b))

lemma step_le_one {x : Message k r} (hr : 0 < r) (hu : 0 ≤ u) (hu1 : u ≤ 1)
    (hx : ∀ j a, x j a ≤ 1) : ∀ j a, step u x j a ≤ 1 := by
  intro j a
  calc
    step u x j a ≤ ∑ b, kernel r u a b * 1 := by
      apply Finset.sum_le_sum
      intro b _
      exact mul_le_mul_of_nonneg_left (hx j b) (kernel_nonneg hu hu1 a b)
    _ = 1 := by simp [kernel_row hr]

lemma step_sum (hr : 0 < r) (u : ℝ) (x : Message k r) (j : Fin k) :
    ∑ a, step u x j a = ∑ a, x j a := by
  simp only [step]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, kernel_column hr, one_mul]

lemma prune_bounds (hr : 0 < r) (t : Tree k r) (p : Cfg t)
    (hp : admissible t p) :
    (∀ j a, 0 ≤ prune t p j a ∧ prune t p j a ≤ 1) ∧
      (∀ j, (∑ a, prune t p j a) ≤ 1) := by
  induction t with
  | leaf x =>
      constructor
      · intro j a; simp only [prune]; split_ifs <;> norm_num
      · intro j; simp [prune]
  | fork l r ihl ihr =>
      rcases p with ⟨u,p,v,q⟩
      rcases hp with ⟨hu,hu1,hp,hv,hv1,hq⟩
      rcases ihl p hp with ⟨hL,sL⟩
      rcases ihr q hq with ⟨hR,sR⟩
      have L0 := step_nonneg hu hu1 (fun j a => (hL j a).1)
      have L1 := step_le_one hr hu hu1 (fun j a => (hL j a).2)
      have R0 := step_nonneg hv hv1 (fun j a => (hR j a).1)
      have R1 := step_le_one hr hv hv1 (fun j a => (hR j a).2)
      constructor
      · intro j a
        change 0 ≤ step u (prune l p) j a * step v (prune r q) j a ∧ _ ≤ 1
        exact ⟨mul_nonneg (L0 j a) (R0 j a),
          (mul_le_mul (L1 j a) (R1 j a) (R0 j a) zero_le_one).trans_eq (by ring)⟩
      · intro j
        calc
          (∑ a, prune (.fork l r) (u,p,v,q) j a)
              ≤ ∑ a, step u (prune l p) j a := by
            apply Finset.sum_le_sum
            intro a _
            change step u (prune l p) j a * step v (prune r q) j a ≤ _
            nlinarith [L0 j a,R1 j a]
          _ = ∑ a, prune l p j a := step_sum hr _ _ _
          _ ≤ 1 := sL j

-- TARGET site_upper
/-- The uniform-root contribution gives a genuine positive lower bound on loss. -/
theorem site_upper (hr : 0 < r) (t : Tree k r) (p : Cfg t)
    (hp : admissible t p) (j : Fin k) : site t p j ≤ 1 / r := by
  exact div_le_div_of_nonneg_right ((prune_bounds hr t p hp).2 j) (by positivity)

lemma eta_bounds (hH : 2 ≤ H) : 0 < eta H ∧ eta H ≤ 1/2 := by
  have hp : (0 : ℝ) < H := by exact_mod_cast (show 0 < H by omega)
  constructor
  · exact one_div_pos.mpr hp
  · exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hH)

lemma grid_bounds (hH : 2 ≤ H) (hg : g ∈ edgeGrid H) :
    eta H ≤ g ∧ g ≤ 1 := by
  classical
  rcases Finset.mem_image.mp hg with ⟨z,hz,rfl⟩
  rcases Finset.mem_Icc.mp hz with ⟨hz0,hz1⟩
  have hp : (0 : ℝ) < H := by exact_mod_cast (show 0 < H by omega)
  have hz0' : (H : ℝ) ≤ z := by exact_mod_cast hz0
  have hz1' : (z : ℝ) ≤ (H : ℝ)^2 := by exact_mod_cast hz1
  constructor
  · unfold eta
    apply (le_div_iff₀ (sq_pos_of_pos hp)).2
    field_simp
    exact hz0'
  · exact (div_le_one (sq_pos_of_pos hp)).2 hz1'

lemma round_edge_spec (hH : 2 ≤ H) (hu : 0 ≤ u) (hu1 : u ≤ 1) :
    roundEdge H u ∈ edgeGrid H ∧
    roundEdge H u ≤ smooth H u ∧
    (1-eta H)*smooth H u ≤ roundEdge H u := by
  classical
  have hH0 : (0 : ℝ) < H := by exact_mod_cast (show 0 < H by omega)
  have hHne : (H : ℝ) ≠ 0 := ne_of_gt hH0
  have hs : 0 < (H : ℝ)^2 := sq_pos_of_pos hH0
  rcases eta_bounds hH with ⟨he,he1⟩
  have hslo : eta H ≤ smooth H u := by unfold smooth; nlinarith
  have hshi : smooth H u ≤ 1 := by unfold smooth; nlinarith
  have hs0 : 0 ≤ (H : ℝ)^2 * smooth H u := mul_nonneg hs.le (he.le.trans hslo)
  have hHη : (H : ℝ)^2 * eta H = H := by unfold eta; field_simp <;> ring
  have hfloor0 : H ≤ ⌊(H : ℝ)^2 * smooth H u⌋₊ := by
    apply (Nat.le_floor_iff hs0).2
    calc
      (H : ℝ) = (H : ℝ)^2 * eta H := hHη.symm
      _ ≤ (H : ℝ)^2 * smooth H u := mul_le_mul_of_nonneg_left hslo hs.le
  have hfloor1 : ⌊(H : ℝ)^2 * smooth H u⌋₊ ≤ H^2 := by
    apply Nat.floor_le_of_le
    simpa using mul_le_mul_of_nonneg_left hshi hs.le
  have hf := Nat.floor_le hs0
  have hfu := Nat.lt_floor_add_one ((H : ℝ)^2 * smooth H u)
  have hlo : smooth H u - 1 / (H : ℝ)^2 < roundEdge H u := by
    unfold roundEdge
    apply (lt_div_iff₀ hs).2
    rw [sub_mul, div_mul_cancel₀ _ hs.ne', mul_comm (smooth H u)]
    linarith
  refine ⟨?_,?_,?_⟩
  · exact Finset.mem_image.mpr ⟨_,Finset.mem_Icc.mpr ⟨hfloor0,hfloor1⟩,rfl⟩
  · exact (div_le_iff₀ hs).2 (by simpa only [mul_comm] using hf)
  · have heq : 1/(H : ℝ)^2 = eta H * eta H := by unfold eta; field_simp <;> ring
    have hm := mul_le_mul_of_nonneg_left hslo he.le
    rw [← heq] at hm
    nlinarith

lemma kernel_smooth (H : ℕ) (u : ℝ) (a b : Fin r) :
    kernel r (smooth H u) a b =
      (1-eta H)*kernel r u a b + eta H / r := by
  unfold kernel smooth
  split_ifs <;> ring

-- TARGET grid_kernel_domination
/-- A finite rational branch grid approximates every legal transition matrix. -/
theorem grid_kernel_domination (hr : 0 < r) (hH : 2 ≤ H)
    (hu : 0 ≤ u) (hu1 : u ≤ 1) (a b : Fin r) :
    (1-eta H)^2 * kernel r u a b ≤ kernel r (roundEdge H u) a b := by
  rcases round_edge_spec hH hu hu1 with ⟨hg,hgu,hug⟩
  rcases eta_bounds hH with ⟨he,he1⟩
  have hg0 := (he.le.trans (grid_bounds hH hg).1)
  have hg1 := (grid_bounds hH hg).2
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hs0 : 0 ≤ smooth H u := by
    unfold smooth
    exact add_nonneg he.le (mul_nonneg (by linarith) hu)
  have hs1 : smooth H u ≤ 1 := by unfold smooth; nlinarith
  have hfac : 0 ≤ 1-eta H := by linarith
  have hfac1 : 1-eta H ≤ 1 := by linarith
  have hstep : (1-eta H)*kernel r (smooth H u) a b ≤
      kernel r (roundEdge H u) a b := by
    by_cases hab : a=b
    · have hrec : 0 ≤ 1-1/(r : ℝ) := by
        have h := one_div_le_one_div_of_le zero_lt_one hr1
        linarith
      have hmono : kernel r (smooth H u) a b ≤ kernel r (roundEdge H u) a b := by
        have hm := mul_nonneg (sub_nonneg.mpr hgu) hrec
        simp only [kernel, if_pos hab, div_eq_mul_inv, one_mul] at hm ⊢
        nlinarith only [hm]
      exact (mul_le_of_le_one_left (kernel_nonneg hs0 hs1 a b) hfac1).trans hmono
    · simp only [kernel, if_neg hab, zero_add]
      exact (mul_div_assoc _ _ _).symm.trans_le
        (div_le_div_of_nonneg_right hug hr0.le)
  have hη : 0 ≤ eta H / r := by positivity
  rw [kernel_smooth] at hstep
  calc
    (1-eta H)^2 * kernel r u a b = (1-eta H)*((1-eta H)*kernel r u a b) := by ring
    _ ≤ (1-eta H)*((1-eta H)*kernel r u a b + eta H / r) :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hη) hfac
    _ ≤ _ := hstep

lemma step_domination (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hu : 0 ≤ u) (hu1 : u ≤ 1)
    {x y : Message k r} (hy : ∀ j a, 0 ≤ y j a)
    (hm : ∀ a b, d * kernel r v a b ≤ kernel r u a b)
    (hx : dominates c x y) : dominates (d*c) (step u x) (step v y) := by
  intro j a
  calc
    d*c*step v y j a = ∑ b, d*kernel r v a b*(c*y j b) := by
      simp [step,Finset.mul_sum]; ring
    _ ≤ ∑ b, kernel r u a b*x j b := by
      apply Finset.sum_le_sum
      intro b _
      exact mul_le_mul (hm a b) (hx j b) (mul_nonneg hc (hy j b))
        (kernel_nonneg hu hu1 a b)
    _ = step u x j a := rfl

lemma rounded_on_grid (hH : 2 ≤ H) (t : Tree k r) (p : Cfg t)
    (hp : admissible t p) : onGrid H t (rounded H t p) := by
  induction t with
  | leaf x => trivial
  | fork l r ihl ihr =>
      rcases p with ⟨u,p,v,q⟩
      rcases hp with ⟨hu,hu1,hp,hv,hv1,hq⟩
      exact ⟨(round_edge_spec hH hu hu1).1,ihl p hp,
        (round_edge_spec hH hv hv1).1,ihr q hq⟩

lemma grid_admissible (hH : 2 ≤ H) (t : Tree k r) (p : Cfg t)
    (hp : onGrid H t p) : admissible t p := by
  induction t with
  | leaf x => trivial
  | fork l r ihl ihr =>
      rcases p with ⟨u,p,v,q⟩
      rcases hp with ⟨hu,hp,hv,hq⟩
      rcases grid_bounds hH hu with ⟨hu0,hu1⟩
      rcases grid_bounds hH hv with ⟨hv0,hv1⟩
      exact ⟨(eta_bounds hH).1.le.trans hu0,hu1,ihl p hp,
        (eta_bounds hH).1.le.trans hv0,hv1,ihr q hq⟩

-- TARGET rounded_pruning_domination
theorem rounded_pruning_domination (hr : 0 < r) (hH : 2 ≤ H)
    (t : Tree k r) (p : Cfg t) (hp : admissible t p) :
    dominates ((1-eta H)^(2*edges t)) (prune t (rounded H t p)) (prune t p) := by
  induction t with
  | leaf x => simp [dominates,prune,rounded,edges]
  | fork l r ihl ihr =>
      rcases p with ⟨u,p,v,q⟩
      rcases hp with ⟨hu,hu1,hp,hv,hv1,hq⟩
      have hL := ihl p hp
      have hR := ihr q hq
      have hLp := (prune_bounds hr l p hp).1
      have hRp := (prune_bounds hr r q hq).1
      have hgu := grid_bounds hH (round_edge_spec hH hu hu1).1
      have hgv := grid_bounds hH (round_edge_spec hH hv hv1).1
      have hη := eta_bounds hH
      have ha : 0 ≤ 1-eta H := by linarith
      have DL := step_domination (pow_nonneg ha _) (sq_nonneg _)
        (hη.1.le.trans hgu.1) hgu.2 (fun j a => (hLp j a).1)
        (grid_kernel_domination hr hH hu hu1) hL
      have DR := step_domination (pow_nonneg ha _) (sq_nonneg _)
        (hη.1.le.trans hgv.1) hgv.2 (fun j a => (hRp j a).1)
        (grid_kernel_domination hr hH hv hv1) hR
      have RL := step_nonneg hu hu1 (fun j a => (hLp j a).1)
      have RR := step_nonneg hv hv1 (fun j a => (hRp j a).1)
      intro j a
      have hleft0 : 0 ≤ step (roundEdge H u) (prune l (rounded H l p)) j a :=
        (mul_nonneg (mul_nonneg (sq_nonneg _) (pow_nonneg ha _)) (RL j a)).trans (DL j a)
      have hh := mul_le_mul (DL j a) (DR j a)
        (mul_nonneg (mul_nonneg (sq_nonneg _) (pow_nonneg ha _)) (RR j a)) hleft0
      change (1-eta H)^(2*(edges l+edges r+2)) *
        (step u (prune l p) j a * step v (prune r q) j a) ≤
        step (roundEdge H u) (prune l (rounded H l p)) j a *
          step (roundEdge H v) (prune r (rounded H r q)) j a
      convert hh using 1 <;> simp only [Nat.mul_add, pow_add, pow_mul] <;> ring

end PatternFPTAS
