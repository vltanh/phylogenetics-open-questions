import OpenBookHull.OrthantDefs

/-! Finite stabilization of positive affine boundary networks.
-/

noncomputable section
namespace OpenBookHull

/-- Unfolding two right-angle cells gives a positive affine reciprocal map. -/
theorem reciprocal_boundary_update (c d r : ℝ) (hc : 0 < c) (hd : 0 < d)
    (hr : 0 < r) :
    (d * r / (c + r))⁻¹ = (c / d) * r⁻¹ + 1 / d := by
  field_simp [ne_of_gt hc, ne_of_gt hd, ne_of_gt hr, ne_of_gt (add_pos hc hr)]
  <;> ring

theorem two_step_affine_formula (c d c' d' x : ℝ) (hd : 0 < d) (hc' : 0 < c') :
    (d' / c') * ((c / d) * x + 1 / d) + 1 / c' =
      (c * d' / (d * c')) * x + (d + d') / (d * c') := by
  field_simp [ne_of_gt hd, ne_of_gt hc']
  <;> ring

/-- A nonincreasing positive affine step has a positive attracting fixed point
below its output. No limiting argument is used in this inequality. -/
theorem affine_fixed_le_of_nonincrease (a b x : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hx : 0 < x) (h : a * x + b ≤ x) :
    a < 1 ∧ b / (1 - a) ≤ a * x + b := by
  have ha1 : a < 1 := by
    by_contra hnot
    have hax : x ≤ a * x := by nlinarith
    linarith
  refine ⟨ha1, (div_le_iff₀ (sub_pos.mpr ha1)).2 ?_⟩
  have hprod := mul_nonneg (le_of_lt ha) (sub_nonneg.mpr h)
  nlinarith

/-- Both possible original-pair crossing formulas dominate a nonincreasing
composition. Which formula is present is decided by the triangle-free link. -/
theorem two_step_crossing_dominates (c d c' d' x : ℝ)
    (hc : 0 < c) (hd : 0 < d) (hc' : 0 < c') (hd' : 0 < d') (hx : 0 < x)
    (h : (c * d' / (d * c')) * x + (d + d') / (d * c') ≤ x) :
    c * d' < d * c' ∧
    (d + d') / (d * c' - c * d') ≤
      (c * d' / (d * c')) * x + (d + d') / (d * c') ∧
    (d + d') / (c * d' + d * c') ≤
      (c * d' / (d * c')) * x + (d + d') / (d * c') := by
  have hden : 0 < d * c' := mul_pos hd hc'
  have ha : 0 < c * d' / (d * c') := div_pos (mul_pos hc hd') hden
  have hb : 0 < (d + d') / (d * c') := div_pos (add_pos hd hd') hden
  obtain ⟨ha1, hfix⟩ := affine_fixed_le_of_nonincrease _ _ x ha hb hx h
  have hcross : c * d' < d * c' := (div_lt_one hden).mp ha1
  have hminus : 0 < d * c' - c * d' := sub_pos.mpr hcross
  have hidentity : ((d + d') / (d * c')) / (1 - c * d' / (d * c')) =
      (d + d') / (d * c' - c * d') := by
    field_simp [ne_of_gt hden, ne_of_gt hminus, ne_of_gt (sub_pos.mpr ha1)]
    <;> ring
  rw [hidentity] at hfix
  refine ⟨hcross, hfix, le_trans ?_ hfix⟩
  have hplus : 0 < c * d' + d * c' := add_pos (mul_pos hc hd') hden
  apply (div_le_div_iff₀ hplus hminus).2
  have hprod := mul_nonneg (le_of_lt (add_pos hd hd'))
    (le_of_lt (mul_pos hc hd'))
  nlinarith

/-- A contracting return lies between its input and its fixed seed. This
handles both inner and outer extrema when only two rays are occupied. -/
theorem affine_return_between_seed (a b x : ℝ) (ha : 0 < a) (ha1 : a < 1) :
    min x (b / (1 - a)) ≤ a * x + b ∧
      a * x + b ≤ max x (b / (1 - a)) := by
  let s := b / (1 - a)
  have hs : (1 - a) * s = b := by
    dsimp [s]
    field_simp [ne_of_gt (sub_pos.mpr ha1)]
    <;> ring
  by_cases hxs : x ≤ s
  · rw [min_eq_left hxs, max_eq_right hxs]
    have h₁ := mul_nonneg (le_of_lt ha) (sub_nonneg.mpr hxs)
    have h₂ := mul_nonneg (le_of_lt (sub_pos.mpr ha1)) (sub_nonneg.mpr hxs)
    constructor <;> change _ ≤ _ <;> nlinarith
  · have hsx : s ≤ x := le_of_not_ge hxs
    rw [min_eq_right hsx, max_eq_left hsx]
    have h₁ := mul_nonneg (le_of_lt ha) (sub_nonneg.mpr hsx)
    have h₂ := mul_nonneg (le_of_lt (sub_pos.mpr ha1)) (sub_nonneg.mpr hsx)
    constructor <;> change _ ≤ _ <;> nlinarith

variable {V E I : Type*} (G : AffineNetwork V E I)

lemma affine_walk_pos {n : ℕ} {v : V} {x : ℝ} (h : AffineWalk G n v x) : 0 < x := by
  induction h with
  | seed i => exact G.seed_pos i
  | step e h ih => exact add_pos (mul_pos (G.slope_pos e) ih) (G.offset_pos e)

lemma affine_walk_cases {n : ℕ} {v : V} {x : ℝ} (h : AffineWalk G n v x) :
    (∃ i, n = 0 ∧ v = G.seedVertex i ∧ x = G.seedValue i) ∨
    (∃ e k y, n = k + 1 ∧ v = G.dst e ∧ x = affineEval G e y ∧
      AffineWalk G k (G.src e) y) := by
  cases h with
  | seed i => exact Or.inl ⟨i, rfl, rfl, rfl⟩
  | step e h => exact Or.inr ⟨e, _, _, rfl, rfl, rfl, h⟩

/-- In a two-ray return network, every walk is bounded on both sides by
attained seed-or-one-step values at its final vertex. This supplies both
inner and outer endpoint attainment in the origin-absent geometric case. -/
theorem affine_two_ray_extreme_domination (hreturn : TwoStepReturnSeeds G)
    {n : ℕ} {v : V} {x : ℝ} (hwalk : AffineWalk G n v x) :
    (∃ k y, k ≤ 1 ∧ AffineWalk G k v y ∧ y ≤ x) ∧
    (∃ k y, k ≤ 1 ∧ AffineWalk G k v y ∧ x ≤ y) := by
  have H : ∀ n : ℕ, ∀ v x, AffineWalk G n v x →
      (∃ k y, k ≤ 1 ∧ AffineWalk G k v y ∧ y ≤ x) ∧
      (∃ k y, k ≤ 1 ∧ AffineWalk G k v y ∧ x ≤ y) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro v x hw
      by_cases hn : n ≤ 1
      · exact ⟨⟨n, x, hn, hw, le_rfl⟩, ⟨n, x, hn, hw, le_rfl⟩⟩
      · rcases affine_walk_cases G hw with hs | ⟨f, k, y, hn₁, hv, hx, hpre⟩
        · obtain ⟨i, hi, hvi, hxi⟩ := hs
          omega
        · rcases affine_walk_cases G hpre with hs | ⟨e, l, z, hn₂, hsrc, hy, hprefix⟩
          · obtain ⟨i, hi, hvi, hxi⟩ := hs
            omega
          · obtain ⟨i, hseed, hback, hbetween⟩ := hreturn e f hsrc.symm
            have hl : l < n := by omega
            obtain ⟨⟨a, lo, ha, hlo, hlole⟩, ⟨b, up, hb, hup, hleup⟩⟩ :=
              ih l hl (G.src e) z hprefix
            have hvertex : v = G.src e := hv.trans hback
            have houtput : x = affineEval G f (affineEval G e z) := by rw [hx, hy]
            have hs : AffineWalk G 0 v (G.seedValue i) := by
              simpa [hseed, ← hv] using (AffineWalk.seed (G := G) i)
            obtain ⟨hmin, hmax⟩ := hbetween z
            rw [← houtput] at hmin hmax
            constructor
            · rcases min_le_iff.mp hmin with hzx | hsx
              · exact ⟨a, lo, ha, hvertex.symm ▸ hlo, le_trans hlole hzx⟩
              · exact ⟨0, G.seedValue i, by omega, hs, hsx⟩
            · rcases le_max_iff.mp hmax with hxz | hxs
              · exact ⟨b, up, hb, hvertex.symm ▸ hup, le_trans hxz hleup⟩
              · exact ⟨0, G.seedValue i, by omega, hs, hxs⟩
  exact H n v x hwalk

lemma affine_values_bdd (v : V) : BddBelow (affineValues G v) := by
  refine ⟨0, ?_⟩
  rintro x ⟨n, hx⟩
  exact le_of_lt (affine_walk_pos G hx)

lemma affine_inf_nonneg (hne : ∀ v, (affineValues G v).Nonempty) (v : V) :
    0 ≤ affineInf G v := by
  apply le_csInf (hne v)
  rintro x ⟨n, hx⟩
  exact le_of_lt (affine_walk_pos G hx)

lemma affine_inf_le_walk {n : ℕ} {v : V} {x : ℝ} (h : AffineWalk G n v x) :
    affineInf G v ≤ x :=
  csInf_le (affine_values_bdd G v) ⟨n, h⟩

/-- Finite seed/edge inequalities plus an attaining walk certify exact outer
reciprocal endpoints independently of the relaxation implementation. -/
theorem affine_attained_certificate_sound (z : V → ℝ)
    (hseed : ∀ i, z (G.seedVertex i) ≤ G.seedValue i)
    (hedge : ∀ e, z (G.dst e) ≤ affineEval G e (z (G.src e)))
    (hwitness : ∀ v, ∃ n, AffineWalk G n v (z v)) (v : V) :
    affineInf G v = z v := by
  have hbound : ∀ n v x, AffineWalk G n v x → z v ≤ x := by
    intro n v x h
    induction h with
    | seed i => exact hseed i
    | step e h ih =>
      apply le_trans (hedge e)
      exact add_le_add_left (mul_le_mul_of_nonneg_left ih
        (le_of_lt (G.slope_pos e))) _
  obtain ⟨n, hn⟩ := hwitness v
  apply le_antisymm (affine_inf_le_walk G hn)
  apply le_csInf (s := affineValues G v) ⟨z v, n, hn⟩
  rintro y ⟨m, hy⟩
  exact hbound m v y hy

lemma affine_inf_le_seed (i : I) : affineInf G (G.seedVertex i) ≤ G.seedValue i :=
  affine_inf_le_walk G (AffineWalk.seed i)

lemma affine_inf_le_update (hne : ∀ v, (affineValues G v).Nonempty) (e : E) :
    affineInf G (G.dst e) ≤ affineEval G e (affineInf G (G.src e)) := by
  by_contra hnot
  have hgap : affineInf G (G.src e) <
      (affineInf G (G.dst e) - G.offset e) / G.slope e := by
    apply (lt_div_iff₀ (G.slope_pos e)).2
    dsimp [affineEval] at hnot
    nlinarith
  obtain ⟨y, ⟨n, hy⟩, hylt⟩ := exists_lt_of_csInf_lt (hne (G.src e)) hgap
  have hlo := affine_inf_le_walk G (AffineWalk.step e hy)
  have hmul := (lt_div_iff₀ (G.slope_pos e)).mp hylt
  dsimp [affineEval] at hlo
  nlinarith

lemma affine_candidates_finite [instFintypeE : Fintype E] [instFintypeI : Fintype I] (v : V) :
    (affineCandidates G v).Finite := by
  apply ((Set.finite_range G.seedValue).union
    (Set.finite_range (fun e => affineEval G e (affineInf G (G.src e))))).subset
  rintro x (⟨i, hi, hxi⟩ | ⟨e, he, hxe⟩)
  · exact Or.inl ⟨i, hxi.symm⟩
  · exact Or.inr ⟨e, hxe.symm⟩

lemma affine_candidates_nonempty (hne : ∀ v, (affineValues G v).Nonempty) (v : V) :
    (affineCandidates G v).Nonempty := by
  obtain ⟨x, n, hx⟩ := hne v
  cases hx with
  | seed i => exact ⟨G.seedValue i, Or.inl ⟨i, rfl, rfl⟩⟩
  | step e h => exact ⟨affineEval G e (affineInf G (G.src e)),
      Or.inr ⟨e, rfl, rfl⟩⟩

/-- Bellman's finite minimum is proved from the inductively defined walk set;
it is not supplied as an optimizer assumption. -/
theorem affine_bellman_minimum [instFintypeE : Fintype E] [instFintypeI : Fintype I]
    (hne : ∀ v, (affineValues G v).Nonempty) (v : V) :
    affineInf G v ∈ affineCandidates G v ∧
      ∀ y ∈ affineCandidates G v, affineInf G v ≤ y := by
  have hbelow : ∀ y ∈ affineCandidates G v, affineInf G v ≤ y := by
    rintro y (⟨i, hi, rfl⟩ | ⟨e, he, rfl⟩)
    · simpa [hi] using affine_inf_le_seed G i
    · simpa [he] using affine_inf_le_update G hne e
  obtain ⟨m, hm, hmin⟩ := Set.exists_min_image (affineCandidates G v) id
    (affine_candidates_finite G v) (affine_candidates_nonempty G hne v)
  have hmle : m ≤ affineInf G v := by
    apply le_csInf (hne v)
    rintro y ⟨n, hy⟩
    cases hy with
    | seed i => exact hmin _ (Or.inl ⟨i, rfl, rfl⟩)
    | @step e n x h =>
      have hfirst := hmin _ (Or.inr ⟨e, rfl, rfl⟩)
      have hsource := affine_inf_le_walk G h
      have hmono : affineEval G e (affineInf G (G.src e)) ≤ affineEval G e x := by
        dsimp [affineEval]
        exact add_le_add_left (mul_le_mul_of_nonneg_left hsource
          (le_of_lt (G.slope_pos e))) _
      exact le_trans hfirst hmono
  have heq : m = affineInf G v := le_antisymm hmle (hbelow m hm)
  exact ⟨heq ▸ hm, hbelow⟩

lemma affine_inf_pos [instFintypeE : Fintype E] [instFintypeI : Fintype I]
    (hne : ∀ v, (affineValues G v).Nonempty) (v : V) : 0 < affineInf G v := by
  rcases (affine_bellman_minimum G hne v).1 with
    ⟨i, hi, heq⟩ | ⟨e, he, heq⟩
  · rw [heq]
    exact G.seed_pos i
  · rw [heq]
    exact add_pos_of_nonneg_of_pos
      (mul_nonneg (le_of_lt (G.slope_pos e)) (affine_inf_nonneg G hne (G.src e)))
      (G.offset_pos e)

lemma affine_bellman_predecessor [instFintypeE : Fintype E] [instFintypeI : Fintype I]
    (hne : ∀ v, (affineValues G v).Nonempty) (v : V)
    (hnot : ¬ affineSeedTight G v) :
    ∃ e, G.dst e = v ∧ affineEval G e (affineInf G (G.src e)) = affineInf G v := by
  rcases (affine_bellman_minimum G hne v).1 with
    ⟨i, hi, heq⟩ | ⟨e, he, heq⟩
  · exact (hnot ⟨i, hi, heq.symm⟩).elim
  · exact ⟨e, he, heq.symm⟩

/-- The novel cycle obstruction: two tight predecessor steps at an unseeded
vertex strictly decrease the positive infimum. -/
theorem affine_two_step_rank_descent [instFintypeE : Fintype E] [instFintypeI : Fintype I]
    (hne : ∀ v, (affineValues G v).Nonempty) (habs : TwoStepSeedAbsorption G)
    (v : V) (hnot : ¬ affineSeedTight G v) (e f : E)
    (he : G.dst e = v) (hf : G.dst f = G.src e)
    (heq : affineEval G e (affineInf G (G.src e)) = affineInf G v)
    (hfq : affineEval G f (affineInf G (G.src f)) = affineInf G (G.src e)) :
    affineInf G (G.src f) < affineInf G v := by
  by_contra hnotlt
  have hcomp : affineEval G e (affineEval G f (affineInf G (G.src f))) ≤
      affineInf G (G.src f) := by
    rw [hfq, heq]
    exact le_of_not_gt hnotlt
  obtain ⟨i, hi, hival⟩ := habs f e hf _ (affine_inf_pos G hne _) hcomp
  have hiv : G.seedVertex i = v := hi.trans he
  rw [hfq, heq] at hival
  have hlow : affineInf G v ≤ G.seedValue i := by
    simpa [hiv] using affine_inf_le_seed G i
  exact hnot ⟨i, hiv, le_antisymm hival hlow⟩

lemma affine_rank_strict [instFintypeV : Fintype V] (x : V → ℝ) {u v : V} (h : x u < x v) :
    affineRank x u < affineRank x v := by
  classical
  apply Finset.card_lt_card
  apply Finset.ssubset_iff_subset_ne.mpr
  constructor
  · intro w hw
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      lt_trans (Finset.mem_filter.mp hw).2 h⟩
  · intro heq
    have hu : u ∈ Finset.univ.filter (fun w => x w < x v) := by simp [h]
    rw [← heq] at hu
    simpa using hu

lemma affine_rank_lt_card [instFintypeV : Fintype V] (x : V → ℝ) (v : V) :
    affineRank x v < Fintype.card V := by
  classical
  apply Finset.card_lt_card
  apply Finset.ssubset_iff_subset_ne.mpr
  refine ⟨Finset.filter_subset _ _, ?_⟩
  intro heq
  have hv : v ∈ Finset.univ.filter (fun w => x w < x v) := by rw [heq]; simp
  simpa using hv

/-- Strong induction on the number of strictly smaller infima constructs a
finite exact minimizer. Each induction step appends two actual network edges. -/
theorem affine_minimum_attained_rank [instFintypeV : Fintype V] [instFintypeE : Fintype E] [instFintypeI : Fintype I]
    (hne : ∀ v, (affineValues G v).Nonempty) (habs : TwoStepSeedAbsorption G) (v : V) :
    ∃ n, n ≤ 2 * affineRank (affineInf G) v + 1 ∧
      AffineWalk G n v (affineInf G v) := by
  classical
  have H : ∀ r : ℕ, ∀ v : V, affineRank (affineInf G) v = r →
      ∃ n, n ≤ 2 * affineRank (affineInf G) v + 1 ∧
        AffineWalk G n v (affineInf G v) := by
    intro r
    induction r using Nat.strong_induction_on with
    | ind r ih =>
      intro v hv
      by_cases ht : affineSeedTight G v
      · obtain ⟨i, hi, hix⟩ := ht
        refine ⟨0, by omega, ?_⟩
        simpa [hi, hix] using (AffineWalk.seed (G := G) i)
      · obtain ⟨e, he, heq⟩ := affine_bellman_predecessor G hne v ht
        by_cases hu : affineSeedTight G (G.src e)
        · obtain ⟨i, hi, hix⟩ := hu
          have hs : AffineWalk G 0 (G.src e) (affineInf G (G.src e)) := by
            simpa [hi, hix] using (AffineWalk.seed (G := G) i)
          refine ⟨1, by omega, ?_⟩
          simpa [he, heq] using AffineWalk.step e hs
        · obtain ⟨f, hf, hfq⟩ := affine_bellman_predecessor G hne (G.src e) hu
          have hd := affine_two_step_rank_descent G hne habs v ht e f he hf heq hfq
          have hrank := affine_rank_strict (affineInf G) hd
          have hr : affineRank (affineInf G) (G.src f) < r := by omega
          obtain ⟨n, hn, hw⟩ := ih _ hr (G.src f) rfl
          have hfirst : AffineWalk G (n + 1) (G.src e) (affineInf G (G.src e)) := by
            simpa [hf, hfq] using AffineWalk.step f hw
          refine ⟨n + 2, by omega, ?_⟩
          simpa [he, heq, Nat.add_assoc] using AffineWalk.step e hfirst
  exact H _ v rfl

/-- Every reachable reciprocal minimum is achieved after fewer than 2|V|
updates. This is the finite bound used by the manuscript and reference solver. -/
theorem affine_finite_stabilization [instFintypeV : Fintype V] [instFintypeE : Fintype E] [instFintypeI : Fintype I]
    (hne : ∀ v, (affineValues G v).Nonempty) (habs : TwoStepSeedAbsorption G) (v : V) :
    ∃ n, n < 2 * Fintype.card V ∧ AffineWalk G n v (affineInf G v) ∧
      ∀ m y, AffineWalk G m v y → affineInf G v ≤ y := by
  obtain ⟨n, hn, hw⟩ := affine_minimum_attained_rank G hne habs v
  have hr := affine_rank_lt_card (affineInf G) v
  exact ⟨n, by omega, hw, fun m y hy => affine_inf_le_walk G hy⟩

/-- The actual finite-horizon minimum equals the unrestricted infimum at every
round at or beyond 2|V|; later geodesic updates cannot improve any outer endpoint. -/
theorem affine_round_minimum_stable [instFintypeV : Fintype V] [instFintypeE : Fintype E] [instFintypeI : Fintype I]
    (hne : ∀ v, (affineValues G v).Nonempty) (habs : TwoStepSeedAbsorption G)
    (rounds : ℕ) (hrounds : 2 * Fintype.card V ≤ rounds) (v : V) :
    sInf (affineBoundedValues G rounds v) = affineInf G v := by
  obtain ⟨n, hn, hw, hleast⟩ := affine_finite_stabilization G hne habs v
  have hmem : affineInf G v ∈ affineBoundedValues G rounds v := ⟨n, by omega, hw⟩
  have hlower : ∀ y ∈ affineBoundedValues G rounds v, affineInf G v ≤ y := by
    rintro y ⟨m, hm, hy⟩
    exact hleast m y hy
  exact le_antisymm (csInf_le ⟨affineInf G v, hlower⟩ hmem)
    (le_csInf ⟨affineInf G v, hmem⟩ hlower)

end OpenBookHull
end
