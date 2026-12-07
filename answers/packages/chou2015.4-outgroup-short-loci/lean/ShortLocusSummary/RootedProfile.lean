module

public import ShortLocusSummary.Defs

@[expose] public section

open Filter
open scoped BigOperators Topology

namespace ShortLocusSummary

private noncomputable def tripletLog (p u : ℝ) : ℝ :=
  p * Real.log u + (1 - p) * Real.log ((1 - u) / 2)

private noncomputable def concordance (t : ℝ) : ℝ :=
  1 - (2 / 3 : ℝ) * Real.exp (-t)

private theorem concordance_bounds (t : ℝ) (ht : 0 ≤ t) :
    1 / 3 ≤ concordance t ∧ concordance t < 1 := by
  have hle : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hpos := Real.exp_pos (-t)
  unfold concordance
  constructor <;> linarith

private theorem concordance_surj (u : ℝ) (hu : 1 / 3 ≤ u) (hu1 : u < 1) :
    ∃ t : {x : ℝ // 0 ≤ x}, concordance t = u := by
  let p := (1 - u) * (3 / 2)
  have hp : 0 < p := by dsimp [p]; linarith
  have hp1 : p ≤ 1 := by dsimp [p]; linarith
  refine ⟨⟨-Real.log p, neg_nonneg.mpr (Real.log_nonpos hp.le hp1)⟩, ?_⟩
  simp [concordance, Real.exp_log hp, p]
  ring

private theorem objective_eq (p : ℝ) (t : {x : ℝ // 0 ≤ x}) :
    tripletObjective p t = tripletLog p (concordance t) := by
  unfold tripletObjective tripletLog concordance
  norm_num [quartetMass]
  left
  congr 1
  ring

private theorem tangent_terms (u z : ℝ) (hu : 0 < u) (hu1 : u < 1)
    (hz : 0 < z) (hz1 : z < 1) :
    Real.log u - Real.log z ≤ (u - z) / z ∧
    Real.log ((1 - u) / 2) - Real.log ((1 - z) / 2) ≤ (z - u) / (1 - z) ∧
    (u ≠ z → Real.log u - Real.log z < (u - z) / z) := by
  have hu' : 0 < (1 - u) / 2 := by linarith
  have hz' : 0 < (1 - z) / 2 := by linarith
  have hrewrite : ((1 - u) / 2) / ((1 - z) / 2) - 1 = (z - u) / (1 - z) := by
    field_simp
    ring
  have hfirst : u / z - 1 = (u - z) / z := by
    field_simp
  rw [← Real.log_div hu.ne' hz.ne', ← Real.log_div hu'.ne' hz'.ne',
    ← hfirst, ← hrewrite]
  refine ⟨Real.log_le_sub_one_of_pos (div_pos hu hz),
    Real.log_le_sub_one_of_pos (div_pos hu' hz'), ?_⟩
  intro hne
  exact Real.log_lt_sub_one_of_pos (div_pos hu hz) (by
    intro h
    exact hne ((div_eq_iff hz.ne').1 h |>.trans (one_mul z)))

private theorem log_tangent (p u z : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (hu : 0 < u) (hu1 : u < 1) (hz : 0 < z) (hz1 : z < 1) :
    tripletLog p u - tripletLog p z ≤ (u - z) * (p - z) / (z * (1 - z)) := by
  obtain ⟨ha, hb, _⟩ := tangent_terms u z hu hu1 hz hz1
  have hsum := add_le_add (mul_le_mul_of_nonneg_left ha hp)
    (mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr hp1))
  have heq :
      p * ((u - z) / z) + (1 - p) * ((z - u) / (1 - z)) =
      (u - z) * (p - z) / (z * (1 - z)) := by
    field_simp [hz.ne', (sub_pos.mpr hz1).ne']
    ring
  unfold tripletLog
  rw [← heq]
  linarith

private theorem bounded_objectives (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    BddAbove (Set.range (fun t : {x : ℝ // 0 ≤ x} => tripletObjective p t)) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨t, rfl⟩
  obtain ⟨h, h1⟩ := concordance_bounds t t.property
  change tripletObjective p t ≤ 0
  rw [objective_eq]
  apply add_nonpos
  · exact mul_nonpos_of_nonneg_of_nonpos hp (Real.log_nonpos (by linarith) h1.le)
  · exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hp1)
      (Real.log_nonpos (by linarith) (by linarith))

private theorem profile_attained (p : ℝ) (hp : 0 ≤ p) (hp1 : p < 1) :
    ingroupProfile p = tripletLog p (max (1 / 3) p) := by
  let z := max (1 / 3) p
  have hz : 1 / 3 ≤ z := le_max_left _ _
  have hz1 : z < 1 := max_lt (by norm_num) hp1
  unfold ingroupProfile
  obtain ⟨t, ht⟩ := concordance_surj z hz hz1
  apply le_antisymm
  · have hn : (Set.range (fun s : {x : ℝ // 0 ≤ x} => tripletObjective p s)).Nonempty :=
      Set.range_nonempty _
    apply csSup_le hn
    rintro _ ⟨s, rfl⟩
    change tripletObjective p s ≤ _
    rw [objective_eq]
    obtain ⟨hs, hs1⟩ := concordance_bounds s s.property
    have h := log_tangent p (concordance s) z hp hp1.le (by linarith) hs1
      (by linarith) hz1
    have hnum : (concordance s - z) * (p - z) ≤ 0 := by
      by_cases hp' : p ≤ 1 / 3
      · dsimp [z]
        rw [max_eq_left hp']
        exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
      · dsimp [z]
        rw [max_eq_right (le_of_not_ge hp'), sub_self, mul_zero]
    have hden : 0 < z * (1 - z) := mul_pos (by linarith) (by linarith)
    have hle := h.trans (div_nonpos_of_nonpos_of_nonneg hnum hden.le)
    linarith
  · apply le_csSup (bounded_objectives p hp hp1.le)
    exact ⟨t, by change tripletObjective p t = _; rw [objective_eq, ht]⟩

private theorem profile_exceeds_uniform (p : ℝ) (hp : 1 / 3 < p) (hp1 : p ≤ 1) :
    tripletLog p (1 / 3) < ingroupProfile p := by
  by_cases h : p = 1
  · subst p
    obtain ⟨t, ht⟩ := concordance_surj (1 / 2) (by norm_num) (by norm_num)
    have hle := le_csSup (bounded_objectives 1 zero_le_one le_rfl)
      (show tripletObjective 1 t ∈ Set.range _ from ⟨t, rfl⟩)
    rw [objective_eq, ht] at hle
    apply lt_of_lt_of_le _ hle
    simp [tripletLog]
    exact Real.log_lt_log (by norm_num) (by norm_num)
  · have hl : p < 1 := lt_of_le_of_ne hp1 h
    rw [profile_attained p (by linarith) hl, max_eq_right hp.le]
    obtain ⟨_, hb, ha⟩ :=
      tangent_terms (1 / 3) p (by norm_num) (by norm_num) (by linarith) hl
    have hw := add_lt_add_of_lt_of_le
      (mul_lt_mul_of_pos_left (ha hp.ne) (by linarith : 0 < p))
      (mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr hp1))
    have heq : p * ((1 / 3 - p) / p) + (1 - p) * ((p - 1 / 3) / (1 - p)) = 0 := by
      field_simp [show p ≠ 0 by linarith, (sub_pos.mpr hl).ne']
      ring
    rw [heq] at hw
    unfold tripletLog
    linarith

/-- A strict quartet mode is the unique pruned-outgroup MP-EST optimum. -/
theorem ingroup_profile_order (p r : ℝ) (hr : 0 ≤ r) (hp : 1 / 3 < p)
    (hpr : r < p) (hp1 : p ≤ 1) : ingroupProfile r < ingroupProfile p := by
  have hr1 : r < 1 := hpr.trans_le hp1
  rw [profile_attained r hr hr1]
  by_cases h : r ≤ 1 / 3
  · rw [max_eq_left h]
    have hu : tripletLog r (1 / 3) = tripletLog p (1 / 3) := by
      norm_num [tripletLog]
      ring
    rw [hu]
    exact profile_exceeds_uniform p hp hp1
  · have hthird : 1 / 3 < r := lt_of_not_ge h
    rw [max_eq_right hthird.le]
    obtain ⟨t, ht⟩ := concordance_surj r hthird.le hr1
    have hle := le_csSup (bounded_objectives p (by linarith) hp1)
      (show tripletObjective p t ∈ Set.range _ from ⟨t, rfl⟩)
    rw [objective_eq, ht] at hle
    apply lt_of_lt_of_le _ hle
    have hlog := Real.log_lt_log (show 0 < (1 - r) / 2 by linarith)
      (show (1 - r) / 2 < r by linarith)
    have hmul := mul_pos (sub_pos.mpr hpr) (sub_pos.mpr hlog)
    unfold tripletLog
    nlinarith

private theorem induced_length_nonneg (q : Quartet) (root : RootEdge)
    (t s : ℝ) (ht : 0 ≤ t) (hs : 0 ≤ s) (excluded : Taxon) :
    0 ≤ (candidateTriple q root t s excluded).2 := by
  cases root with
  | pendant r =>
    by_cases hr : r = excluded
    · simpa [candidateTriple, hr]
    · by_cases hm : mate q r = excluded <;>
        simp [candidateTriple, hr, hm, hs, add_nonneg hs ht]
  | internal =>
    by_cases h : excluded = 0 ∨ excluded = mate q 0 <;>
      simp [candidateTriple, h, ht, hs]

private theorem ingroup_outside (q : Quartet) (root : RootEdge) (t s : ℝ) :
    ∃ r : Quartet, mate r 3 = (candidateTriple q root t s 3).1 := by
  have hmate (u : Quartet) : mate u 3 ≠ 3 := by
    revert u
    decide +kernel
  have hs (i : Taxon) : i ≠ 3 → ∃ r : Quartet, mate r 3 = i := by
    revert i
    decide +kernel
  apply hs
  cases root with
  | pendant i =>
    by_cases hi : i = 3
    · subst i
      simpa [candidateTriple] using hmate q
    · simp [candidateTriple, hi]
  | internal =>
    by_cases h : (3 : Taxon) = 0 ∨ 3 = mate q 0 <;>
      simpa [candidateTriple, h] using hmate q

private theorem ingroup_term (p : Quartet → ℝ) (hp : isLaw p)
    (q : Quartet) (root : RootEdge) (t s : ℝ) (r : Quartet)
    (hr : mate r 3 = (candidateTriple q root t s 3).1) :
    rootedTripleTerm p q root t s 3 =
      tripletObjective (p r) (candidateTriple q root t s 3).2 := by
  have hinj : Function.Injective (fun u : Quartet => mate u 3) := by decide +kernel
  let z := (candidateTriple q root t s 3).2
  let a := Real.log (1 - (2 / 3 : ℝ) * Real.exp (-z))
  let b := Real.log ((1 / 3 : ℝ) * Real.exp (-z))
  have h (u : Quartet) : p u * (if mate u 3 = mate r 3 then a else b) =
      p u * b + (if u = r then p u * (a - b) else 0) := by
    by_cases hu : u = r
    · subst u
      simp
      ring
    · have hne : mate u 3 ≠ mate r 3 := fun h => hu (hinj h)
      simp [hu, hne]
  unfold rootedTripleTerm
  simp only [inputTripleOutside, ← hr]
  change (∑ u, p u * Real.log (if mate u 3 = mate r 3 then
    1 - 2 / 3 * Real.exp (-z) else 1 / 3 * Real.exp (-z))) = _
  simp_rw [apply_ite Real.log]
  change (∑ u, p u * (if mate u 3 = mate r 3 then a else b)) = _
  simp_rw [h]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, hp.2]
  norm_num [tripletObjective, quartetMass, a, b, z]
  ring

private theorem unanimous_term (p : Quartet → ℝ) (hp : isLaw p)
    (q : Quartet) (root : RootEdge) (t s : ℝ) (excluded : Taxon) (h : excluded ≠ 3) :
    rootedTripleTerm p q root t s excluded =
      if 3 = (candidateTriple q root t s excluded).1 then
        Real.log (concordance (candidateTriple q root t s excluded).2)
      else Real.log ((1 / 3 : ℝ) * Real.exp (-(candidateTriple q root t s excluded).2)) := by
  unfold rootedTripleTerm
  simp only [inputTripleOutside, h, ite_false]
  rw [← Finset.sum_mul, hp.2, one_mul, apply_ite Real.log]
  rfl

private theorem term_nonpos (p : Quartet → ℝ) (hp : isLaw p)
    (q : Quartet) (root : RootEdge) (t s : ℝ) (ht : 0 ≤ t) (hs : 0 ≤ s)
    (excluded : Taxon) : rootedTripleTerm p q root t s excluded ≤ 0 := by
  apply Finset.sum_nonpos
  intro r _
  let z := (candidateTriple q root t s excluded).2
  have hz : 0 ≤ z := induced_length_nonneg q root t s ht hs excluded
  have he := Real.exp_le_one_iff.mpr (by linarith : -z ≤ 0)
  have hep := Real.exp_pos (-z)
  apply mul_nonpos_of_nonneg_of_nonpos (hp.1 r)
  apply Real.log_nonpos <;> split <;> linarith

private theorem bounded_full (p : Quartet → ℝ) (hp : isLaw p) (q : Quartet) (root : RootEdge) :
    BddAbove (Set.range (fun lengths : {x : ℝ // 0 ≤ x} × {x : ℝ // 0 ≤ x} =>
      fullObjective p q root lengths.1 lengths.2)) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨⟨t, s⟩, rfl⟩
  exact Finset.sum_nonpos (fun i _ => term_nonpos p hp q root t s t.property s.property i)

private theorem law_le_one (p : Quartet → ℝ) (hp : isLaw p) (q : Quartet) : p q ≤ 1 := by
  rw [← hp.2]
  exact Finset.single_le_sum (fun r _ => hp.1 r) (Finset.mem_univ q)

private theorem unanimous_sum_nonpos (p : Quartet → ℝ) (hp : isLaw p)
    (q : Quartet) (root : RootEdge) (t s : ℝ) (ht : 0 ≤ t) (hs : 0 ≤ s) :
    (∑ i : Fin 3, rootedTripleTerm p q root t s (Fin.castLE (by decide : 3 ≤ 4) i)) ≤ 0 :=
  Finset.sum_nonpos (fun _i _ => term_nonpos p hp q root t s ht hs _)

private theorem expand_objective (p : Quartet → ℝ) (q : Quartet) (root : RootEdge)
    (t s : ℝ) :
    fullObjective p q root t s =
      (∑ i : Fin 3, rootedTripleTerm p q root t s (Fin.castLE (by decide : 3 ≤ 4) i)) +
      rootedTripleTerm p q root t s 3 := by
  unfold fullObjective
  rw [Fin.sum_univ_four, Fin.sum_univ_three]
  rfl

private theorem prescribed_profile (p : Quartet → ℝ) (hp : isLaw p) (q : Quartet) :
    fullProfile p q (.pendant 3) = ingroupProfile (p q) := by
  classical
  unfold fullProfile ingroupProfile
  apply le_antisymm
  · apply csSup_le (Set.range_nonempty _)
    rintro _ ⟨⟨t, s⟩, rfl⟩
    change fullObjective p q (.pendant 3) t s ≤ _
    rw [expand_objective, ingroup_term p hp q (.pendant 3) t s q
      (by simp [candidateTriple])]
    simp [candidateTriple]
    have ht := le_csSup (bounded_objectives (p q) (hp.1 q) (law_le_one p hp q))
      (Set.mem_range_self t)
    linarith [unanimous_sum_nonpos p hp q (.pendant 3) t s t.property s.property]
  · apply csSup_le (Set.range_nonempty _)
    rintro _ ⟨t, rfl⟩
    let stem (n : ℕ) : {x : ℝ // 0 ≤ x} := ⟨n, by positivity⟩
    have hzero (i : Fin 3) :
        Tendsto (fun n => rootedTripleTerm p q (.pendant 3) t (stem n)
          (Fin.castLE (by decide : 3 ≤ 4) i)) atTop (𝓝 0) := by
      let excluded := Fin.castLE (by decide : 3 ≤ 4) i
      have he : excluded ≠ 3 := by
        intro h
        have hv := congrArg Fin.val h
        have hi := i.isLt
        change i.val = 3 at hv
        omega
      let shift := if mate q 3 = excluded then (t : ℝ) else 0
      have hterm (n : ℕ) : rootedTripleTerm p q (.pendant 3) t (stem n) excluded =
          Real.log (concordance ((n : ℝ) + shift)) := by
        rw [unanimous_term p hp q (.pendant 3) t (stem n) excluded he]
        by_cases hm : mate q 3 = excluded <;>
          simp [candidateTriple, he.symm, hm, stem, shift]
      change Tendsto (fun n => rootedTripleTerm p q (.pendant 3) t (stem n) excluded)
        atTop (𝓝 0)
      simp_rw [hterm]
      have hbase : Tendsto (fun n : ℕ => (n : ℝ) + shift) atTop atTop :=
        (tendsto_atTop_add_const_right _ shift tendsto_natCast_atTop_atTop)
      have hexp := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hbase)
      have hcon : Tendsto (fun n : ℕ => concordance ((n : ℝ) + shift)) atTop (𝓝 1) := by
        simpa [concordance, Function.comp_def] using
          (tendsto_const_nhds.sub (hexp.const_mul (2 / 3 : ℝ)))
      simpa using hcon.log (by norm_num : (1 : ℝ) ≠ 0)
    have hlim : Tendsto (fun n => fullObjective p q (.pendant 3) t (stem n))
        atTop (𝓝 (tripletObjective (p q) t)) := by
      simp_rw [expand_objective, ingroup_term p hp q (.pendant 3) t (stem _)
        q (by simp [candidateTriple])]
      simp [candidateTriple]
      have hsum := tendsto_finsetSum Finset.univ (fun i _ => hzero i)
      simpa using hsum.add_const (tripletObjective (p q) t)
    exact le_of_tendsto' hlim (fun n =>
      le_csSup (bounded_full p hp q (.pendant 3)) (Set.mem_range_self (t, stem n)))

private theorem other_root_mismatch (q : Quartet) (root : RootEdge)
    (t s : ℝ) (h : root ≠ .pendant 3) :
    ∃ i : Taxon, i ≠ 3 ∧ (candidateTriple q root t s i).1 ≠ 3 := by
  cases root with
  | pendant r =>
    have hr : r ≠ 3 := fun e => h (by rw [e])
    have exists_excluded (u : Taxon) : ∃ i : Taxon, i ≠ 3 ∧ i ≠ u := by
      revert u
      decide +kernel
    obtain ⟨i, hi, hir⟩ := exists_excluded r
    exact ⟨i, hi, by simpa [candidateTriple, hir.symm]⟩
  | internal =>
    have exists_excluded (u : Quartet) : ∃ i : Taxon, i ≠ 3 ∧ mate u i ≠ 3 := by
      revert u
      decide +kernel
    obtain ⟨i, hi, him⟩ := exists_excluded q
    exact ⟨i, hi, by simpa [candidateTriple] using him⟩

/-- The four-triple profile uniquely selects the modal quartet with the
prescribed outgroup, including when competing roots are unrestricted. -/
theorem full_profile_order
    (p : Quartet → ℝ) (hp : isLaw p) (target : Quartet)
    (hm : ∀ q, q ≠ target → ingroupProfile (p q) < ingroupProfile (p target))
    (q : Quartet) (root : RootEdge) (hne : (q, root) ≠ (target, RootEdge.pendant 3)) :
    fullProfile p q root < fullProfile p target (.pendant 3) := by
  rw [prescribed_profile p hp target]
  by_cases hr : root = .pendant 3
  · subst root
    rw [prescribed_profile p hp q]
    exact hm q (fun e => hne (by rw [e]))
  · have hb : fullProfile p q root ≤ ingroupProfile (p target) - Real.log 3 := by
      unfold fullProfile
      apply csSup_le (Set.range_nonempty _)
      rintro _ ⟨⟨t, s⟩, rfl⟩
      obtain ⟨r, hr'⟩ := ingroup_outside q root t s
      obtain ⟨i, hi, hem⟩ := other_root_mismatch q root t s hr
      have hil : i.val < 3 := by
        have hval := i.isLt
        have hv : i.val ≠ 3 := fun e => hi (Fin.ext e)
        omega
      let j : Fin 3 := ⟨i.val, hil⟩
      have hji : Fin.castLE (by decide : 3 ≤ 4) j = i := Fin.ext rfl
      have hs := Finset.sum_le_sum_of_subset_of_nonpos
        (f := fun u : Fin 3 => rootedTripleTerm p q root t s
          (Fin.castLE (by decide : 3 ≤ 4) u))
        (Finset.singleton_subset_iff.mpr (Finset.mem_univ j))
        (fun u _ _ => term_nonpos p hp q root t s t.property s.property _)
      rw [Finset.sum_singleton, hji, unanimous_term p hp q root t s i hi,
        ite_eq_right hem.symm] at hs
      let z := (candidateTriple q root t s i).2
      have hz : 0 ≤ z := induced_length_nonneg q root t s t.property s.property i
      have he := Real.exp_le_one_iff.mpr (by linarith : -z ≤ 0)
      have hepos := Real.exp_pos (-z)
      have hlog : Real.log ((1 / 3 : ℝ) * Real.exp (-z)) ≤ -Real.log 3 := by
        rw [← Real.log_inv]
        exact Real.log_le_log (by positivity) (by linarith)
      change fullObjective p q root t s ≤ _
      rw [expand_objective, ingroup_term p hp q root t s r hr']
      let u := (candidateTriple q root t s 3).2
      have hu : 0 ≤ u := induced_length_nonneg q root t s t.property s.property 3
      have hsup := le_csSup (bounded_objectives (p r) (hp.1 r) (law_le_one p hp r))
        (Set.mem_range_self ⟨u, hu⟩)
      have hord : ingroupProfile (p r) ≤ ingroupProfile (p target) := by
        by_cases heq : r = target
        · simp only [heq, le_refl]
        · exact (hm r heq).le
      change tripletObjective (p r) u ≤ ingroupProfile (p r) at hsup
      change (∑ i : Fin 3, rootedTripleTerm p q root t s _) ≤
        Real.log ((1 / 3 : ℝ) * Real.exp (-z)) at hs
      linarith
    exact hb.trans_lt (sub_lt_self _ (Real.log_pos (by norm_num)))

end ShortLocusSummary
