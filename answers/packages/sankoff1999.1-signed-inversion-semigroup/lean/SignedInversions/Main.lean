module

public import SignedInversions.Defs

@[expose] public section

open scoped BigOperators

namespace SignedInversionsResults

open SignedInversionsChallenge

private theorem reversed_val {n : ℕ} {cut : Cuts n} {i : Fin n}
    (h : inside cut i) : (reversePosition cut i).val = cut.1.val + cut.2.val - i.val := by
  simp [reversePosition, h]

private theorem reversed_inside {n : ℕ} {cut : Cuts n} {i : Fin n}
    (h : inside cut i) : inside cut (reversePosition cut i) := by
  have h₁ : cut.1.val ≤ i.val := h.1
  have h₂ : i.val ≤ cut.2.val := h.2
  change cut.1.val ≤ (reversePosition cut i).val ∧ (reversePosition cut i).val ≤ cut.2.val
  rw [reversed_val h]
  omega

private theorem reverse_involutive {n : ℕ} (cut : Cuts n) (i : Fin n) :
    reversePosition cut (reversePosition cut i) = i := by
  by_cases h : inside cut i
  · apply Fin.ext
    rw [reversed_val (reversed_inside h), reversed_val h]
    have hi : i.val ≤ cut.2.val := h.2
    omega
  · simp [reversePosition, h]

/-- A label's position and orientation under inversion can be updated independently. -/
theorem signed_tag_projection {n : ℕ} (word : Word n) (cut : Cuts n) (label : Fin n) :
    let next := moveTag cut (findLabel word label)
    relocateWord word cut next.1 = (label, next.2) := by
  change (word.1 (reversePosition cut (reversePosition cut (word.1.symm label))),
    reverseOrientation cut (reversePosition cut (word.1.symm label))
      (word.2 (reversePosition cut (reversePosition cut (word.1.symm label))))) =
    (label, reverseOrientation cut (word.1.symm label) (word.2 (word.1.symm label)))
  rw [reverse_involutive, Equiv.apply_symm_apply]
  by_cases h : inside cut (word.1.symm label)
  · simp only [reverseOrientation, h, reversed_inside h, ite_true]
  · simp [reverseOrientation, reversePosition, h]

private theorem prefix_cuts_eq {n : ℕ} (word : Word n)
    (first other : Fin n) (hFirst : first.val = 0) (hOther : other ≠ word.1 first) :
    (events n).filter (fun cut => (relocateWord word cut first).1 = other) =
      {(first,word.1.symm other)} := by
    let dest := word.1.symm other
    ext cut
    rcases cut with ⟨l,r⟩
    change ((l,r) ∈ (events n).filter (fun cut => (relocateWord word cut first).1 = other)) ↔ _
    rw [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨_, h⟩
      change word.1 (reversePosition (l,r) first) = other at h
      have hrev : reversePosition (l,r) first = dest := word.1.injective (by simpa [dest] using h)
      have hInside : inside (l,r) first := by
        by_contra hOut
        have : word.1 first = other := by simpa [reversePosition, hOut] using h
        exact hOther this.symm
      have hl : l = first := by
        apply Fin.ext
        have hle : l.val ≤ first.val := hInside.1
        omega
      have hr : r = dest := by
        apply Fin.ext
        have hv := congrArg Fin.val hrev
        rwa [reversed_val hInside, hl, hFirst, zero_add, Nat.sub_zero] at hv
      exact Prod.ext hl hr
    · intro h
      obtain ⟨hl,hr⟩ := Prod.mk.inj h
      rw [hl,hr]
      have hi : inside (first,dest) first := ⟨le_rfl, by
        change first.val ≤ dest.val
        omega⟩
      refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi.2⟩, ?_⟩
      have hv : reversePosition (first,dest) first = dest := by
        apply Fin.ext
        rw [reversed_val hi]
        simp [hFirst]
      change word.1 (reversePosition (first,dest) first) = other
      simp [hv, dest]

/-- The absolute successor can move to a different label by exactly one inversion. -/
theorem absolute_successor_switch_count {n : ℕ} (word : Word n)
    (first other : Fin n) (hFirst : first.val = 0) (hOther : other ≠ word.1 first) :
    ((events n).filter (fun cut => (relocateWord word cut first).1 = other)).card = 1 := by
  rw [prefix_cuts_eq word first other hFirst hOther, Finset.card_singleton]



private theorem same_successor_count {n : ℕ} (word : Word n) (first : Fin n) (hFirst : first.val = 0) :
    changesTo word first (word.1 first, !word.2 first) = 1 := by
  have hs : (events n).filter (fun cut => relocateWord word cut first =
      (word.1 first, !word.2 first)) = {(first,first)} := by
    apply Finset.ext
    rintro ⟨l,r⟩
    rw [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨_,h⟩
      have hIn : inside (l,r) first := by
        by_contra hOut
        have hs := congrArg Prod.snd h
        simp [relocateWord, reversePosition, reverseOrientation, hOut] at hs
      have hl : l = first := by
        apply Fin.ext
        have hle : l.val ≤ first.val := hIn.1
        omega
      have hr : r = first := by
        have hmove : reversePosition (l,r) first = first := word.1.injective (congrArg Prod.fst h)
        apply Fin.ext
        have hv := congrArg Fin.val hmove
        rw [reversed_val hIn] at hv
        change l.val + r.val - first.val = first.val at hv
        have hlv := congrArg Fin.val hl
        omega
      exact Prod.ext hl hr
    · intro h
      obtain ⟨hl,hr⟩ := Prod.mk.inj h
      rw [hl,hr]
      have hi : inside (first,first) first := ⟨le_rfl,le_rfl⟩
      have hv : reversePosition (first,first) first = first := by
        apply Fin.ext
        rw [reversed_val hi]
        change first.val + first.val - first.val = first.val
        omega
      exact ⟨by simp [events], by simp [relocateWord, hv, reverseOrientation, hi]⟩
  rw [changesTo, hs, Finset.card_singleton]

private theorem other_successor_count {n : ℕ} (word : Word n) (first : Fin n) (hFirst : first.val = 0)
    (outcome : Location n) (hOther : outcome.1 ≠ word.1 first) :
    changesTo word first outcome =
      if Bool.not (word.2 (word.1.symm outcome.1)) = outcome.2 then 1 else 0 := by
  let dest := word.1.symm outcome.1
  have hf : (events n).filter (fun cut => relocateWord word cut first = outcome) =
      ((events n).filter (fun cut => (relocateWord word cut first).1 = outcome.1)).filter
        (fun cut => (relocateWord word cut first).2 = outcome.2) := by
    rw [Finset.filter_filter]
    apply Finset.filter_congr
    intro cut _
    exact Prod.ext_iff
  have hi : inside (first,dest) first := ⟨le_rfl, by
    change first.val ≤ dest.val
    omega⟩
  have hv : reversePosition (first,dest) first = dest := by
    apply Fin.ext
    rw [reversed_val hi]
    change first.val + dest.val - first.val = dest.val
    omega
  rw [changesTo, hf, prefix_cuts_eq word first outcome.1 hFirst hOther]
  change (({(first,dest)} : Finset (Cuts n)).filter
    (fun cut => (relocateWord word cut first).2 = outcome.2)).card =
    if Bool.not (word.2 dest) = outcome.2 then 1 else 0
  have hh : (relocateWord word (first,dest) first).2 = Bool.not (word.2 dest) := by
    simp [relocateWord, reverseOrientation, hi, hv]
  rw [Finset.filter_singleton, hh]
  split_ifs <;> simp


/-- Averaging over uniformly distributed hidden arrangements gives the calibrated signed rates. -/
theorem stationary_two_rate_projection {n : ℕ} (first : Fin n) (hFirst : first.val = 0)
    (initial outcome : Location n) (distinct : initial ≠ outcome) :
    stationaryRate first initial outcome =
      if initial.1 = outcome.1 then switchRate n else switchRate n / 2 := by
  classical
  let S := startingWith first initial
  have hm (word : Word n) : word ∈ S ↔ originSuccessor word first = initial := by
    simp [S,startingWith]
  have hS : S.Nonempty := by
    refine ⟨(Equiv.swap first initial.1,fun _ => initial.2), (hm _).mpr ?_⟩
    simp [originSuccessor]
  have hc : (S.card : ℝ) ≠ 0 := by exact_mod_cast (Finset.card_pos.mpr hS).ne'
  change switchRate n * ((∑ word ∈ S, (changesTo word first outcome : ℝ)) / (S.card : ℝ)) = _
  by_cases hs : initial.1 = outcome.1
  · rw [ite_eq_left hs]
    have h1 (word : Word n) (hw : word ∈ S) : changesTo word first outcome = 1 := by
      have hOrigin := (hm word).mp hw
      have hLabel : word.1 first = outcome.1 := (congrArg Prod.fst hOrigin).trans hs
      have hSign : word.2 first = initial.2 := congrArg Prod.snd hOrigin
      have hOpp : outcome.2 = !word.2 first := by
        have hne : initial.2 ≠ outcome.2 := fun h => distinct (Prod.ext hs h)
        rw [hSign]
        rcases initial with ⟨i, s⟩
        rcases outcome with ⟨j, t⟩
        cases s <;> cases t <;> simp_all
      have heq : outcome = (word.1 first, !word.2 first) := Prod.ext hLabel.symm hOpp
      rw [heq, same_successor_count word first hFirst]
    have hsum :
        (∑ word ∈ S, (changesTo word first outcome : ℝ)) = ∑ _ ∈ S, (1 : ℝ) :=
      Finset.sum_congr rfl (fun word hw => by simp [h1 word hw])
    rw [hsum]
    simp [hc]
  · rw [ite_eq_right hs]
    let flip : Word n → Word n := fun w => (w.1, fun i => if i = first then w.2 i else !w.2 i)
    have hInv : Function.Involutive flip := by
      intro w
      apply Prod.ext
      · rfl
      · funext i
        by_cases h : i = first <;> simp [flip,h]
    have hmem (w : Word n) : w ∈ S ↔ flip w ∈ S := by
      simp only [hm, originSuccessor, flip, ite_true]
    let C : Word n → ℝ := fun w => (changesTo w first outcome : ℝ)
    have hsum : (∑ w ∈ S, C w) = ∑ w ∈ S, C (flip w) :=
      Finset.sum_bijective flip hInv.bijective hmem (fun w _ => congrArg C (hInv w).symm)
    have hpair (w : Word n) (hw : w ∈ S) : C w + C (flip w) = 1 := by
      have hLabel : w.1 first = initial.1 := congrArg Prod.fst ((hm w).mp hw)
      have hOther : outcome.1 ≠ w.1 first := by rw [hLabel]; exact Ne.symm hs
      have hOther' : outcome.1 ≠ (flip w).1 first := hOther
      have hpos : w.1.symm outcome.1 ≠ first := by
        intro h
        apply hOther
        rw [← h, Equiv.apply_symm_apply]
      dsimp [C]
      rw [other_successor_count w first hFirst outcome hOther,
        other_successor_count (flip w) first hFirst outcome hOther']
      change ((if Bool.not (w.2 (w.1.symm outcome.1)) = outcome.2 then 1 else 0 : ℕ) : ℝ)
        + ((if Bool.not (if w.1.symm outcome.1 = first then w.2 (w.1.symm outcome.1)
          else !w.2 (w.1.symm outcome.1)) = outcome.2 then 1 else 0 : ℕ) : ℝ) = 1
      cases (w.2 (w.1.symm outcome.1)) <;> cases outcome.2 <;> simp [hpos]
    have htotal : (∑ w ∈ S, C w) + (∑ w ∈ S, C (flip w)) = S.card := by
      rw [← Finset.sum_add_distrib, Finset.sum_congr rfl hpair]
      simp
    change switchRate n * ((∑ w ∈ S, C w) / (S.card : ℝ)) = _
    have hhalf : (∑ w ∈ S, C w) / (S.card : ℝ) = 1/2 := by
      rw [← hsum] at htotal
      apply (div_eq_iff hc).mpr
      linarith
    rw [hhalf]
    ring

/-- The reflection count is the smaller depth of the two positions. -/
theorem reflected_interval_count {n : ℕ} (i j : Fin n) :
    reflectionCount i j = min (depth i) (depth j) := by
  let lo := i.val + j.val + 1 - n
  let hi := min i.val j.val
  let S := (events n).filter (fun cut => inside cut i ∧ reversePosition cut i = j)
  have hiN := i.isLt
  have hjN := j.isLt
  have hb : lo ≤ hi := by dsimp [lo, hi]; omega
  have hf (cut : Cuts n) (hc : cut ∈ S) :
      lo ≤ cut.1.val ∧ cut.1.val ≤ hi ∧ cut.2.val = i.val + j.val - cut.1.val := by
    obtain ⟨_, hIn, h⟩ := Finset.mem_filter.mp hc
    have hrev := congrArg Fin.val h
    rw [reversed_val hIn] at hrev
    have hleft : cut.1.val ≤ i.val := hIn.1
    have hright : i.val ≤ cut.2.val := hIn.2
    have hn := cut.2.isLt
    dsimp [lo, hi]
    omega
  have hcard : S.card = (Finset.range (hi+1-lo)).card := by
    apply Finset.card_bij (fun cut _ => cut.1.val - lo)
    · intro cut hc
      have h := hf cut hc
      exact Finset.mem_range.mpr (by omega)
    · intro x hx y hy h
      obtain ⟨hlx, hux, hrx⟩ := hf x hx
      obtain ⟨hly, huy, hry⟩ := hf y hy
      apply Prod.ext <;> apply Fin.ext <;> omega
    · intro k hk
      have hk' := Finset.mem_range.mp hk
      have hL : lo+k ≤ hi := by omega
      let l : Fin n := ⟨lo+k, by dsimp [hi] at hL; omega⟩
      let r : Fin n := ⟨i.val+j.val-l.val, by dsimp [l,lo] at *; omega⟩
      have hIn : inside (l,r) i := by
        change l.val ≤ i.val ∧ i.val ≤ r.val
        dsimp [l,r,hi] at *
        omega
      have hr : reversePosition (l,r) i = j := by
        apply Fin.ext
        rw [reversed_val hIn]
        dsimp [l,r,hi] at *
        omega
      have he : (l,r) ∈ events n := by simp [events, hIn.1.trans hIn.2]
      refine ⟨(l,r), Finset.mem_filter.mpr ⟨he,hIn,hr⟩, ?_⟩
      simp [l]
  change S.card = _
  rw [hcard, Finset.card_range]
  unfold depth
  dsimp [lo, hi]
  omega

/-- The reflection matrix is a sum of outer products of nested level indicators. -/
theorem nested_interval_matrix_positive {n : ℕ} (x : Fin n → ℝ) :
    (∑ i, ∑ j, wMatrix i j * x i * x j) =
      ∑ h : Fin n, (∑ i, if h.val + 1 ≤ depth i then x i else 0) ^ 2 := by
  have coefficient (i j : Fin n) :
      wMatrix i j = ∑ h : Fin n, if h.val+1 ≤ depth i ∧ h.val+1 ≤ depth j then (1 : ℝ) else 0 := by
    let d := min (depth i) (depth j)
    have hd : d ≤ n := by
      unfold d depth
      have := i.isLt
      have := j.isLt
      omega
    change (d : ℝ) = _
    rw [Fin.sum_univ_eq_sum_range (f := fun k =>
      if k+1 ≤ depth i ∧ k+1 ≤ depth j then (1 : ℝ) else 0), ← Finset.sum_filter]
    have hr : (Finset.range n).filter (fun k => k+1 ≤ depth i ∧ k+1 ≤ depth j) =
        Finset.range d := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_range]
      dsimp [d] at *
      omega
    rw [hr]
    simp [Finset.card_range]
  simp_rw [coefficient, Finset.sum_mul, pow_two, Finset.sum_mul_sum]
  calc
    _ = ∑ i : Fin n, ∑ h : Fin n, ∑ j : Fin n,
        (if h.val+1 ≤ depth i ∧ h.val+1 ≤ depth j then (1 : ℝ) else 0) * x i * x j := by
      apply Finset.sum_congr rfl
      intro i _
      exact Finset.sum_comm
    _ = ∑ h : Fin n, ∑ i : Fin n, ∑ j : Fin n,
        (if h.val+1 ≤ depth i ∧ h.val+1 ≤ depth j then (1 : ℝ) else 0) * x i * x j :=
      Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro h _
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      by_cases hi : h.val+1 ≤ depth i <;> by_cases hj : h.val+1 ≤ depth j <;> simp [hi,hj]


/-- The odd generator counts both reflected destinations and sign reversals at the origin. -/
theorem signed_position_generator_formula {n : ℕ} (f : Fin n → ℝ) (i : Fin n) :
    oddReversalGenerator f i =
      -switchRate n * ((∑ j, wMatrix i j * f j) + (coveringCount i : ℝ) * f i) := by
  classical
  let S := (events n).filter (fun cut => inside cut i)
  have hcard : S.card = coveringCount i := by
    have hS : S = (Finset.Iic i) ×ˢ (Finset.Ici i) := by
      apply Finset.ext
      intro cut
      change cut ∈ (events n).filter (fun cut => inside cut i) ↔ _
      rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Iic, Finset.mem_Ici]
      simp only [inside, events, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => h.2, fun h => ⟨h.1.trans h.2,h⟩⟩
    rw [hS, Finset.card_product, Fin.card_Iic, Fin.card_Ici]
    rfl
  have fibre (j : Fin n) :
      (S.filter (fun cut => reversePosition cut i = j)).card = reflectionCount i j := by
    unfold reflectionCount S
    rw [Finset.filter_filter]
  have hsum :
      (∑ cut ∈ S, f (reversePosition cut i)) = ∑ j, wMatrix i j * f j := by
    rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.univ)
      (g := fun cut => reversePosition cut i) (fun _ _ => Finset.mem_univ _)]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.sum_congr rfl (fun _ h => congrArg f (Finset.mem_filter.mp h).2)]
    rw [Finset.sum_const, nsmul_eq_mul, fibre, reflected_interval_count]
    rfl
  unfold oddReversalGenerator
  rw [← Finset.sum_filter]
  change switchRate n * ∑ cut ∈ S, (-f (reversePosition cut i)-f i) = _
  simp only [Finset.sum_sub_distrib, Finset.sum_neg_distrib, Finset.sum_const, nsmul_eq_mul, hsum, hcard]
  ring

/-- The piecewise-linear equal-input row objective has a minimum at the diagonal match. -/
theorem best_equal_input_row (m : ℕ) (hm : 0 < m) (d : ℝ) (hd : 0 ≤ d) :
    IsLeast { loss | ∃ y, rowLoss m d y = loss } ((m : ℝ) * d / (m + 1 : ℝ)) := by
  let k := (m : ℝ)
  have hk : 1 ≤ k := by
    dsimp [k]
    exact_mod_cast (Nat.succ_le_of_lt hm)
  have hk0 : 0 < k := by linarith
  have hk1 : 0 < k+1 := by linarith
  let y0 := d/(k+1)
  have hy0 : 0 ≤ y0 := div_nonneg hd hk1.le
  have hprod : (k+1) * y0 = d := by
    dsimp [y0]
    field_simp
  have hle : y0 ≤ d := by nlinarith
  have hyValue : rowLoss m d y0 = k * y0 := by
    have hmY : d-y0 = k*y0 := by linarith
    unfold rowLoss
    change (|d-y0| + k*|y0| + |d-(k+1)*y0|)/2 = _
    rw [abs_of_nonneg (sub_nonneg.mpr hle), abs_of_nonneg hy0, hprod, sub_self, abs_zero, hmY]
    ring
  rw [mul_div_assoc]
  change IsLeast _ (k*y0)
  refine ⟨⟨y0, hyValue⟩, ?_⟩
  rintro z ⟨y,rfl⟩
  change k*y0 ≤ (|d-y| + k*|y| + |d-(k+1)*y|)/2
  have h₁ : d-y ≤ |d-y| := le_abs_self _
  have hp : k*y ≤ k*|y| := mul_le_mul_of_nonneg_left (le_abs_self y) hk0.le
  by_cases h : y ≤ y0
  · have hh : d-(k+1)*y ≤ |d-(k+1)*y| := le_abs_self _
    nlinarith
  · have hh : (k+1)*y-d ≤ |d-(k+1)*y| := by linarith [neg_le_abs (d-(k+1)*y)]
    have hy := mul_le_mul_of_nonneg_left (le_of_not_ge h) hk0.le
    nlinarith

/-- An absolute bounded contrast transfers total variation into a difference of expectations. -/
theorem linear_quartet_perturbation {X : Type} [Fintype X] (p q : X → ℝ)
    (contrast : X → ℝ) (hContrast : ∀ x, |contrast x| ≤ 2) :
    |(∑ x, p x * contrast x) - ∑ x, q x * contrast x| ≤ 4 * tv p q := by
  rw [← Finset.sum_sub_distrib]
  simp_rw [← sub_mul, tv]
  calc
    _ ≤ ∑ x, |(p x - q x) * contrast x| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ x, |p x - q x| * 2 := Finset.sum_le_sum (fun x _ => by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hContrast x) (abs_nonneg _))
    _ = _ := by rw [← Finset.sum_mul]; ring

/-- The chance of multiple events is bounded by half the squared event intensity. -/
theorem poisson_multiple_event_bound (total : ℝ) (hTotal : 0 ≤ total) :
    1 - Real.exp (-total) * (1 + total) ≤ total ^ 2 / 2 := by
  let F : ℝ → ℝ := fun x => x^2/2 - 1 + Real.exp (-x) * (1+x)
  have hD (x : ℝ) : HasDerivAt F (x * (1 - Real.exp (-x))) x := by
    have h₁ : HasDerivAt (fun y : ℝ => y^2/2-1) x x := by
      convert (((hasDerivAt_id x).pow 2).div_const 2).sub_const 1 using 1
      · rfl
      · change x = ((2 : ℕ) : ℝ) * x ^ (2-1 : ℕ) * 1 / 2
        norm_num
    have hneg : HasDerivAt (fun y : ℝ => -y) (-1) x := (hasDerivAt_id x).neg
    have hpos : HasDerivAt (fun y : ℝ => 1+y) 1 x := (hasDerivAt_id x).const_add 1
    convert h₁.add (hneg.exp.mul hpos) using 1
    ring
  have hMono : MonotoneOn F (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact fun x _ => (hD x).continuousAt.continuousWithinAt
    · exact fun x _ => (hD x).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx0 : 0 ≤ x := interior_subset hx
      rw [(hD x).deriv]
      exact mul_nonneg hx0 (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx0)))
  have h := hMono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hTotal) hTotal
  norm_num [F] at h
  linarith

/-- An ideal contrast gap exceeding twice the error selects the correct split. -/
theorem short_tree_contrast_selects_correct_split (idealWrong certifiedError : ℝ)
    (trueCorrect trueWrong : ℝ) (hCorrect : |trueCorrect| ≤ certifiedError)
    (hWrong : |trueWrong - idealWrong| ≤ certifiedError)
    (hSeparation : 2 * certifiedError < |idealWrong|) :
    |trueCorrect| < |trueWrong| := by
  have h := abs_sub_abs_le_abs_sub idealWrong trueWrong
  rw [abs_sub_comm idealWrong trueWrong] at h
  linarith


/-- A sign-odd contrast is attenuated by the odd eigenvalue. -/
theorem odd_contrast_attenuates {n : ℕ} (even odd : ℝ) (x : Location n) (f : Fin n → ℝ) :
    (∑ y, twoRate even odd x y * (orientationSign y.2 * f y.1)) =
      odd * orientationSign x.2 * f x.1 := by
  classical
  rw [Fintype.sum_prod_type]
  have hf (j : Fin n) :
      (∑ s : Bool, twoRate even odd x (j,s) * (orientationSign s * f j)) =
        if x.1 = j then odd * orientationSign x.2 * f x.1 else 0 := by
    rcases x with ⟨i,s⟩
    by_cases h : i = j
    · subst j
      cases s <;> simp [twoRate, orientationSign] <;> ring
    · simp [twoRate, orientationSign, h]
  simp only [hf, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

private theorem even_action {n : ℕ} (even odd : ℝ) (x : Location n) (f : Fin n → ℝ) :
    (∑ y, twoRate even odd x y * f y.1) =
      (1-even)/(n : ℝ) * (∑ j, f j) + even * f x.1 := by
  classical
  rw [Fintype.sum_prod_type]
  have hf (j : Fin n) :
      (∑ s : Bool, twoRate even odd x (j,s) * f j) =
        (1-even)/(n : ℝ) * f j + if x.1 = j then even * f x.1 else 0 := by
    rcases x with ⟨i,s⟩
    by_cases h : i = j
    · subst j
      cases s <;> simp [twoRate, orientationSign, div_mul_eq_mul_div]
        <;> ring
    · simp [twoRate, h]
      ring
  simp only [hf, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true]

/-- Pairing the same side and different sides yields the two-rate quartet difference. -/
theorem quartet_same_minus_cross {n : ℕ} (hn : 0 < n) (even odd : ℝ)
    (f : Fin n → ℝ) (hCentered : (∑ i, f i) = 0) (pendantProduct : ℝ) :
    pendantProduct *
      (pairing even odd (fun x => f x.1 ^ 2) (fun _ => 1) -
        pairing even odd (fun x => f x.1) (fun x => f x.1)) =
      pendantProduct * squareMean f * (1 - even) := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hunit (x : Location n) : ∑ y, twoRate even odd x y * (1 : ℝ) = 1 := by
    rw [even_action even odd x (fun _ => 1)]
    simp
    field_simp [hn']
    ring
  have hcent (x : Location n) : ∑ y, twoRate even odd x y * f y.1 = even * f x.1 := by
    rw [even_action even odd x f, hCentered, mul_zero, zero_add]
  have factor (p q : Location n → ℝ) :
      pairing even odd p q =
        (∑ x, p x * ∑ y, twoRate even odd x y * q y) / (2*(n : ℝ)) := by
    unfold pairing
    congr 1
    apply Finset.sum_congr rfl
    intro x _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro y _
    ring
  have double (g : Fin n → ℝ) : (∑ x : Location n, g x.1) = 2 * ∑ i, g i := by
    simp [Fintype.sum_prod_type, two_mul, Finset.sum_add_distrib]
  rw [factor, factor]
  simp_rw [hunit, hcent, mul_one]
  rw [double (fun i => f i ^ 2), double (fun i => f i * (even * f i))]
  have hm : (∑ i, f i * (even * f i)) = even * ∑ i, f i ^ 2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hm]
  unfold squareMean
  field_simp [hn']


private theorem location_sum {n : ℕ} (x : Location n) (f : Location n → ℝ)
    (d o c : ℝ) (hd : f x = d) (ho : f (x.1,!x.2) = o)
    (hc : ∀ y, y.1 ≠ x.1 → f y = c) :
    (∑ y, f y) = d + o + (2*(n : ℝ)-2)*c := by
  classical
  rw [Fintype.sum_prod_type]
  have i_sum (i : Fin n) :
      (∑ s : Bool, f (i,s)) = if i = x.1 then d+o else 2*c := by
    by_cases hi : i = x.1
    · subst i
      rw [ite_eq_left rfl]
      rcases x with ⟨j,b⟩
      cases b <;> simp only [Fintype.sum_bool]
      · change f (j,true) + f (j,false) = d+o
        rw [hd, show f (j,true) = o from ho]
        ring
      · change f (j,true) + f (j,false) = d+o
        rw [hd, show f (j,false) = o from ho]
    · have h₁ := hc (i,true) hi
      have h₂ := hc (i,false) hi
      simp [hi, h₁, h₂, two_mul]
  simp only [i_sum]
  have hx : x.1 ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ _
  rw [← Finset.sum_erase_add _ _ hx, ite_eq_left rfl]
  rw [Finset.sum_congr rfl (fun y hy => ite_eq_right (Finset.mem_erase.mp hy).1)]
  simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem hx, Finset.card_univ,
    Fintype.card_fin]
  have hn : 1 ≤ n := by have := x.1.isLt; omega
  rw [Nat.cast_sub hn]
  push_cast
  ring

/-- Total variation gives the exact pair comparison for the ordered eigenvalue parameters. -/
theorem pair_row_tv_errors {n : ℕ} (hn : 2 ≤ n) (x : Location n)
    (even odd fixedOdd : ℝ) (hOrdered : 0 ≤ fixedOdd ∧ fixedOdd ≤ odd ∧ odd ≤ even ∧ even ≤ 1) :
    tv (twoRate even odd x) (twoRate even fixedOdd x) = (odd - fixedOdd) / 2 ∧
      IsLeast { loss | ∃ off, 0 ≤ off ∧ off ≤ 1 / (2 * (n : ℝ)) ∧
        tv (twoRate even odd x) (equalInput off x) = loss }
        (((n : ℝ) - 1) / (2 * (n : ℝ) - 1) * (even - odd)) := by
  let N := (n : ℝ)
  let background := (1-even)/(2*N)
  let d := (even-odd)/2
  have hN : (2 : ℝ) ≤ N := by dsimp [N]; exact_mod_cast hn
  have hd : 0 ≤ d := by dsimp [d]; linarith [hOrdered.2.2.1]
  have hback : 0 ≤ background := by
    dsimp [background]
    exact div_nonneg (sub_nonneg.mpr hOrdered.2.2.2) (by linarith)
  have rateSame (b : ℝ) : twoRate even b x x = background+(even+b)/2 := by
    rcases x with ⟨i,s⟩
    cases s <;> simp [twoRate, orientationSign, background, N]
  have rateOpp (b : ℝ) : twoRate even b x (x.1,!x.2) = background+(even-b)/2 := by
    rcases x with ⟨i,s⟩
    cases s <;> simp [twoRate, orientationSign, background, N, sub_eq_add_neg]
  have rateOther (b : ℝ) (y : Location n) (hy : y.1 ≠ x.1) : twoRate even b x y = background := by
    simp [twoRate, Ne.symm hy, background, N]
  constructor
  · unfold tv
    let g : Location n → ℝ := fun y => |twoRate even odd x y-twoRate even fixedOdd x y|
    have h₁ : g x = (odd-fixedOdd)/2 := by
      dsimp [g]
      rw [rateSame, rateSame, show background+(even+odd)/2-(background+(even+fixedOdd)/2) =
        (odd-fixedOdd)/2 by ring, abs_of_nonneg (by linarith [hOrdered.2.1])]
    have h₂ : g (x.1,!x.2) = (odd-fixedOdd)/2 := by
      dsimp [g]
      rw [rateOpp, rateOpp, abs_sub_comm]
      rw [show background+(even-fixedOdd)/2-(background+(even-odd)/2) =
        (odd-fixedOdd)/2 by ring, abs_of_nonneg (by linarith [hOrdered.2.1])]
    have h₃ (y : Location n) (hy : y.1 ≠ x.1) : g y = 0 := by
      dsimp [g]
      rw [rateOther _ _ hy, rateOther _ _ hy, sub_self, abs_zero]
    change (∑ y, g y) / 2 = _
    rw [location_sum x g _ _ _ h₁ h₂ h₃]
    ring
  · let m := 2*n-2
    have hm : 0 < m := by dsimp [m]; omega
    have hmcast : (m : ℝ) = 2*N-2 := by
      dsimp [m,N]
      rw [Nat.cast_sub (by omega)]
      push_cast
      rfl
    have row (off : ℝ) : tv (twoRate even odd x) (equalInput off x) =
        rowLoss m d (off-background) := by
      let y := off-background
      let g : Location n → ℝ := fun t => |twoRate even odd x t-equalInput off x t|
      have hdiag : 1-(2*N-1)*background = background+even := by
        dsimp [background]
        field_simp [show N ≠ 0 by linarith]
        ring
      have h₁ : g x = |d-(2*N-1)*y| := by
        dsimp only [g]
        rw [rateSame]
        simp only [equalInput, ite_true]
        rw [abs_sub_comm]
        congr 1
        dsimp [y,d]
        change 1-(2*N-1)*off-(background+(even+odd)/2) =
          (even-odd)/2-(2*N-1)*(off-background)
        linear_combination hdiag
      have h₂ : g (x.1,!x.2) = |d-y| := by
        have hx : x ≠ (x.1,!x.2) := by
          rcases x with ⟨i,b⟩
          cases b <;> simp
        dsimp only [g]
        rw [rateOpp]
        simp only [equalInput, ite_eq_right hx]
        congr 1
        dsimp [y,d]
        ring
      have h₃ (t : Location n) (ht : t.1 ≠ x.1) : g t = |y| := by
        have hx : x ≠ t := fun h => ht ((congrArg Prod.fst h).symm)
        dsimp only [g]
        rw [rateOther _ _ ht]
        simp only [equalInput, ite_eq_right hx, abs_sub_comm]
        rfl
      change (∑ t, g t) / 2 = _
      rw [location_sum x g _ _ _ h₁ h₂ h₃]
      unfold rowLoss
      rw [hmcast]
      rw [show 2*N-2+1 = 2*N-1 by ring]
      ring
    let q := (m : ℝ)+1
    have hq : 0 < q := by dsimp [q]; rw [hmcast]; linarith
    have hqeq : q = 2*N-1 := by dsimp [q]; rw [hmcast]; ring
    have hgoal :
        ((N-1)/(2*N-1)*(even-odd)) = (m : ℝ)*d/q := by
      rw [hqeq, hmcast]
      dsimp [d]
      ring
    change IsLeast _ ((N-1)/(2*N-1)*(even-odd))
    rw [hgoal]
    let off := background+d/q
    have hOff : 0 ≤ off := add_nonneg hback (div_nonneg hd hq.le)
    have high : off ≤ 1/(2*N) := by
      have hb : (1:ℝ)/(2*N)-background = even/(2*N) := by
        dsimp [background]
        ring
      have hbd : d/q ≤ (1:ℝ)/(2*N)-background := by
        rw [hb]
        apply (div_le_div_iff₀ hq (by linarith)).mpr
        rw [hqeq]
        dsimp [d]
        have he : 0 ≤ even := hOrdered.1.trans (hOrdered.2.1.trans hOrdered.2.2.1)
        have ho : 0 ≤ odd := hOrdered.1.trans hOrdered.2.1
        nlinarith [mul_nonneg he (show 0 ≤ N-1 by linarith), mul_nonneg ho (show 0 ≤ N by linarith)]
      dsimp [off]
      linarith
    refine ⟨⟨off,hOff,high,?_⟩, ?_⟩
    · rw [row, show off-background = d/q by dsimp [off]; ring]
      have hy : 0 ≤ d/q := div_nonneg hd hq.le
      have hde : d/q ≤ d := by
        apply (div_le_iff₀ hq).mpr
        rw [hqeq]
        nlinarith [mul_nonneg hd (show 0 ≤ N-1 by linarith)]
      have hx : ((m : ℝ)+1)*(d/q) = d := by
        change q*(d/q) = d
        field_simp
      unfold rowLoss
      rw [abs_of_nonneg (sub_nonneg.mpr hde), abs_of_nonneg hy, hx, sub_self, abs_zero]
      field_simp
      dsimp [q]
      ring
    · rintro loss ⟨off',_,_,rfl⟩
      rw [row]
      exact (best_equal_input_row m hm d hd).2 ⟨off'-background,rfl⟩


/-- The finite exponential mixture has a unique crossover under the spectral moment assumptions. -/
theorem unique_positive_crossover {k : ℕ} (n : ℕ) (hn : 2 ≤ n)
    (weights offsets : Fin k → ℝ) (hWeight : ∀ j, 0 < weights j)
    (hOffset : ∀ j, 1 ≤ offsets j) (hHalf : (∑ j, weights j) = 1/2)
    (hDerivative : (∑ j, weights j * offsets j) = 1) :
    ∃! u : ℝ, 0 < u ∧ u < 1 ∧ crossover n weights offsets u = 0 := by
  classical
  let F := crossover n weights offsets
  let g : Fin k → ℝ → ℝ := fun j t => weights j * Real.rpow t (offsets j)
  let a : ℝ := 2*(n : ℝ)-1
  let b : ℝ := 4*(n : ℝ)-3
  have hN : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hb : 0 < b := by dsimp [b]; linarith
  have h0 : F 0 = 1/2 := by
    have offsetNe (j : Fin k) : offsets j ≠ 0 := by linarith [hOffset j]
    simp [F, crossover, Real.zero_rpow, offsetNe]
  have h1 : F 1 = 0 := by simp [F, crossover, hHalf]; ring
  have hSome : ∃ j, 1 < offsets j := by
    by_contra! hh
    have he (j : Fin k) : offsets j = 1 := le_antisymm (hh j) (hOffset j)
    simp only [he, mul_one, hHalf] at hDerivative
    norm_num at hDerivative
  obtain ⟨j0,hj0⟩ := hSome
  have hStrict (x y u v : ℝ)
      (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : x ≠ y)
      (hu : 0 < u) (hv : 0 < v) (huv : u+v=1) :
      F (u*x+v*y) < u*F x+v*F y := by
    have hle (j : Fin k) : g j (u*x+v*y) ≤ u*g j x+v*g j y := by
      have h := (convexOn_rpow (hOffset j)).2 hx hy hu.le hv.le huv
      simp only [smul_eq_mul] at h
      unfold g
      rw [show u*(weights j*Real.rpow x (offsets j))+v*(weights j*Real.rpow y (offsets j)) =
        weights j * (u*Real.rpow x (offsets j)+v*Real.rpow y (offsets j)) by ring]
      exact mul_le_mul_of_nonneg_left h (hWeight j).le
    have hlt : g j0 (u*x+v*y) < u*g j0 x+v*g j0 y := by
      have h := (strictConvexOn_rpow hj0).2 hx hy hxy hu hv huv
      simp only [smul_eq_mul] at h
      unfold g
      rw [show u*(weights j0*Real.rpow x (offsets j0))+v*(weights j0*Real.rpow y (offsets j0)) =
        weights j0 * (u*Real.rpow x (offsets j0)+v*Real.rpow y (offsets j0)) by ring]
      exact mul_lt_mul_of_pos_left h (hWeight j0)
    have hs := Finset.sum_lt_sum (fun j (_ : j ∈ Finset.univ) => hle j)
      ⟨j0, Finset.mem_univ _, hlt⟩
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hs
    have hscaled := mul_lt_mul_of_pos_left hs hb
    change 1/2-a*(u*x+v*y)+b*(∑ j,g j (u*x+v*y)) <
      u*(1/2-a*x+b*(∑ j,g j x))+v*(1/2-a*y+b*(∑ j,g j y))
    nlinarith
  have hd (j : Fin k) : HasDerivAt (g j) (weights j * offsets j) 1 := by
    have h := (Real.hasDerivAt_rpow_const (x := (1 : ℝ)) (p := offsets j)
      (Or.inl one_ne_zero)).const_mul (weights j)
    simpa [g, Real.one_rpow] using h
  have hder : HasDerivAt F (-a+b) 1 := by
    have hsum : HasDerivAt (fun t => ∑ j, g j t) 1 1 := by
      have h := HasDerivAt.fun_sum (u := Finset.univ) (fun j _ => hd j)
      simpa only [hDerivative] using h
    have hlin : HasDerivAt (fun t : ℝ => 1/2-a*t) (-a) 1 := by
      have ht := (hasDerivAt_id (1 : ℝ)).const_mul a
      simpa using ht.const_sub (1/2 : ℝ)
    have h := hlin.add (hsum.const_mul b)
    change HasDerivAt (fun t : ℝ => 1/2-a*t+b*(∑ j,g j t)) (-a+b) 1
    convert h using 1
    ring
  have hpos : 0 < -a+b := by dsimp [a,b]; linarith
  open Filter Topology in
  have below : ∃ x : ℝ, 0 < x ∧ x < 1 ∧ F x < 0 := by
    have hs := hder.tendsto_slope.mono_left (nhdsLT_le_nhdsNE (1 : ℝ))
    have hspos : ∀ᶠ x in 𝓝[<] (1 : ℝ), 0 < slope F 1 x := hs.eventually (Ioi_mem_nhds hpos)
    have hxpos : ∀ᶠ x in 𝓝[<] (1 : ℝ), 0 < x :=
      nhdsWithin_le_nhds (Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num))
    have hbelow : ∀ᶠ x in 𝓝[<] (1 : ℝ), x < 1 := self_mem_nhdsWithin
    obtain ⟨x,hx,hy,hsx⟩ := (hxpos.and (hbelow.and hspos)).exists
    rw [slope_def_field, h1, sub_zero] at hsx
    refine ⟨x,hx,hy,?_⟩
    by_contra! hx'
    exact (not_lt_of_ge (div_nonpos_of_nonneg_of_nonpos hx' (sub_nonpos.mpr hy.le))) hsx
  obtain ⟨x,hx,hx1,hxF⟩ := below
  have hc : Continuous F := by
    have hsum : Continuous (fun u : ℝ => ∑ j, g j u) :=
      continuous_finsetSum _ (fun j _ => continuous_const.mul
        (Real.continuous_rpow_const (show 0 ≤ offsets j by linarith [hOffset j])))
    exact (continuous_const.sub (continuous_const.mul continuous_id)).add (continuous_const.mul hsum)
  obtain ⟨r,hr,hFr⟩ := intermediate_value_Icc' hx.le hc.continuousOn
    (show (0 : ℝ) ∈ Set.Icc (F x) (F 0) from ⟨hxF.le, by rw [h0]; norm_num⟩)
  have hr0 : 0 < r := by
    by_contra! h
    have he : r = 0 := le_antisymm h hr.1
    rw [he,h0] at hFr
    norm_num at hFr
  have hr1 : r < 1 := hr.2.trans_lt hx1
  have distinct_roots (p q : ℝ) (hp : 0 < p) (hpq : p < q) (hq : q < 1)
      (hpF : F p = 0) (hqF : F q = 0) : False := by
    let v := (q-p)/(1-p)
    have hp1 := hpq.trans hq
    have hv : 0 < v := div_pos (sub_pos.mpr hpq) (sub_pos.mpr hp1)
    have hv1 : v < 1 := by
      dsimp [v]
      apply (div_lt_iff₀ (sub_pos.mpr hp1)).mpr
      linarith
    have hq' : (1-v)*p+v*1 = q := by
      dsimp [v]
      field_simp [show 1-p ≠ 0 by linarith]
      ring
    have h := hStrict p 1 (1-v) v hp.le zero_le_one hp1.ne (sub_pos.mpr hv1) hv (by ring)
    rw [hq', hqF, hpF, h1, mul_zero, mul_zero, add_zero] at h
    exact (lt_irrefl _ h)
  refine ⟨r, ⟨hr0,hr1,hFr⟩, fun q ⟨hq0,hq1,hFq⟩ => ?_⟩
  rcases lt_trichotomy q r with h| h |h
  · exact (distinct_roots q r hq0 h hr1 hFq hFr).elim
  · exact h
  · exact (distinct_roots r q hr0 h hq1 hFr hFq).elim

end SignedInversionsResults
