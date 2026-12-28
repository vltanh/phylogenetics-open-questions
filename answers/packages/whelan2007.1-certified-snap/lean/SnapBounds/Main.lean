module

public import SnapBounds.Defs

@[expose] public section

noncomputable section

namespace SnapBounds.Proofs

theorem propagate_monotonicity {S X : Type*} [Fintype X]
    (k : X → X → ℝ) (nonnegative : ∀ x y, 0 ≤ k x y)
    (v w : Rows S X) (dom : Dominated v w) :
    Dominated (propagate k v) (propagate k w) := by
  intro s x
  exact Finset.sum_le_sum (fun y _ => mul_le_mul_of_nonneg_left (dom s y) (nonnegative x y))

theorem pareto_join_covers {S X : Type*}
    (left right keptLeft keptRight : Set (Rows S X))
    (leftCovers : Covers keptLeft left) (rightCovers : Covers keptRight right)
    (leftPos : ∀ a ∈ left, Nonnegative a) (rightPos : ∀ b ∈ right, Nonnegative b) :
    Covers (joins keptLeft keptRight) (joins left right) := by
  constructor
  · rintro v ⟨a, ha, b, hb, rfl⟩
    exact ⟨a, leftCovers.1 ha, b, rightCovers.1 hb, rfl⟩
  · rintro v ⟨a, ha, b, hb, rfl⟩
    obtain ⟨a', ha', hda⟩ := leftCovers.2 a ha
    obtain ⟨b', hb', hdb⟩ := rightCovers.2 b hb
    refine ⟨turn a' b', ⟨a', ha', b', hb', rfl⟩, ?_⟩
    intro s x
    exact mul_le_mul (hda s x) (hdb s x) (rightPos b hb s x)
      (leftPos a' (leftCovers.1 ha') s x)

theorem pareto_propagate_covers {S X : Type*} [Fintype X]
    (K : Set (X → X → ℝ)) (positive : ∀ k ∈ K, ∀ x y, 0 ≤ k x y)
    (retained full : Set (Rows S X)) (covers : Covers retained full) :
    Covers (propagated K retained) (propagated K full) := by
  constructor
  · rintro v ⟨k, hk, b, hb, rfl⟩
    exact ⟨k, hk, b, covers.1 hb, rfl⟩
  · rintro v ⟨k, hk, b, hb, rfl⟩
    obtain ⟨w, hw, hd⟩ := covers.2 b hb
    exact ⟨propagate k w, ⟨k, hk, w, hw, rfl⟩,
      propagate_monotonicity k (positive k hk) b w hd⟩

theorem retained_block_root_exact {S X : Type*} [Fintype X]
    (sites : Finset S) (root : X → ℝ) (rootPos : ∀ x, 0 ≤ root x)
    (retained full : Set (Rows S X)) (covers : Covers retained full)
    (pos : ∀ v ∈ full, Nonnegative v) (cap : ℝ) :
    (∀ v ∈ retained, blockValue sites root v ≤ cap) ↔
      (∀ v ∈ full, blockValue sites root v ≤ cap) := by
  constructor
  · intro h v hv
    obtain ⟨w, hw, hd⟩ := covers.2 v hv
    apply le_trans _ (h w hw)
    apply Finset.prod_le_prod₀
    · intro s _
      exact Finset.sum_nonneg (fun x _ => mul_nonneg (rootPos x) (pos v hv s x))
    · intro s _
      exact Finset.sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left (hd s x) (rootPos x))
  · exact fun h v hv => h v (covers.1 hv)

theorem block_profile_cap {S Θ J : Type*} [Fintype J]
    (blocks : J → Finset S) (ell : S → Θ → ℝ) (θ : Θ)
    (positive : ∀ s, 0 ≤ ell s θ) (caps : J → ℝ)
    (valid : ∀ j, siteLikelihood (blocks j) ell θ ≤ caps j) :
    (∏ j, siteLikelihood (blocks j) ell θ) ≤ ∏ j, caps j := by
  exact Finset.prod_le_prod₀
    (fun j _ => Finset.prod_nonneg (fun s _ => positive s)) (fun j _ => valid j)

theorem merge_two_blocks {S Θ : Type*} [DecidableEq S]
    (A B : Finset S) (disjoint : Disjoint A B) (ell : S → Θ → ℝ)
    (C : Set Θ) (boundA boundB : ℝ)
    (positive : ∀ θ ∈ C, ∀ s, 0 ≤ ell s θ)
    (leftValid : ∀ θ ∈ C, siteLikelihood A ell θ ≤ boundA)
    (rightValid : ∀ θ ∈ C, siteLikelihood B ell θ ≤ boundB) :
    ∀ θ ∈ C, siteLikelihood (A ∪ B) ell θ ≤ boundA * boundB := by
  intro θ hθ
  rw [siteLikelihood, Finset.prod_union disjoint]
  have hA : 0 ≤ siteLikelihood A ell θ := Finset.prod_nonneg (fun s _ => positive θ hθ s)
  have hB : 0 ≤ siteLikelihood B ell θ := Finset.prod_nonneg (fun s _ => positive θ hθ s)
  exact mul_le_mul (leftValid θ hθ) (rightValid θ hθ) hB (hA.trans (leftValid θ hθ))

/-- The cap on diagonal entries may be the exact individual failure mass. -/
theorem weighted_failures_upper {Ω I : Type*} [Fintype Ω] [Fintype I]
    (mass : Ω → ℝ) (massPos : ∀ x, 0 ≤ mass x) (massOne : (∑ x, mass x) = 1)
    (fails : I → Ω → Prop) (weight : I → ℝ) (wPos : ∀ i, 0 ≤ weight i)
    (upper : I → I → ℝ) (pairCap : ∀ i j, pairMass mass fails i j ≤ upper i j)
    (denomPos : 0 < cappedMoment weight upper) :
    fullSuccess mass fails ≤ 1 -
      (∑ i, weight i * pairMass mass fails i i)^2 / cappedMoment weight upper := by
  classical
  let success : Ω → Prop := fun x => ∀ i, ¬ fails i x
  let z : Ω → ℝ := fun x => ∑ i, weight i * indicator (fails i) x
  let failureMass : Ω → ℝ := fun x => mass x * indicator (fun y => ¬ success y) x
  let secondMass : Ω → ℝ := fun x => mass x * (z x)^2
  let firstMass : Ω → ℝ := fun x => mass x * z x
  have hzero (x : Ω) (good : success x) : z x = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    have hn : ¬ fails i x := good i
    simp [indicator, hn]
  have hcs := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (s := (Finset.univ : Finset Ω))
    (f := failureMass) (g := secondMass) (r := firstMass)
    (fun x _ => mul_nonneg (massPos x) (by simp [indicator]; split <;> norm_num))
    (fun x _ => mul_nonneg (massPos x) (sq_nonneg _))
    (fun x _ => by
      by_cases hs : success x
      · simp [failureMass, firstMass, secondMass, indicator, hs, hzero x hs]
      · simp [failureMass, firstMass, secondMass, indicator, hs]
        ring_nf
        apply le_refl)
  have hfail : (∑ x, failureMass x) = 1 - fullSuccess mass fails := by
    have each (x : Ω) : failureMass x = mass x - mass x * indicator success x := by
      by_cases hs : success x <;> simp [failureMass, indicator, hs]
    simp only [each, Finset.sum_sub_distrib, massOne, fullSuccess, expectation, success]
  have hfail_nonneg : 0 ≤ ∑ x, failureMass x := by
    apply Finset.sum_nonneg
    intro x _
    apply mul_nonneg (massPos x)
    simp [indicator]
    split <;> norm_num
  have hfirst : (∑ x, firstMass x) = ∑ i, weight i * pairMass mass fails i i := by
    simp only [firstMass, z, Finset.mul_sum, pairMass, expectation, and_self]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro x _
    ring
  have secondExpand (x : Ω) :
      secondMass x = ∑ i, ∑ j, weight i * weight j * (mass x *
        indicator (fun y => fails i y ∧ fails j y) x) := by
    simp only [secondMass, z, pow_two, Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    by_cases hi : fails i x <;> by_cases hj : fails j x <;> simp [indicator, hi, hj]; ring
  have hsecond : (∑ x, secondMass x) = cappedMoment weight (pairMass mass fails) := by
    simp only [secondExpand, cappedMoment, pairMass, expectation, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
  have hsecondCap : (∑ x, secondMass x) ≤ cappedMoment weight upper := by
    rw [hsecond]
    exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left (pairCap i j) (mul_nonneg (wPos i) (wPos j))
  have hbound := hcs.trans (mul_le_mul_of_nonneg_left hsecondCap hfail_nonneg)
  rw [hfirst, hfail] at hbound
  have hquot := (div_le_iff₀ denomPos).mpr hbound
  linarith

private theorem marked_card (marked : Finset ℕ) (xs : List ℕ) (hn : xs.Nodup) :
    (xs.toFinset ∩ marked).card = xs.countP (fun i => decide (i ∈ marked)) := by
  rw [show xs.toFinset ∩ marked = xs.toFinset.filter (· ∈ marked) by ext i; simp]
  exact hn.card_eq_countP

private theorem arms_length_pos (t : Core) : 0 < (arms t).length := by
  induction t with
  | tip i => simp [arms]
  | branch a b ha hb => simp only [arms, List.length_append]; omega

private theorem odd_stems_bound (marked : Finset ℕ) (t : Core) (hn : (arms t).Nodup) :
    ((stems t).filter (fun xs => decide ((xs.toFinset ∩ marked).card % 2 = 1))).length
      + (arms t).countP (fun i => decide (i ∈ marked)) / 2 ≤ (arms t).length - 1 := by
  induction t with
  | tip i =>
    by_cases h : i ∈ marked <;> simp [arms, stems, h]
  | branch a b ha hb =>
    have hn' : (arms a ++ arms b).Nodup := hn
    have hA := ha (List.nodup_append'.mp hn').1
    have hB := hb (List.nodup_append'.mp hn').2.1
    have hpa := arms_length_pos a
    have hpb := arms_length_pos b
    simp only [stems, List.filter_cons, List.filter_append]
    rw [marked_card marked (arms (.branch a b)) hn]
    simp only [arms, List.countP_append, List.length_append]
    split <;> simp_all only [decide_eq_true_eq, List.length_cons, List.length_append] <;> omega

/-- Every binary refinement obeys the odd resolving-edge upper bound. -/
theorem odd_resolving_edge_upper (d : ℕ) (large : 3 ≤ d)
    (marked : Finset ℕ) (subset : marked ⊆ Finset.range d) (even : Even marked.card)
    (t : Core) (ports : HasPorts d t) :
    OddResolvingEdges marked t ≤ MaximumOdd d marked.card := by
  obtain ⟨hn, hrange⟩ := ports
  have hn' := (List.nodup_cons.mp hn).2
  have hlen : (arms t).length + 1 = d := by
    have h := List.toFinset_card_of_nodup hn
    rw [hrange, Finset.card_range] at h
    simpa using h.symm
  have hcounts : (0 :: arms t).countP (fun i => decide (i ∈ marked)) = marked.card := by
    rw [← marked_card marked _ hn, hrange, Finset.inter_eq_right.mpr subset]
  by_cases hzero : marked.card = 0
  · have hm := Finset.card_eq_zero.mp hzero
    simp [hm, MaximumOdd, OddResolvingEdges]
  · rw [MaximumOdd, ite_eq_right hzero]
    have hb := odd_stems_bound marked t hn'
    obtain ⟨k, hk⟩ := even
    cases t with
    | tip i => simp [arms] at hlen; omega
    | branch a b =>
      rw [OddResolvingEdges]
      simp only [stems, List.drop_succ_cons, List.drop_zero]
      simp only [stems, List.filter_cons] at hb
      rw [marked_card marked _ hn'] at hb
      by_cases hroot : 0 ∈ marked <;>
        simp only [List.countP_cons, hroot, decide_true, decide_false, ite_true,
          Bool.false_eq_true, ite_false, Nat.add_zero] at hcounts
      all_goals
        split at hb <;> simp_all only [decide_eq_true_eq, List.length_cons] <;> omega

/-- The site hypothesis comes from the edgewise transition coupling. -/
theorem compact_likelihood_lipschitz {S E : Type*} [Fintype E]
    (sites : Finset S) (ell : S → (E → ℝ) → ℝ) (θ η : E → ℝ)
    (rate : ℝ)
    (rangeT : ∀ s ∈ sites, 0 ≤ ell s θ ∧ ell s θ ≤ 1)
    (rangeH : ∀ s ∈ sites, 0 ≤ ell s η ∧ ell s η ≤ 1)
    (perSite : ∀ s ∈ sites, |ell s θ - ell s η| ≤ rate * (∑ e, |θ e - η e|)) :
    |siteLikelihood sites ell θ - siteLikelihood sites ell η| ≤
      (sites.card : ℝ) * rate * (∑ e, |θ e - η e|) := by
  classical
  let δ := rate * ∑ e, |θ e - η e|
  have bound (A : Finset S) (sub : A ⊆ sites) :
      |siteLikelihood A ell θ - siteLikelihood A ell η| ≤ (A.card : ℝ) * δ := by
    induction A using Finset.induction_on with
    | empty => simp [siteLikelihood]
    | @insert a B ha ih =>
      have inA : a ∈ sites := sub (Finset.mem_insert_self _ _)
      have hsub : B ⊆ sites := fun b hb => sub (Finset.mem_insert_of_mem hb)
      have hθ : 0 ≤ siteLikelihood B ell θ :=
        Finset.prod_nonneg (fun b hb => (rangeT b (hsub hb)).1)
      have hθ' : siteLikelihood B ell θ ≤ 1 :=
        Finset.prod_le_one₀ (fun b hb => (rangeT b (hsub hb)).1)
          (fun b hb => (rangeT b (hsub hb)).2)
      have hη := rangeH a inA
      have hfactor : siteLikelihood (insert a B) ell θ - siteLikelihood (insert a B) ell η =
          (ell a θ - ell a η) * siteLikelihood B ell θ +
          ell a η * (siteLikelihood B ell θ - siteLikelihood B ell η) := by
        simp only [siteLikelihood, Finset.prod_insert ha]
        ring
      rw [hfactor, Finset.card_insert_of_notMem ha, Nat.cast_add, Nat.cast_one]
      calc
        _ ≤ |(ell a θ - ell a η) * siteLikelihood B ell θ| +
            |ell a η * (siteLikelihood B ell θ - siteLikelihood B ell η)| := abs_add_le _ _
        _ ≤ δ + (B.card : ℝ) * δ := by
          rw [abs_mul, abs_mul, abs_of_nonneg hθ, abs_of_nonneg hη.1]
          exact add_le_add
            ((mul_le_of_le_one_right (abs_nonneg _) hθ').trans (perSite a inA))
            ((mul_le_of_le_one_left (abs_nonneg _) hη.2).trans (ih hsub))
        _ = _ := by ring
  simpa [δ, mul_assoc] using bound sites (fun _ h => h)


/-- A covering grid transfers a likelihood upper bound to a continuous region. -/
theorem grid_likelihood_cap {S E : Type*} [Fintype E]
    (sites : Finset S) (ell : S → (E → ℝ) → ℝ)
    (theta : E → ℝ) (grid : Set (E → ℝ)) (rate radius upper : ℝ)
    (ratePos : 0 ≤ rate)
    (near : ∃ g ∈ grid, ∀ e, |theta e - g e| ≤ radius)
    (rangeTheta : ∀ s ∈ sites, 0 ≤ ell s theta ∧ ell s theta ≤ 1)
    (rangeGrid : ∀ g ∈ grid, ∀ s ∈ sites, 0 ≤ ell s g ∧ ell s g ≤ 1)
    (perSite : ∀ g ∈ grid, ∀ s ∈ sites,
      |ell s theta - ell s g| ≤ rate * (∑ e, |theta e - g e|))
    (cap : ∀ g ∈ grid, siteLikelihood sites ell g ≤ upper) :
    siteLikelihood sites ell theta ≤ upper + (sites.card : ℝ) * rate * (Fintype.card E : ℝ) * radius := by
  obtain ⟨g, hg, hnear⟩ := near
  have hdiff := compact_likelihood_lipschitz sites ell theta g rate rangeTheta
    (rangeGrid g hg) (perSite g hg)
  have hsum : (∑ e, |theta e - g e|) ≤ (Fintype.card E : ℝ) * radius := by
    simpa using (Finset.sum_le_sum (s := (Finset.univ : Finset E)) (fun e _ => hnear e))
  have htol := mul_le_mul_of_nonneg_left hsum
    (mul_nonneg (show (0 : ℝ) ≤ sites.card by positivity) ratePos)
  have hupper := (le_abs_self _).trans (hdiff.trans htol)
  linarith [cap g hg]

theorem incumbent_frontier_certificate {Θ : Type*}
    (feasible : Set Θ) (L : Θ → ℝ) (incumbent : Θ) (_inside : incumbent ∈ feasible)
    (frontier : Set (Set Θ)) (upper : ℝ)
    (cover : ∀ θ ∈ feasible, L incumbent < L θ → ∃ box ∈ frontier, θ ∈ box)
    (cap : ∀ box ∈ frontier, ∀ θ ∈ box, L θ ≤ upper) :
    ∀ θ ∈ feasible, L θ ≤ max (L incumbent) upper := by
  intro θ hθ
  by_cases improves : L incumbent < L θ
  · obtain ⟨box, hb, hmem⟩ := cover θ hθ improves
    exact (cap box hb θ hmem).trans (le_max_right _ _)
  · exact (le_of_not_gt improves).trans (le_max_left _ _)

theorem local_optima_under_radius {Θ : Type*} (score : Θ → ℝ)
    (small large : Θ → Set Θ) (nested : ∀ θ, small θ ⊆ large θ) (θ : Θ)
    (locallyBest : LocalOptimum score large θ) :
    LocalOptimum score small θ := by
  intro other hother
  exact locallyBest other (nested θ hother)

end SnapBounds.Proofs
