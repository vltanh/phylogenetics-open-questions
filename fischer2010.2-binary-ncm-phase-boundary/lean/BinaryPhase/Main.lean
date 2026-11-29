import BinaryPhase.Regions

/-!
Uniform exact likelihood/parsimony agreement above the sharp binary threshold.
This is an uncompiled proof draft. The recurrences are the actual two-state
Markov sum and the minimum over the two states at each internal vertex.
-/
namespace BinaryPhase

open scoped BigOperators

theorem parsimony_summary (t : Tree) (s : Bool) :
    parsimony t s = (summary t).1 + penalty (summary t).2 s := by
  induction t generalizing s with
  | leaf b =>
      cases b <;> cases s <;> simp [parsimony, summary, penalty]
  | fork l r ihl ihr =>
      have h0l := ihl false
      have h1l := ihl true
      have h0r := ihr false
      have h1r := ihr true
      cases hl : (summary l).2 <;> cases hr : (summary r).2 <;> cases s
      all_goals simp [parsimony, summary, h0l, h1l, h0r, h1r,
        hl, hr, penalty, charge, joinTag]
      all_goals omega

lemma tie_swap {u x y : ℝ} (h : TieRegion u x y) : TieRegion u y x := by
  rcases h with ⟨hx, hy, hx1, hy1, hs⟩
  exact ⟨hy, hx, hy1, hx1, by linarith⟩

/-- The four closure certificates also cover their state-swapped and
child-swapped versions. A disjoint Fitch merge contributes one factor u. -/
theorem regions_join {u p x y X Y : ℝ} (hu : GoodCap u)
    (hp0 : 0 ≤ p) (hpu : p ≤ u) (a b : Tag)
    (ha : Region a u x y) (hb : Region b u X Y) :
    Region (joinTag a b) u
      (mix0 p (x*X) (y*Y) / u ^ charge a b)
      (mix1 p (x*X) (y*Y) / u ^ charge a b) := by
  cases a <;> cases b
  · simpa [Region, joinTag, charge] using zero_zero hu hp0 hpu ha hb
  · simpa [Region, joinTag, charge] using zero_one hu hp0 hpu ha hb
  · simpa [Region, joinTag, charge] using zero_tie hu hp0 hpu ha hb
  · simpa [Region, joinTag, charge, mul_comm] using zero_one hu hp0 hpu hb ha
  · have h := zero_zero (x := y) (y := x) (X := Y) (Y := X)
      hu hp0 hpu ha hb
    simpa [Region, OneRegion, joinTag, charge, mix0, mix1,
      add_comm, mul_comm] using h
  · have h := zero_tie (x := y) (y := x) (X := Y) (Y := X)
      hu hp0 hpu ha (tie_swap hb)
    simpa [Region, OneRegion, joinTag, charge, mix0, mix1,
      add_comm, mul_comm] using h
  · simpa [Region, joinTag, charge, mul_comm] using zero_tie hu hp0 hpu hb ha
  · have h := zero_tie (x := Y) (y := X) (X := y) (Y := x)
      hu hp0 hpu hb (tie_swap ha)
    simpa [Region, OneRegion, joinTag, charge, mix0, mix1,
      add_comm, mul_comm, mul_left_comm] using h
  · simpa [Region, joinTag, charge] using tie_tie hu hp0 hpu ha hb

/-- Paper Theorem 2: a bounded conditional message lies in the region indexed
by its actual Fitch set, after division by u to its Fitch score. -/
theorem normalized_message {u : ℝ} (hu : GoodCap u) (t : Tree)
    (params : Parameters t) (hp : Admissible u t params) :
    ∃ x y : ℝ, Region (summary t).2 u x y ∧
      (message t params).1 = u ^ (summary t).1 * x ∧
      (message t params).2 = u ^ (summary t).1 * y := by
  induction t generalizing params with
  | leaf b =>
      rcases hp with ⟨hp0, hpu⟩
      cases b
      · refine ⟨1-params, params, ?_, ?_, ?_⟩
        · simp only [summary, Region, ZeroRegion]
          exact ⟨by linarith [hu.2.1], hp0, by linarith, hpu⟩
        · simp [message, summary]
        · simp [message, summary]
      · refine ⟨params, 1-params, ?_, ?_, ?_⟩
        · simp only [summary, Region, OneRegion, ZeroRegion]
          exact ⟨by linarith [hu.2.1], hp0, by linarith, hpu⟩
        · simp [message, summary]
        · simp [message, summary]
  | fork l r ihl ihr =>
      rcases params with ⟨p, pl, pr⟩
      rcases hp with ⟨⟨hp0, hpu⟩, hpl, hpr⟩
      obtain ⟨x, y, hl, hx, hy⟩ := ihl pl hpl
      obtain ⟨X, Y, hr, hX, hY⟩ := ihr pr hpr
      let q := charge (summary l).2 (summary r).2
      refine ⟨mix0 p (x*X) (y*Y) / u^q,
        mix1 p (x*X) (y*Y) / u^q, ?_, ?_, ?_⟩
      · exact regions_join hu hp0 hpu _ _ hl hr
      · simp only [message, hx, hy, hX, hY, summary, Prod.fst, mix0]
        dsimp [q]
        rw [pow_add, pow_add]
        field_simp [pow_ne_zero _ (ne_of_gt hu.1)] <;> ring
      · simp only [message, hx, hy, hX, hY, summary, Prod.fst, mix1]
        dsimp [q]
        rw [pow_add, pow_add]
        field_simp [pow_ne_zero _ (ne_of_gt hu.1)] <;> ring

lemma region_bound {tag : Tag} {u x y : ℝ} (h : Region tag u x y) (s : Bool) :
    atState (x,y) s ≤ u ^ penalty tag s := by
  cases tag <;> cases s
  all_goals simp only [Region, OneRegion, ZeroRegion, TieRegion] at h
  all_goals simp only [atState, penalty, pow_zero, pow_one, Bool.false_eq_true,
    if_false, if_true, Prod.fst, Prod.snd]
  all_goals rcases h with ⟨h₁, h₂, h₃, h₄⟩
  all_goals first | exact h₃ | exact h₄ | exact h₄.1 | linarith

/-- Paper Theorem 3: the genuine conditional Markov probability is bounded by
u to the minimum number of changes, uniformly in the number of leaves. -/
theorem message_upper {u : ℝ} (hu : GoodCap u) (t : Tree)
    (params : Parameters t) (hp : Admissible u t params) (s : Bool) :
    atState (message t params) s ≤ u ^ parsimony t s := by
  obtain ⟨x, y, hreg, hx, hy⟩ := normalized_message hu t params hp
  have hb := mul_le_mul_of_nonneg_left (region_bound hreg s)
    (pow_nonneg (le_of_lt hu.1) (summary t).1)
  have heq : atState (message t params) s =
      u ^ (summary t).1 * atState (x,y) s := by
    cases s <;> simp [atState, hx, hy]
  rw [heq, parsimony_summary, pow_add]
  exact hb

lemma message_nonnegative {u : ℝ} (hu : u ≤ 1) (t : Tree)
    (params : Parameters t) (hp : Admissible u t params) :
    0 ≤ (message t params).1 ∧ 0 ≤ (message t params).2 := by
  induction t generalizing params with
  | leaf b =>
      rcases hp with ⟨hp0, hpu⟩
      cases b <;> simp only [message, Prod.fst, Prod.snd]
      all_goals constructor <;> linarith
  | fork l r ihl ihr =>
      rcases params with ⟨p, pl, pr⟩
      rcases hp with ⟨⟨hp0, hpu⟩, hpl, hpr⟩
      obtain ⟨hl0, hl1⟩ := ihl pl hpl
      obtain ⟨hr0, hr1⟩ := ihr pr hpr
      have hq : 0 ≤ 1-p := by linarith
      constructor
      · exact add_nonneg (mul_nonneg hq (mul_nonneg hl0 hr0))
          (mul_nonneg hp0 (mul_nonneg hl1 hr1))
      · exact add_nonneg (mul_nonneg hp0 (mul_nonneg hl0 hr0))
          (mul_nonneg hq (mul_nonneg hl1 hr1))

lemma atState_nonnegative {u : ℝ} (hu : u ≤ 1) (t : Tree)
    (params : Parameters t) (hp : Admissible u t params) (s : Bool) :
    0 ≤ atState (message t params) s := by
  have h := message_nonnegative hu t params hp
  cases s <;> simp only [atState, Bool.false_eq_true, if_false, if_true]
  · exact h.1
  · exact h.2

/-- Select one state at a fork and keep its nonnegative Markov summand.
This constructs the parameter witness instead of assuming attainment. -/
lemma attach_lower {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (l r : Tree) (b c : Bool) (pl : Parameters l) (pr : Parameters r)
    (hpl : Admissible u l pl) (hpr : Admissible u r pr)
    (hl : u ^ parsimony l c ≤ atState (message l pl) c)
    (hr : u ^ parsimony r c ≤ atState (message r pr) c) :
    ∃ params : Parameters (.fork l r), Admissible u (.fork l r) params ∧
      u ^ (parsimony l c + parsimony r c + if b = c then 0 else 1) ≤
        atState (message (.fork l r) params) b := by
  have hln := message_nonnegative hu1 l pl hpl
  have hrn := message_nonnegative hu1 r pr hpr
  have hprod : u ^ (parsimony l c + parsimony r c) ≤
      atState (message l pl) c * atState (message r pr) c := by
    rw [pow_add]
    exact mul_le_mul hl hr (pow_nonneg hu0 _) (atState_nonnegative hu1 l pl hpl c)
  refine ⟨(if b = c then 0 else u, pl, pr), ?_, ?_⟩
  · refine ⟨?_, hpl, hpr⟩
    split_ifs <;> exact ⟨by positivity, by linarith⟩
  · have hq : 0 ≤ 1-u := by linarith
    have hother0 := mul_nonneg hq (mul_nonneg hln.1 hrn.1)
    have hother1 := mul_nonneg hq (mul_nonneg hln.2 hrn.2)
    have hscale := mul_le_mul_of_nonneg_left hprod hu0
    cases b <;> cases c
    all_goals simp [message, atState, mix0, mix1, pow_succ] at *
    all_goals nlinarith

/-- Paper Theorem 4: a matching lower bound has an explicit admissible witness,
at every cap between zero and one. The high-cap assumption is unnecessary. -/
theorem exists_message_ge {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (t : Tree) (s : Bool) :
    ∃ params : Parameters t, Admissible u t params ∧
      u ^ parsimony t s ≤ atState (message t params) s := by
  induction t generalizing s with
  | leaf b =>
      refine ⟨if b = s then 0 else u, ?_, ?_⟩
      · cases b <;> cases s <;> simp [Admissible, hu0]
      · cases b <;> cases s <;> simp [parsimony, message, atState]
  | fork l r ihl ihr =>
      let a := parsimony l false + parsimony r false + if s = false then 0 else 1
      let b := parsimony l true + parsimony r true + if s = true then 0 else 1
      by_cases h : a ≤ b
      · obtain ⟨pl, hpl, hl⟩ := ihl false
        obtain ⟨pr, hpr, hr⟩ := ihr false
        obtain ⟨params, hp, hv⟩ := attach_lower hu0 hu1 l r s false pl pr hpl hpr hl hr
        refine ⟨params, hp, ?_⟩
        change u ^ min a b ≤ _
        rw [min_eq_left h]
        exact hv
      · obtain ⟨pl, hpl, hl⟩ := ihl true
        obtain ⟨pr, hpr, hr⟩ := ihr true
        obtain ⟨params, hp, hv⟩ := attach_lower hu0 hu1 l r s true pl pr hpl hpr hl hr
        refine ⟨params, hp, ?_⟩
        have h' : b ≤ a := le_of_lt (lt_of_not_ge h)
        change u ^ min a b ≤ _
        rw [min_eq_right h']
        exact hv

/-- Paper Theorem 5(a): every single-site continuous likelihood maximum exists
and is exactly one half of u to its actual parsimony score. -/
theorem site_maximum {u : ℝ} (hu : GoodCap u) (t : Tree) (s : Bool) :
    IsGreatest {z : ℝ | ∃ params : Parameters t,
      Admissible u t params ∧ z = probability t params s}
      ((1/2 : ℝ) * u ^ parsimony t s) := by
  have hu1 : u ≤ 1 := by linarith [hu.2.1]
  obtain ⟨params, hp, hlo⟩ := exists_message_ge (le_of_lt hu.1) hu1 t s
  have hhi := message_upper hu t params hp s
  have heq : atState (message t params) s = u ^ parsimony t s := le_antisymm hhi hlo
  constructor
  · exact ⟨params, hp, by simp [probability, heq, div_eq_mul_inv, mul_comm]⟩
  · rintro z ⟨p, hp', rfl⟩
    unfold probability
    have := message_upper hu t p hp' s
    linarith

lemma prod_site_formula {ι : Type*} [DecidableEq ι] (u : ℝ)
    (s : Finset ι) (scores : ι → ℕ) :
    (∏ i ∈ s, (1/2 : ℝ) * u ^ scores i) =
      (1/2 : ℝ) ^ s.card * u ^ (∑ i ∈ s, scores i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
      simp only [Finset.prod_insert hi, Finset.card_insert_of_notMem hi,
        Finset.sum_insert hi, ih, pow_succ, pow_add]
      ring

/-- Paper Theorem 5(b): independent sitewise parameters give the complete
profile likelihood formula for every finite alignment length. -/
theorem alignment_maximum {ι : Type*} [Fintype ι] {u : ℝ} (hu : GoodCap u)
    (trees : ι → Tree) (roots : ι → Bool) :
    IsGreatest {z : ℝ | ∃ params : (i : ι) → Parameters (trees i),
      (∀ i, Admissible u (trees i) (params i)) ∧
        z = jointLikelihood trees roots params}
      (peakFormula u trees roots) := by
  classical
  have hsite := fun i => (site_maximum hu (trees i) (roots i)).1
  choose params hp heq using hsite
  have hprod : jointLikelihood trees roots params = peakFormula u trees roots := by
    unfold jointLikelihood peakFormula totalParsimony
    calc
      _ = ∏ i, (1/2 : ℝ) * u ^ parsimony (trees i) (roots i) := by
        apply Finset.prod_congr rfl
        intro i _
        exact (heq i).symm
      _ = _ := by simpa using prod_site_formula u Finset.univ
        (fun i => parsimony (trees i) (roots i))
  refine ⟨⟨params, hp, hprod.symm⟩, ?_⟩
  rintro z ⟨p, hvalid, rfl⟩
  unfold jointLikelihood peakFormula totalParsimony
  calc
    _ ≤ ∏ i, (1/2 : ℝ) * u ^ parsimony (trees i) (roots i) := by
      apply Finset.prod_le_prod₀
      · intro i _
        exact div_nonneg (atState_nonnegative (by linarith [hu.2.1])
          (trees i) (p i) (hvalid i) (roots i)) (by norm_num)
      · intro i _
        exact (site_maximum hu (trees i) (roots i)).2
          ⟨p i, hvalid i, rfl⟩
    _ = _ := by simpa using prod_site_formula u Finset.univ
      (fun i => parsimony (trees i) (roots i))

lemma pow_strict_decreasing {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1)
    {m n : ℕ} (hmn : m < n) : u^n < u^m := by
  induction n generalizing m with
  | zero => omega
  | succ n ih =>
      have hstep : u^(n+1) < u^n := by
        have := mul_lt_mul_of_pos_left hu1 (pow_pos hu0 n)
        simpa [pow_succ] using this
      by_cases heq : m = n
      · subst m; exact hstep
      · exact lt_trans hstep (ih (by omega))

lemma pow_order {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) (m n : ℕ) :
    u^m ≤ u^n ↔ n ≤ m := by
  constructor
  · intro h
    by_contra hn
    exact (not_le_of_gt (pow_strict_decreasing hu0 hu1 (by omega : m < n))) h
  · intro h
    rcases lt_or_eq_of_le h with hlt | heq
    · exact le_of_lt (pow_strict_decreasing hu0 hu1 hlt)
    · subst m; exact le_rfl

/-- Paper Theorem 6: likelihood and parsimony induce exactly opposite weak
orders, including ties, on any collection of candidate topologies. -/
theorem likelihood_order {ι : Type*} [Fintype ι] {u : ℝ} (hu : GoodCap u)
    (trees₁ trees₂ : ι → Tree) (roots : ι → Bool) :
    peakFormula u trees₁ roots ≤ peakFormula u trees₂ roots ↔
      totalParsimony trees₂ roots ≤ totalParsimony trees₁ roots := by
  have hc : 0 < (1/2 : ℝ) ^ Fintype.card ι := pow_pos (by norm_num) _
  unfold peakFormula
  rw [mul_le_mul_left hc]
  exact pow_order hu.1 (by linarith [hu.2.1]) _ _

theorem optimizer_iff {C ι : Type*} [Fintype ι] {u : ℝ} (hu : GoodCap u)
    (trees : C → ι → Tree) (roots : ι → Bool) (c : C) :
    (∀ d, peakFormula u (trees d) roots ≤ peakFormula u (trees c) roots) ↔
      ∀ d, totalParsimony (trees c) roots ≤ totalParsimony (trees d) roots := by
  constructor <;> intro h d
  · exact (likelihood_order hu _ _ roots).1 (h d)
  · exact (likelihood_order hu _ _ roots).2 (h d)

end BinaryPhase
