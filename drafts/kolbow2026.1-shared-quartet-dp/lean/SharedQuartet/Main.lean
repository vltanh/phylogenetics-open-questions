module
public import SharedQuartet.Defs

@[expose] public section

namespace SharedQuartet

open scoped BigOperators

theorem uniform_stochastic : stochastic uniform := by
  constructor
  · intro k; norm_num [uniform]
  · norm_num [uniform]

theorem basis_stochastic (k : Fin 3) : stochastic (basis k) := by
  constructor
  · intro j; simp only [basis]; split_ifs <;> norm_num
  · fin_cases k <;> norm_num [basis]

theorem exchangeable_uniform (p : Vector) (h : stochastic p)
    (h01 : p 0 = p 1) (h12 : p 1 = p 2) : p = uniform := by
  have hs := h.2
  have h0 : p 0 = 1 / 3 := by linarith
  have h1 : p 1 = 1 / 3 := by linarith
  have h2 : p 2 = 1 / 3 := by linarith
  funext k
  fin_cases k
  · exact h0
  · exact h1
  · exact h2

theorem disjoint_pairs_same_split (a b c d : Fin 4)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    splitIndex a b = splitIndex c d := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    norm_num [splitIndex] at *

theorem completed_pair_remains_clade (a b : Fin 4) (t : GeneTree)
    (h : Completion (.fork (.leaf a) (.leaf b)) t) : hasClade {a,b} t := by
  induction h with
  | base => exact Or.inl (by simp [leafSet])
  | left h v ih => exact Or.inr (Or.inl ih)
  | right h v ih => exact Or.inr (Or.inr ih)

theorem le_leader (s : State) (i : Fin 4) : s i ≤ top s := by
  fin_cases i
  · change s 0 ≤ top s
    simp only [top, leader]
    split_ifs <;> omega
  · change s 1 ≤ top s
    simp only [top, leader]
    split_ifs <;> omega
  · change s 2 ≤ top s
    simp only [top, leader]
    split_ifs <;> omega
  · change s 3 ≤ top s
    simp only [top, leader]
    split_ifs <;> omega

theorem second_value (s : State) : s (second s) = top s := by
  simp only [second]
  split_ifs <;> simp_all [top]

theorem positive_top_of_nonterminal (s : State) (ht : ¬ terminal s) : 0 < top s := by
  have h0 := le_leader s 0
  have h1 := le_leader s 1
  have h2 := le_leader s 2
  have h3 := le_leader s 3
  unfold terminal at ht
  omega

theorem second_detects_other (s : State) (i : Fin 4)
    (hi : i ≠ leader s) (hv : s i = top s) : second s ≠ leader s := by
  simp only [second]
  split_ifs with h0 h1 h2 h3
  · exact Ne.symm h0.1
  · exact Ne.symm h1.1
  · exact Ne.symm h2.1
  · exact Ne.symm h3.1
  · fin_cases i <;> simp_all

theorem selected_group_complete (s : State) (ht : ¬ terminal s) (i : Fin 4)
    (hi : s i = top s) : i = leader s ∨ i = second s := by
  by_contra h
  push_neg at h
  have hs := second_value s
  have hsl : second s ≠ leader s := second_detects_other s i h.1 hi
  have hl : s (leader s) = top s := rfl
  generalize ha : leader s = a at *
  generalize hb : second s = b at *
  fin_cases a <;> fin_cases b <;> fin_cases i <;>
    simp_all [terminal] <;> omega

theorem move_one_height_lt (s : State) (i : Fin 4) (p : ℕ) (hp : p < s i) :
    height (moveOne s i p) < height s := by
  fin_cases i <;> simp_all [height, moveOne, Function.update] <;> omega

theorem move_two_height_lt (s : State) (i j : Fin 4) (p q : ℕ)
    (hij : i ≠ j) (hp : p < s i) (hq : q < s j) :
    height (moveTwo s i j p q) < height s := by
  fin_cases i <;> fin_cases j <;>
    simp_all [height, moveTwo, Function.update] <;> omega

theorem raw_step_lower (net : ℕ → Parents) (hn : ValidNetwork net) (s : State) :
    ChildrenLower s (rawStep net s) := by
  simp only [rawStep]
  split_ifs with ht heq
  · trivial
  · have hd := hn.descending (top s) (positive_top_of_nonterminal s ht)
    cases hp : net (top s) with
    | one p z =>
        simp only [hp, ParentLower] at hd
        exact move_one_height_lt s (leader s) p hd
    | two p q z w g r =>
        simp only [hp, ParentLower] at hd
        exact ⟨move_one_height_lt s (leader s) p hd.1,
               move_one_height_lt s (leader s) q hd.2⟩
  · have hd := hn.descending (top s) (positive_top_of_nonterminal s ht)
    have hv := second_value s
    cases hp : net (top s) with
    | one p z =>
        simp only [hp, ParentLower] at hd
        exact move_two_height_lt s (leader s) (second s) p p heq hd (by simpa [hv] using hd)
    | two p q z w g r =>
        simp only [hp, ParentLower] at hd
        exact ⟨move_two_height_lt s (leader s) (second s) p p heq hd.1 (by simpa [hv] using hd.1),
          move_two_height_lt s (leader s) (second s) q q heq hd.2 (by simpa [hv] using hd.2),
          move_two_height_lt s (leader s) (second s) p q heq hd.1 (by simpa [hv] using hd.2),
          move_two_height_lt s (leader s) (second s) q p heq hd.2 (by simpa [hv] using hd.1)⟩

theorem raw_step_stochastic (net : ℕ → Parents) (hn : ValidNetwork net) (s : State) :
    StepStochastic (rawStep net s) := by
  have h := hn.probabilities (top s)
  simp only [rawStep]
  split_ifs
  · trivial
  · cases hp : net (top s) <;> simp_all [ParentStochastic, StepStochastic]
  · cases hp : net (top s) <;> simp_all [ParentStochastic, StepStochastic]

theorem move_one_in_box (V : ℕ) (s : State) (i : Fin 4) (p : ℕ)
    (hs : InBox V s) (hp : p < V) : InBox V (moveOne s i p) := by
  intro j
  by_cases hji : j = i
  · subst j; simpa [moveOne] using hp
  · simpa [moveOne, Function.update, hji] using hs j

theorem move_two_in_box (V : ℕ) (s : State) (i j : Fin 4) (p q : ℕ)
    (hs : InBox V s) (hp : p < V) (hq : q < V) : InBox V (moveTwo s i j p q) := by
  exact move_one_in_box V (moveOne s i p) j q (move_one_in_box V s i p hs hp) hq

theorem raw_step_closed (net : ℕ → Parents) (hn : ValidNetwork net) (V : ℕ)
    (s : State) (hs : InBox V s) : ChildrenWithin V (rawStep net s) := by
  have hv : top s < V := hs (leader s)
  simp only [rawStep]
  split_ifs with ht heq
  · trivial
  · have hd := hn.descending (top s) (positive_top_of_nonterminal s ht)
    cases hp : net (top s) with
    | one p z =>
        simp only [hp, ParentLower] at hd
        exact move_one_in_box V s (leader s) p hs (lt_trans hd hv)
    | two p q z w g r =>
        simp only [hp, ParentLower] at hd
        exact ⟨move_one_in_box V s (leader s) p hs (lt_trans hd.1 hv),
               move_one_in_box V s (leader s) q hs (lt_trans hd.2 hv)⟩
  · have hd := hn.descending (top s) (positive_top_of_nonterminal s ht)
    cases hp : net (top s) with
    | one p z =>
        simp only [hp, ParentLower] at hd
        exact move_two_in_box V s (leader s) (second s) p p hs (lt_trans hd hv) (lt_trans hd hv)
    | two p q z w g r =>
        simp only [hp, ParentLower] at hd
        have hpv := lt_trans hd.1 hv
        have hqv := lt_trans hd.2 hv
        exact ⟨move_two_in_box V s (leader s) (second s) p p hs hpv hpv,
          move_two_in_box V s (leader s) (second s) q q hs hqv hqv,
          move_two_in_box V s (leader s) (second s) p q hs hpv hqv,
          move_two_in_box V s (leader s) (second s) q p hs hqv hpv⟩
theorem routing_mass (g r : ℝ) : sameLeft g r + sameRight g r + 2*apart g r = 1 := by
  simp only [sameLeft,sameRight,apart]
  ring

theorem routing_nonnegative (g r : ℝ) (hg : 0 ≤ g ∧ g ≤ 1) (hr : 0 ≤ r ∧ r ≤ 1) :
    0 ≤ sameLeft g r ∧ 0 ≤ sameRight g r ∧ 0 ≤ apart g r := by
  rcases hg with ⟨hg0,hg1⟩
  rcases hr with ⟨hr0,hr1⟩
  have hg' : 0 ≤ 1-g := sub_nonneg.mpr hg1
  have hr' : 0 ≤ 1-r := sub_nonneg.mpr hr1
  dsimp [sameLeft,sameRight,apart]
  constructor
  · positivity
  constructor <;> positivity

theorem hybrid_mass (g r z w : ℝ) :
    sameLeft g r*(1-z)+sameRight g r*(1-w)+sameLeft g r*z+sameRight g r*w+
    apart g r+apart g r = 1 := by
  simp only [sameLeft,sameRight,apart]
  ring

theorem step_preserves_stochastic (st : Step) (hg : StepStochastic st)
    (F : State → Vector) (hF : ∀ s, stochastic (F s)) :
    stochastic (stepValue st F) := by
  cases st with
  | stop => exact uniform_stochastic
  | unary a => exact hF a
  | binary g a b =>
      have ha := hF a; have hb := hF b
      rcases hg with ⟨hg0,hg1⟩
      constructor
      · intro k; dsimp [stepValue]
        exact add_nonneg (mul_nonneg hg0 (ha.1 k)) (mul_nonneg (sub_nonneg.mpr hg1) (hb.1 k))
      · dsimp [stepValue]
        calc
          _ = g*(F a 0+F a 1+F a 2)+(1-g)*(F b 0+F b 1+F b 2) := by ring
          _ = 1 := by rw [ha.2,hb.2]; ring
  | pair z j a =>
      have ha := hF a; have hb := basis_stochastic j
      rcases hg with ⟨hz0,hz1⟩
      constructor
      · intro k; dsimp [stepValue]
        exact add_nonneg (mul_nonneg (sub_nonneg.mpr hz1) (hb.1 k)) (mul_nonneg hz0 (ha.1 k))
      · dsimp [stepValue]
        calc
          _ = (1-z)*(basis j 0+basis j 1+basis j 2)+z*(F a 0+F a 1+F a 2) := by ring
          _ = 1 := by rw [hb.2,ha.2]; ring
  | hybrid g r z w j a b c d =>
      have ha := hF a; have hb := hF b; have hc := hF c; have hd := hF d
      have he := basis_stochastic j
      rcases hg with ⟨⟨hz0,hz1⟩,⟨hw0,hw1⟩,⟨hg0,hg1⟩,⟨hr0,hr1⟩⟩
      have hz' : 0 ≤ 1-z := sub_nonneg.mpr hz1
      have hw' : 0 ≤ 1-w := sub_nonneg.mpr hw1
      have hg' : 0 ≤ 1-g := sub_nonneg.mpr hg1
      have hroute := routing_nonnegative g r ⟨hg0,hg1⟩ ⟨hr0,hr1⟩
      rcases hroute with ⟨hA,hB,hC⟩
      constructor
      · intro k
        have ha' := ha.1 k; have hb' := hb.1 k; have hc' := hc.1 k
        have hd' := hd.1 k; have he' := he.1 k
        dsimp [stepValue]
        positivity
      · dsimp [stepValue]
        calc
          _ = (sameLeft g r*(1-z)+sameRight g r*(1-w))*(basis j 0+basis j 1+basis j 2)+
            sameLeft g r*z*(F a 0+F a 1+F a 2)+sameRight g r*w*(F b 0+F b 1+F b 2)+
            apart g r*(F c 0+F c 1+F c 2)+apart g r*(F d 0+F d 1+F d 2) := by ring
          _ = 1 := by rw [he.2,ha.2,hb.2,hc.2,hd.2]; simpa using hybrid_mass g r z w

theorem eval_stochastic (net : ℕ → Parents) (hn : ValidNetwork net)
    (n : ℕ) (s : State) : stochastic (eval net n s) := by
  induction n generalizing s with
  | zero => exact uniform_stochastic
  | succ n ih => exact step_preserves_stochastic _ (raw_step_stochastic net hn s) _ ih

theorem step_ext (s : State) (st : Step) (hl : ChildrenLower s st)
    (F G : State → Vector) (h : ∀ t, height t < height s → F t = G t) :
    stepValue st F = stepValue st G := by
  cases st with
  | stop => rfl
  | unary a => exact h a hl
  | binary g a b =>
      funext k
      change g * F a k + (1-g) * F b k = g * G a k + (1-g) * G b k
      rw [h a hl.1, h b hl.2]
  | pair z j a =>
      funext k
      change (1-z) * basis j k + z * F a k = (1-z) * basis j k + z * G a k
      rw [h a hl]
  | hybrid g r z w j a b c d =>
      funext k
      change (sameLeft g r*(1-z)+sameRight g r*(1-w))*basis j k +
          sameLeft g r*z*F a k + sameRight g r*w*F b k + apart g r*F c k + apart g r*F d k =
        (sameLeft g r*(1-z)+sameRight g r*(1-w))*basis j k +
          sameLeft g r*z*G a k + sameRight g r*w*G b k + apart g r*G c k + apart g r*G d k
      rw [h a hl.1, h b hl.2.1, h c hl.2.2.1, h d hl.2.2.2]

theorem eval_stable (net : ℕ → Parents) (hn : ValidNetwork net)
    (n m : ℕ) (s : State) (hs : height s < n) : eval net n s = eval net (n+m) s := by
  induction n generalizing s with
  | zero => omega
  | succ n ih =>
      simp only [Nat.succ_add, eval]
      apply step_ext s _ (raw_step_lower net hn s)
      intro t ht
      exact ih t (by omega)

theorem eval_eq_at_large_fuels (net : ℕ → Parents) (hn : ValidNetwork net)
    (n m : ℕ) (s : State) (hn' : height s < n) (hm' : height s < m) :
    eval net n s = eval net m s := by
  by_cases hnm : n ≤ m
  · have h := eval_stable net hn n (m-n) s hn'
    simpa [Nat.add_sub_of_le hnm] using h
  · have hmn : m ≤ n := by omega
    have h := eval_stable net hn m (n-m) s hm'
    simpa [Nat.add_sub_of_le hmn] using h.symm

theorem solved_satisfies (net : ℕ → Parents) (hn : ValidNetwork net) :
    satisfies net (solved net) := by
  intro s
  change stepValue (rawStep net s) (eval net (height s)) = stepValue (rawStep net s) (solved net)
  apply step_ext s _ (raw_step_lower net hn s)
  intro t ht
  exact eval_eq_at_large_fuels net hn (height s) (height t+1) t ht (by omega)

theorem recurrence_unique (net : ℕ → Parents) (hn : ValidNetwork net)
    (F G : State → Vector) (hF : satisfies net F) (hG : satisfies net G) : F = G := by
  funext s
  have general : ∀ n, ∀ t, height t = n → F t = G t := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro t heq
      rw [hF t,hG t]
      apply step_ext t _ (raw_step_lower net hn t)
      intro u hu
      exact ih (height u) (by omega) u rfl
  exact general (height s) s rfl

theorem unique_solution (net : ℕ → Parents) (hn : ValidNetwork net) :
    ∃! F : State → Vector, satisfies net F := by
  refine ⟨solved net, solved_satisfies net hn, ?_⟩
  intro F hF
  exact recurrence_unique net hn F (solved net) hF (solved_satisfies net hn)

theorem solved_stochastic (net : ℕ → Parents) (hn : ValidNetwork net) (s : State) :
    stochastic (solved net s) := eval_stochastic net hn _ s

theorem state_count (V : ℕ) : Fintype.card (Fin 4 → Fin V) = V^4 := by simp

theorem continuation_count_le_four (st : Step) : continuationCount st ≤ 4 := by
  cases st <;> norm_num [continuationCount]

theorem table_continuation_bound (R : Finset State) (net : ℕ → Parents) :
    (∑ s ∈ R, continuationCount (rawStep net s)) ≤ 4 * R.card := by
  calc
    _ ≤ ∑ _s ∈ R, 4 := by
      apply Finset.sum_le_sum
      intro s hs
      exact continuation_count_le_four _
    _ = 4 * R.card := by simp [Nat.mul_comm]

theorem table_cardinality_bound (V : ℕ) (R : Finset State)
    (hR : ∀ s ∈ R, InBox V s) : R.card ≤ V^4 := by
  classical
  let f : {s // s ∈ R} → (Fin 4 → Fin V) := fun s i => ⟨s.val i, hR s.val s.property i⟩
  have hf : Function.Injective f := by
    intro s t h
    apply Subtype.ext
    funext i
    exact congrArg Fin.val (congrFun h i)
  have hc := Fintype.card_le_of_injective f hf
  simpa using hc

theorem all_table_work_bound (V : ℕ) (R : Finset State) (net : ℕ → Parents)
    (hR : ∀ s ∈ R, InBox V s) :
    (∑ s ∈ R, continuationCount (rawStep net s)) ≤ 4 * V^4 := by
  exact le_trans (table_continuation_bound R net)
    (Nat.mul_le_mul_left 4 (table_cardinality_bound V R hR))

end SharedQuartet
