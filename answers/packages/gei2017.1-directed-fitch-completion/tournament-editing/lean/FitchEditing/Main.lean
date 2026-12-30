module

public import FitchEditing.Defs

@[expose] public section

namespace FitchEditing

theorem tournament_pull {V W : Type*} (f : V → W) (hf : Function.Injective f)
    (T : Rel W) (hT : Tournament T) : Tournament (pull f T) := by
  constructor
  · intro x
    exact hT.diagonal (f x)
  · intro x y hxy
    exact hT.reverse (f x) (f y) (fun h => hxy (hf h))

theorem symmetric_pull {V W : Type*} (f : V → W) (w : Weight W)
    (hw : SymmetricWeight w) : SymmetricWeight (pull f w) := by
  intro x y
  exact hw (f x) (f y)

/-- `lem:order` An ordered cotree has no series node. -/
theorem ordered_noSeries {s : Shape} (c : Cotree s) (hc : c.Ordered) : c.NoSeries := by
  revert hc
  induction c with
  | tip => intro _; trivial
  | fork m l r ihl ihr =>
    intro hc
    cases m <;> simp only [Cotree.Ordered] at hc
    · exact ⟨ihl hc.1, ihr hc.2⟩
    · exact ⟨ihl hc.1, ihr hc.2⟩

/-- `lem:order` Ordered cotrees satisfy the Fitch restrictions. -/
theorem ordered_fitch {s : Shape} (c : Cotree s) (hc : c.Ordered) : c.Fitch := by
  revert hc
  induction c with
  | tip => intro _; trivial
  | fork m l r ihl ihr =>
    intro hc
    cases m <;> simp only [Cotree.Ordered] at hc
    · exact ⟨ihl hc.1, ihr hc.2, ordered_noSeries l hc.1⟩
    · exact ⟨ihl hc.1, ihr hc.2, ordered_noSeries r hc.2⟩

/-- `lem:order` Ordered cotrees define tournaments. -/
theorem ordered_tournament {s : Shape} (c : Cotree s) (hc : c.Ordered) :
    Tournament c.arc := by
  revert hc
  induction c with
  | tip =>
    intro _
    constructor
    · intro x
      rfl
    · intro x y hxy
      exact (hxy (Subsingleton.elim x y)).elim
  | fork m l r ihl ihr =>
    intro hc
    cases m <;> simp only [Cotree.Ordered] at hc
    · have hl := ihl hc.1
      have hr := ihr hc.2
      constructor
      · intro x
        cases x with
        | inl x => exact hl.diagonal x
        | inr x => exact hr.diagonal x
      · intro x y hxy
        cases x with
        | inl x =>
          cases y with
          | inl y => exact hl.reverse x y (by intro h; exact hxy (congrArg Sum.inl h))
          | inr y => rfl
        | inr x =>
          cases y with
          | inl y => rfl
          | inr y => exact hr.reverse x y (by intro h; exact hxy (congrArg Sum.inr h))
    · have hl := ihl hc.1
      have hr := ihr hc.2
      constructor
      · intro x
        cases x with
        | inl x => exact hl.diagonal x
        | inr x => exact hr.diagonal x
      · intro x y hxy
        cases x with
        | inl x =>
          cases y with
          | inl y => exact hl.reverse x y (by intro h; exact hxy (congrArg Sum.inl h))
          | inr y => rfl
        | inr x =>
          cases y with
          | inl y => rfl
          | inr y => exact hr.reverse x y (by intro h; exact hxy (congrArg Sum.inr h))

/-- `lem:order` Ordered cotrees are transitive. -/
theorem ordered_transitive {s : Shape} (c : Cotree s) (hc : c.Ordered) :
    ∀ x y z, c.arc x y = true → c.arc y z = true → c.arc x z = true := by
  revert hc
  induction c with
  | tip =>
    intro _ x y z hxy
    simp [Cotree.arc] at hxy
  | fork m l r ihl ihr =>
    intro hc
    cases m <;> simp only [Cotree.Ordered] at hc
    · have hl := ihl hc.1
      have hr := ihr hc.2
      intro x y z hxy hyz
      cases x <;> cases y <;> cases z
      · exact hl _ _ _ hxy hyz
      · rfl
      · cases hyz
      · rfl
      · cases hxy
      · cases hxy
      · cases hyz
      · exact hr _ _ _ hxy hyz
    · have hl := ihl hc.1
      have hr := ihr hc.2
      intro x y z hxy hyz
      cases x <;> cases y <;> cases z
      · exact hl _ _ _ hxy hyz
      · cases hyz
      · cases hxy
      · cases hxy
      · rfl
      · cases hyz
      · rfl
      · exact hr _ _ _ hxy hyz

/-- `lem:price` The two backward block sums partition the cross weight. -/
theorem back_partition {a b : Shape} (T : Rel (Shape.fork a b).Leaf)
    (w : Weight (Shape.fork a b).Leaf) (hT : Tournament T) :
    backLR T w + backRL T w = crossWeight w := by
  unfold backLR backRL crossWeight
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro y _
  rw [hT.reverse (.inl x) (.inr y) (by simp)]
  cases T (.inl x) (.inr y) <;> simp

private theorem sum_blocks {a b : Shape}
    (f : (Shape.fork a b).Leaf → (Shape.fork a b).Leaf → ℕ) :
    (∑ x, ∑ y, f x y) =
      (∑ x : a.Leaf, ∑ y : a.Leaf, f (.inl x) (.inl y)) +
      (∑ x : b.Leaf, ∑ y : b.Leaf, f (.inr x) (.inr y)) +
      ∑ x : a.Leaf, ∑ y : b.Leaf,
        (f (.inl x) (.inr y) + f (.inr y) (.inl x)) := by
  have hs : (∑ x : b.Leaf, ∑ y : a.Leaf, f (.inr x) (.inl y)) =
      ∑ y : a.Leaf, ∑ x : b.Leaf, f (.inr x) (.inl y) := by
    exact Finset.sum_comm
  simp only [Fintype.sum_sum_type, Finset.sum_add_distrib]
  rw [hs]
  let leftLeft := ∑ x : a.Leaf, ∑ y : a.Leaf, f (.inl x) (.inl y)
  let leftRight := ∑ x : a.Leaf, ∑ y : b.Leaf, f (.inl x) (.inr y)
  let rightLeft := ∑ y : a.Leaf, ∑ x : b.Leaf, f (.inr x) (.inl y)
  let rightRight := ∑ x : b.Leaf, ∑ y : b.Leaf, f (.inr x) (.inr y)
  change (leftLeft + rightLeft) + (leftRight + rightRight) =
    (leftLeft + rightRight) + (leftRight + rightLeft)
  ac_rfl

private theorem cross_literal {a b : Shape} (m : Mode)
    (T : Rel (Shape.fork a b).Leaf) (w : Weight (Shape.fork a b).Leaf)
    (hT : Tournament T) (hw : SymmetricWeight w) :
    (∑ x : a.Leaf, ∑ y : b.Leaf,
      (mismatch (T (.inl x) (.inr y)) m.lr (w (.inl x) (.inr y)) +
       mismatch (T (.inr y) (.inl x)) m.rl (w (.inr y) (.inl x)))) =
      crossCost m T w := by
  cases m <;>
    simp only [crossCost, crossWeight, backLR, backRL, Finset.mul_sum]
  all_goals
    apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro y _
    rw [hT.reverse (.inl x) (.inr y) (by simp), hw (.inr y) (.inl x)]
    cases T (.inl x) (.inr y) <;> simp [mismatch, Mode.lr, Mode.rl, two_mul]

/-- `lem:price` The recursive cost counts literal directed edits. -/
theorem editCost_eq_literal {s : Shape} (T : Rel s.Leaf) (w : Weight s.Leaf)
    (c : Cotree s) (hT : Tournament T) (hw : SymmetricWeight w) :
    editCost T w c = literalCost T w c := by
  induction c with
  | tip =>
    have hfalse (x y : Shape.tip.Leaf) : T x y = false := by
      rw [Subsingleton.elim y x]
      exact hT.diagonal x
    simp [editCost, literalCost, Cotree.arc, mismatch, hfalse]
  | @fork a b m l r ihl ihr =>
    have hl := tournament_pull (Sum.inl : a.Leaf → (Shape.fork a b).Leaf)
      Sum.inl_injective T hT
    have hr := tournament_pull (Sum.inr : b.Leaf → (Shape.fork a b).Leaf)
      Sum.inr_injective T hT
    have wl := symmetric_pull Sum.inl w hw
    have wr := symmetric_pull Sum.inr w hw
    have hsplit := sum_blocks (a := a) (b := b)
      (fun x y => mismatch (T x y) ((Cotree.fork m l r).arc x y) (w x y))
    change literalCost T w (Cotree.fork m l r) = _ at hsplit
    rw [hsplit]
    simp only [Cotree.arc]
    rw [cross_literal m T w hT hw]
    change editCost (pull Sum.inl T) (pull Sum.inl w) l +
        editCost (pull Sum.inr T) (pull Sum.inr w) r + crossCost m T w =
      literalCost (pull Sum.inl T) (pull Sum.inl w) l +
        literalCost (pull Sum.inr T) (pull Sum.inr w) r + crossCost m T w
    rw [ihl (pull Sum.inl T) (pull Sum.inl w) hl wl,
      ihr (pull Sum.inr T) (pull Sum.inr w) hr wr]

/-- `thm:round` Rounding gives an ordered cotree. -/
theorem round_ordered {s : Shape} (T : Rel s.Leaf) (w : Weight s.Leaf)
    (c : Cotree s) : (round T w c).Ordered := by
  induction c with
  | tip => trivial
  | fork m l r ihl ihr =>
    have il := ihl (pull Sum.inl T) (pull Sum.inl w)
    have ir := ihr (pull Sum.inr T) (pull Sum.inr w)
    cases m <;> simp only [round]
    · split <;> exact ⟨il, ir⟩
    · split <;> exact ⟨il, ir⟩
    · exact ⟨il, ir⟩
    · exact ⟨il, ir⟩

private theorem round_recursive_le {s : Shape} (T : Rel s.Leaf) (w : Weight s.Leaf)
    (c : Cotree s) (hT : Tournament T) : editCost T w (round T w c) ≤ editCost T w c := by
  induction c with
  | tip => exact le_rfl
  | @fork a b m l r ihl ihr =>
    have hl := tournament_pull (Sum.inl : a.Leaf → (Shape.fork a b).Leaf)
      Sum.inl_injective T hT
    have hr := tournament_pull (Sum.inr : b.Leaf → (Shape.fork a b).Leaf)
      Sum.inr_injective T hT
    have il := ihl (pull Sum.inl T) (pull Sum.inl w) hl
    have ir := ihr (pull Sum.inr T) (pull Sum.inr w) hr
    have hp := back_partition T w hT
    cases m <;> simp only [round]
    · split <;> simp only [editCost, crossCost] <;> omega
    · split <;> simp only [editCost, crossCost] <;> omega
    · simp only [editCost, crossCost]
      omega
    · simp only [editCost, crossCost]
      omega

/-- `thm:round` Rounding does not increase the cost. -/
theorem round_literal_le {s : Shape} (T : Rel s.Leaf) (w : Weight s.Leaf)
    (c : Cotree s) (hT : Tournament T) (hw : SymmetricWeight w) :
    literalCost T w (round T w c) ≤ literalCost T w c := by
  rw [← editCost_eq_literal T w (round T w c) hT hw,
    ← editCost_eq_literal T w c hT hw]
  exact round_recursive_le T w c hT

private theorem ordered_pair_error {s : Shape} (T : Rel s.Leaf) (w : Weight s.Leaf)
    (c : Cotree s) (hT : Tournament T) (hw : SymmetricWeight w)
    (hc : c.Ordered) (x y : s.Leaf) :
    mismatch (T x y) (c.arc x y) (w x y) =
      backwardTerm T w c x y + backwardTerm T w c y x := by
  have ho := ordered_tournament c hc
  by_cases hxy : x = y
  · subst y
    simp [backwardTerm, mismatch, hT.diagonal, ho.diagonal]
  · unfold backwardTerm
    rw [hT.reverse x y hxy, ho.reverse x y hxy, hw y x]
    cases T x y <;> cases c.arc x y <;> simp [mismatch]

/-- `lem:double` Order cost is twice its backward weight. -/
theorem ordered_cost_twice {s : Shape} (T : Rel s.Leaf) (w : Weight s.Leaf)
    (c : Cotree s) (hT : Tournament T) (hw : SymmetricWeight w)
    (hc : c.Ordered) : literalCost T w c = 2 * backwardCost T w c := by
  have hs : (∑ x, ∑ y, backwardTerm T w c y x) =
      ∑ x, ∑ y, backwardTerm T w c x y := by
    exact Finset.sum_comm
  unfold literalCost
  simp_rw [ordered_pair_error T w c hT hw hc]
  simp only [Finset.sum_add_distrib]
  rw [hs]
  unfold backwardCost
  omega

/-- `lem:double` The rounded order has backward weight at most half of the original price. -/
theorem round_feedback_bound {s : Shape} (T : Rel s.Leaf) (w : Weight s.Leaf)
    (c : Cotree s) (hT : Tournament T) (hw : SymmetricWeight w) :
    2 * backwardCost T w (round T w c) ≤ literalCost T w c := by
  rw [← ordered_cost_twice T w (round T w c) hT hw (round_ordered T w c)]
  exact round_literal_le T w c hT hw

/-- `thm:budgets` Each cotree class containing the orders has the same thresholds. -/
theorem all_budget_equivalence {V : Type*} (C : CotreeClass) (hC : ContainsOrders C)
    (T : Rel V) (w : Weight V) (hT : Tournament T) (hw : SymmetricWeight w)
    (budget : ℕ) :
    EditFeasible C T w budget ↔ RankingFeasible T w (budget / 2) := by
  constructor
  · rintro ⟨s, lab, c, _, hcost⟩
    have ht := tournament_pull lab lab.injective T hT
    have htW := symmetric_pull lab w hw
    refine ⟨s, lab, round (pull lab T) (pull lab w) c,
      round_ordered _ _ c, ?_⟩
    have hb := round_feedback_bound (pull lab T) (pull lab w) c ht htW
    omega
  · rintro ⟨s, lab, c, ho, hcost⟩
    refine ⟨s, lab, c, hC s c ho, ?_⟩
    have ht := tournament_pull lab lab.injective T hT
    have htW := symmetric_pull lab w hw
    rw [ordered_cost_twice (pull lab T) (pull lab w) c ht htW ho]
    omega

/-- `thm:budgets` The Fitch threshold at twice the ranking budget is exact. -/
theorem fitch_edit_iff_ranking {V : Type*} (T : Rel V) (w : Weight V)
    (hT : Tournament T) (hw : SymmetricWeight w) (k : ℕ) :
    EditFeasible fitchClass T w (2 * k) ↔ RankingFeasible T w k := by
  have hc : ContainsOrders fitchClass := fun _ c ho => ordered_fitch c ho
  simpa using all_budget_equivalence fitchClass hc T w hT hw (2 * k)

/-- `thm:budgets` The directed cograph threshold at twice the ranking budget is exact. -/
theorem cograph_edit_iff_ranking {V : Type*} (T : Rel V) (w : Weight V)
    (hT : Tournament T) (hw : SymmetricWeight w) (k : ℕ) :
    EditFeasible cographClass T w (2 * k) ↔ RankingFeasible T w k := by
  have hc : ContainsOrders cographClass := fun _ _ _ => trivial
  simpa using all_budget_equivalence cographClass hc T w hT hw (2 * k)

/-- `thm:budgets` A least ordering cost doubles to the least edit cost. -/
theorem optimum_doubles {V : Type*} (C : CotreeClass) (hC : ContainsOrders C)
    (T : Rel V) (w : Weight V) (hT : Tournament T) (hw : SymmetricWeight w)
    (opt : ℕ) (hopt : IsLeast (RankingValues T w) opt) :
    IsLeast (EditValues C T w) (2 * opt) := by
  constructor
  · rcases hopt.1 with ⟨s, lab, c, ho, heq⟩
    refine ⟨s, lab, c, hC s c ho, ?_⟩
    rw [ordered_cost_twice (pull lab T) (pull lab w) c
      (tournament_pull lab lab.injective T hT) (symmetric_pull lab w hw) ho, heq]
  · intro k hk
    rcases hk with ⟨s, lab, c, _, heq⟩
    let d := round (pull lab T) (pull lab w) c
    have hd : d.Ordered := round_ordered _ _ c
    have hlo := hopt.2 (show backwardCost (pull lab T) (pull lab w) d ∈
        RankingValues T w from ⟨s, lab, d, hd, rfl⟩)
    have hbound := round_feedback_bound (pull lab T) (pull lab w) c
      (tournament_pull lab lab.injective T hT) (symmetric_pull lab w hw)
    dsimp [d] at hlo
    omega

/-- `cor:ratio` Rounding preserves each rational approximation factor. -/
theorem approximation_transfer {s : Shape} (T : Rel s.Leaf) (w : Weight s.Leaf)
    (c : Cotree s) (hT : Tournament T) (hw : SymmetricWeight w)
    (p q opt : ℕ) (happrox : q * literalCost T w c ≤ p * (2 * opt)) :
    q * backwardCost T w (round T w c) ≤ p * opt := by
  have hb := Nat.mul_le_mul_left q (round_feedback_bound T w c hT hw)
  have d := hb.trans happrox
  rw [Nat.mul_left_comm q 2,Nat.mul_left_comm p 2] at d
  omega

/-- `cor:ratio` An ordered solution transfers its approximation guarantee to editing. -/
theorem approximation_lift {s : Shape} (T : Rel s.Leaf) (w : Weight s.Leaf)
    (c : Cotree s) (hT : Tournament T) (hw : SymmetricWeight w)
    (hc : c.Ordered) (p q opt : ℕ)
    (happrox : q * backwardCost T w c ≤ p * opt) :
    q * literalCost T w c ≤ p * (2 * opt) := by
  rw [ordered_cost_twice T w c hT hw hc]
  rw [Nat.mul_left_comm q 2,Nat.mul_left_comm p 2]
  exact Nat.mul_le_mul_left _ happrox

/-- `lem:comb` A marked comb realizes the comb order. -/
theorem marked_comb_explains (n : ℕ) :
    ∀ x y, (markedComb n).xenology x y = (combOrder n).arc x y := by
  induction n with
  | zero => intro x y; rfl
  | succ n ih =>
    intro x y
    cases x <;> cases y <;> first | rfl | exact ih _ _

/-- `lem:comb` The comb gives an ordered cotree. -/
theorem comb_ordered (n : ℕ) : (combOrder n).Ordered := by
  induction n with
  | zero => trivial
  | succ n ih => exact ⟨trivial, ih⟩

/-- `lem:comb` The comb with n forks has n plus one leaves. -/
theorem comb_leaf_count (n : ℕ) : Fintype.card (combShape n).Leaf = n + 1 := by
  induction n with
  | zero =>
    change Fintype.card Unit = 1
    decide +kernel
  | succ n ih =>
    change Fintype.card (Unit ⊕ (combShape n).Leaf) = n + 1 + 1
    rw [Fintype.card_sum, ih]
    have hu : Fintype.card Unit = 1 := by decide +kernel
    omega

end FitchEditing
