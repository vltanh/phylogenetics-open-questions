module

public import FitchEditing.Positions

@[expose] public section

namespace FitchEditing

open Finset
open scoped Classical
variable {V : Type} {R T : Rel V} {w : Weight V}

variable [Fintype V] {s : Shape} {b j k : ℕ}

/-- `lem:transport` Bijections preserve the edit bill. -/
theorem charge_pull (T R : Rel V) (w : Weight V) (lab : s.Leaf ≃ V) (c : Cotree s)
    (same : ∀ x y, R (lab x) (lab y) = c.arc x y) :
    literalCost (pull lab T) (pull lab w) c = charge T R w := by
  unfold literalCost charge
  apply Fintype.sum_equiv lab
  intro x
  apply Fintype.sum_equiv lab
  intro y
  rw [same];rfl

/-- `lem:prices` The total cost is the sum of deletion and insertion prices. -/
theorem charge_split (T R : Rel V) (w : Weight V) :
    charge T R w = difference T R w + difference R T w := by
  unfold charge difference
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro y _
  cases T x y <;> cases R x y <;> simp [mismatch]

/-- `lem:prices` A permutation pays its backward cost in each operation. -/
theorem order_changes (hT : Tournament T) (hw : SymmetricWeight w) (p : Position V) :
    difference T (inOrder p) w = reversals T w p ∧
    difference (inOrder p) T w = reversals T w p := by
  constructor
  · unfold difference reversals inOrder
    apply sum_congr rfl
    intro x _
    apply sum_congr rfl
    intro y _
    rcases lt_trichotomy (p x) (p y) with a|a|a
    · simp [a,not_lt.mpr a.le]
    · have := p.injective a
      subst y
      simp [hT.diagonal]
    · simp [a,not_lt.mpr a.le]
  · unfold difference reversals inOrder
    rw [sum_comm]
    apply sum_congr rfl
    intro x _
    apply sum_congr rfl
    intro y _
    by_cases eq : x = y
    · subst y;simp
    rw [hT.reverse x y eq,hw y x]
    simp [Bool.and_comm]

/-- `lem:transport` The backward weight equals the reversed input weight of a permutation. -/
theorem backward_equal (T : Rel V) (w : Weight V) (hw : SymmetricWeight w)
    (p : Position V) (lab : s.Leaf ≃ V) (c : Cotree s)
    (eq : ∀ x y, inOrder p (lab x) (lab y) = c.arc x y) :
    backwardCost (pull lab T) (pull lab w) c = reversals T w p := by
  unfold backwardCost reversals
  rw [sum_comm]
  apply Fintype.sum_equiv lab
  intro x
  apply Fintype.sum_equiv lab
  intro y
  simp only [backwardTerm,← eq,inOrder,pull]
  rw [hw (lab y) (lab x),Bool.and_comm]

/-- `lem:transport` Ordered cotree and permutation ranking thresholds agree. -/
theorem ranking_fast [Nonempty V] (T : Rel V) (w : Weight V) (hw : SymmetricWeight w)
    (k : ℕ) : RankingFeasible T w k ↔ FAST T w k := by
  constructor
  · rintro ⟨s,lab,c,ho,cost⟩
    obtain ⟨p,e⟩ := ordered_position lab c ho
    rw [backward_equal T w hw p lab c e] at cost
    exact ⟨p,cost⟩
  · rintro ⟨p,cost⟩
    obtain ⟨s,lab,c,ho,e⟩ := order_cotree p
    exact ⟨s,lab,c,ho,(backward_equal T w hw p lab c e).trans_le cost⟩

/-- `lem:transport` The cotree threshold is exact for literal tree editing. -/
theorem address_edits [Nonempty V] (T : Rel V) (w : Weight V) (b : ℕ) :
    Edits T w b ↔ EditFeasible fitchClass T w b := by
  constructor
  · rintro ⟨R,h,cost⟩
    obtain ⟨s,lab,c,ok,d⟩ := (models_iff _).2.mp h
    exact ⟨s,lab,c,ok,(charge_pull T R w lab c d).trans_le cost⟩
  · rintro ⟨s,lab,c,ok,cost⟩
    let R := pull lab.symm c.arc
    have d (x y) : R (lab x) (lab y) = c.arc x y := by simp [R,pull]
    exact ⟨R,(models_iff _).2.mpr ⟨s,lab,c,ok,d⟩,(charge_pull T R w lab c d).symm.trans_le cost⟩

/-- `thm:total` The total budget threshold is exact for an arbitrary finite tournament. -/
theorem edits_fast (T : Rel V) (w : Weight V) (hT : Tournament T)
    (hw : SymmetricWeight w) (b : ℕ) : Edits T w b ↔ FAST T w (b / 2) := by
  cases isEmpty_or_nonempty V with
  | inl empty =>
    let p := Fintype.equivFin V
    have e : Edits T w b := ⟨inOrder p,order_explained _,by simp [charge]⟩
    have f : FAST T w (b / 2) := ⟨p,by simp [reversals]⟩
    exact iff_of_true e f
  | inr full =>
    have hc : ContainsOrders fitchClass := fun _ c ho => ordered_fitch c ho
    rw [address_edits,all_budget_equivalence _ hc _ _ hT hw,ranking_fast _ _ hw]

/-- `thm:caps` Ranking within the smaller cap suffices. -/
theorem caps_upper (hT : Tournament T) (hw : SymmetricWeight w) (h : FAST T w (min j k)) :
    Caps T w j k := by
  obtain ⟨p,hp⟩ := h
  obtain ⟨a,b⟩ := order_changes hT hw p
  exact ⟨inOrder p,order_explained p,a.trans_le (hp.trans (min_le_left _ _)),
    b.trans_le (hp.trans (min_le_right _ _))⟩

/-- `thm:caps` Feasibility implies a ranking within half the sum of the caps. -/
theorem caps_lower (hT : Tournament T) (hw : SymmetricWeight w) (h : Caps T w j k) :
    FAST T w ((j+k) / 2) := by
  obtain ⟨R,ok,a,b⟩ := h
  exact (edits_fast _ _ hT hw _).mp ⟨R,ok,(charge_split T R w).trans_le (Nat.add_le_add a b)⟩

/-- `thm:caps` Equal deletion and insertion caps give exactly the ranking threshold. -/
theorem caps_fast (T : Rel V) (w : Weight V) (hT : Tournament T)
    (hw : SymmetricWeight w) (k : ℕ) : Caps T w k k ↔ FAST T w k := by
  refine ⟨fun h => ?_,fun h => caps_upper hT hw (by simpa using h)⟩
  have d := caps_lower hT hw h
  rwa [show (k+k)/2 = k by omega] at d

/-- `thm:caps` Adjacent caps give the ranking threshold at their minimum. -/
theorem balanced_caps (T : Rel V) (w : Weight V) (hT : Tournament T)
    (hw : SymmetricWeight w) (j k : ℕ) (a : j ≤ k+1) (b : k ≤ j+1) :
    Caps T w j k ↔ FAST T w (min j k) := by
  refine ⟨fun h => ?_,caps_upper hT hw⟩
  have d := caps_lower hT hw h
  rwa [show (j+k)/2 = min j k by omega] at d

/-- `thm:attain` An optimal order simultaneously minimizes the sum and the larger of the two prices. -/
theorem attained (T : Rel V) (w : Weight V) (hT : Tournament T) (hw : SymmetricWeight w) :
    ∃ p : Position V, Explained (inOrder p) ∧
      (∀ q, reversals T w p ≤ reversals T w q) ∧
      difference T (inOrder p) w = reversals T w p ∧
      difference (inOrder p) T w = reversals T w p ∧
      charge T (inOrder p) w = 2 * reversals T w p ∧
      ∀ R, Explained R → charge T (inOrder p) w ≤ charge T R w ∧
        reversals T w p ≤ max (difference T R w) (difference R T w) := by
  have existsFast : ∃ k, FAST T w k :=
    ⟨_,Fintype.equivFin V,le_rfl⟩
  obtain ⟨p,hp⟩ := Nat.find_spec existsFast
  have best (q : Position V) : reversals T w p ≤ reversals T w q :=
    hp.trans (Nat.find_min' existsFast ⟨q,le_rfl⟩)
  obtain ⟨a,b⟩ := order_changes hT hw p
  have e : charge T (inOrder p) w = 2 * reversals T w p := by
    rw [charge_split,a,b,two_mul]
  refine ⟨p,order_explained _,fun q => best q,a,b,e,?_⟩
  intro R ok
  obtain ⟨q,hq⟩ := (edits_fast T w hT hw (charge T R w)).mp ⟨R,ok,le_rfl⟩
  have f := best q
  have g := charge_split T R w
  omega

end FitchEditing
