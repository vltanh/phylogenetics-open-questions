import BestSplitCuts.Metric

/-! A common guard column removes the need for adjacent opposite-profile gaps.
The costs below are evaluated on actual emitted residue/gap symbols, not on a
surrogate that assumes the cut formula. -/
namespace BestSplitCuts
open scoped BigOperators

def allowed (p : List Move) : Prop :=
  p.IsChain (fun a b => ¬(a = .H ∧ b = .V) ∧ ¬(a = .V ∧ b = .H))

def GuardLegal (p : List Move) : Prop := consumed p = (2, 2) ∧ allowed p

/-- First three residues are the data alphabet; residue3 is the common guard. -/
def guardDistance (a b : Fin 4) : ℚ :=
  if a = b then 0 else if a = 3 ∨ b = 3 then 3 else 6

def guardInitial (a b : Fin 3) : ℚ := if a = b then 0 else 6

def residueAt (a : Fin 3) (i : ℕ) : Fin 4 := if i = 0 then a.castSucc else 3

def emit (a : Fin 3) (side : Bool) (i j : ℕ) : Move → Option (Fin 4)
  | .H => if side then some (residueAt a i) else none
  | .V => if side then none else some (residueAt a j)
  | .D => some (residueAt a (if side then i else j))

def emittedCost : Option (Fin 4) → Option (Fin 4) → ℚ
  | none, none => 0
  | some a, some b => guardDistance a b
  | _, _ => 1

/-- Literal two-row SP parser. Every move advances the appropriate profile
index, and a residue-gap column costs one. -/
def guardPairCost (a b : Fin 3) (sa sb : Bool) (i j : ℕ) : List Move → ℚ
  | [] => 0
  | d :: p => emittedCost (emit a sa i j d) (emit b sb i j d) +
      match d with
      | .H => guardPairCost a b sa sb (i + 1) j p
      | .V => guardPairCost a b sa sb i (j + 1) p
      | .D => guardPairCost a b sa sb (i + 1) (j + 1) p

variable {V E : Type*} [Fintype E]

def guardCost (u v : E → V) (w : E → ℚ) (label : V → Fin 3)
    (x : V → Bool) (p : List Move) : ℚ :=
  ∑ e, w e * guardPairCost (label (u e)) (label (v e)) (x (u e)) (x (v e)) 0 0 p

def guardBase (u v : E → V) (w : E → ℚ) (label : V → Fin 3) : ℚ :=
  ∑ e, w e * guardInitial (label (u e)) (label (v e))

def guardGain (u v : E → V) (w : E → ℚ) (label : V → Fin 3)
    (x : V → Bool) : ℚ :=
  ∑ e, w e * (guardInitial (label (u e)) (label (v e)) - 5) *
    cutBit (x (u e)) (x (v e))

def guardBest (u v : E → V) (w : E → ℚ) (label : V → Fin 3) (x : V → Bool) : ℚ :=
  min (guardBase u v w label) (guardBase u v w label - guardGain u v w label x)

/-- All four metric axioms are checked over the fixed four-residue alphabet. -/
theorem guard_metric :
    (∀ a : Fin 4, guardDistance a a = 0) ∧
    (∀ a b : Fin 4, a ≠ b → 0 < guardDistance a b) ∧
    (∀ a b : Fin 4, guardDistance a b = guardDistance b a) ∧
    (∀ a b c : Fin 4, guardDistance a c ≤ guardDistance a b + guardDistance b c) := by decide +kernel

/-- Complete enumeration for two profile columns with opposite adjacent gaps forbidden. -/
theorem guard_legal_words (p : List Move) :
    GuardLegal p ↔ p = [.D, .D] ∨ p = [.H, .D, .V] ∨ p = [.V, .D, .H] := by
  constructor
  · rintro ⟨hc, ha⟩
    have hl : p.length ≤ 4 := by simpa [hc] using length_bound p
    cases p with
    | nil => simp [consumed] at hc
    | cons a p =>
        cases p with
        | nil => cases a <;> simp [consumed] at hc
        | cons b p =>
            cases p with
            | nil => cases a <;> cases b <;> simp_all [consumed, allowed]
            | cons c p =>
                cases p with
                | nil => cases a <;> cases b <;> cases c <;> simp_all [consumed, allowed]
                | cons d p =>
                    cases p with
                    | nil => cases a <;> cases b <;> cases c <;> cases d <;>
                        simp_all [consumed, allowed]
                    | cons e p => simp only [List.length_cons] at hl; omega
  · rintro (rfl | rfl | rfl) <;> simp [GuardLegal, consumed, allowed]

/-- Exhaustive literal evaluation of every data-letter pair and side assignment. -/
theorem guard_pair_values : ∀ a b : Fin 3, ∀ sa sb : Bool,
    guardPairCost a b sa sb 0 0 [.D, .D] = guardInitial a b ∧
    guardPairCost a b sa sb 0 0 [.H, .D, .V] =
      guardInitial a b - (guardInitial a b - 5) * cutBit sa sb ∧
    guardPairCost a b sa sb 0 0 [.V, .D, .H] =
      guardInitial a b - (guardInitial a b - 5) * cutBit sa sb := by decide +kernel

theorem guard_path_costs (u v : E → V) (w : E → ℚ) (label : V → Fin 3)
    (x : V → Bool) :
    guardCost u v w label x [.D, .D] = guardBase u v w label ∧
    guardCost u v w label x [.H, .D, .V] = guardBase u v w label - guardGain u v w label x ∧
    guardCost u v w label x [.V, .D, .H] = guardBase u v w label - guardGain u v w label x := by
  refine ⟨?_, ?_, ?_⟩
  · apply Finset.sum_congr rfl
    intro e _
    rw [(guard_pair_values _ _ _ _).1]
  · unfold guardCost guardBase guardGain
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro e _
    rw [(guard_pair_values _ _ _ _).2.1]
    ring
  · unfold guardCost guardBase guardGain
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro e _
    rw [(guard_pair_values _ _ _ _).2.2]
    ring

theorem guardBest_exact (u v : E → V) (w : E → ℚ) (label : V → Fin 3)
    (x : V → Bool) :
    (∀ p, GuardLegal p → guardBest u v w label x ≤ guardCost u v w label x p) ∧
    (∃ p, GuardLegal p ∧ guardCost u v w label x p = guardBest u v w label x) := by
  have hc := guard_path_costs u v w label x
  constructor
  · intro p hp
    rcases (guard_legal_words p).mp hp with rfl | rfl | rfl
    · rw [hc.1]; exact min_le_left _ _
    · rw [hc.2.1]; exact min_le_right _ _
    · rw [hc.2.2]; exact min_le_right _ _
  · by_cases h : guardBase u v w label ≤ guardBase u v w label - guardGain u v w label x
    · refine ⟨[.D, .D], by simp [GuardLegal, consumed, allowed], ?_⟩
      rw [hc.1, guardBest, min_eq_left h]
    · refine ⟨[.H, .D, .V], by simp [GuardLegal, consumed, allowed], ?_⟩
      rw [hc.2.1, guardBest, min_eq_right (le_of_not_ge h)]

theorem guarded_lift_baseline (u v : E → V) :
    guardBase (liftFirst u v) (liftSecond u v) (fun _ => 1) colour = 18 * Fintype.card E := by
  simp [guardBase, guardInitial, lifted_colours, Fintype.card_prod] <;> ring

theorem guarded_lift_gain (u v : E → V) (x : LiftVertex V E → Bool) :
    guardGain (liftFirst u v) (liftSecond u v) (fun _ => 1) colour x = liftCutValue u v x := by
  unfold guardGain
  simp only [guardInitial, lifted_colours, ↓reduceIte, one_mul]
  norm_num only
  rw [Fintype.sum_prod_type]
  simp [Fin.sum_univ_three, liftFirst, liftSecond, liftCutValue]

theorem guarded_lift_best (u v : E → V) (x : LiftVertex V E → Bool) :
    guardBest (liftFirst u v) (liftSecond u v) (fun _ => 1) colour x =
      18 * Fintype.card E - liftCutValue u v x := by
  have hn : 0 ≤ liftCutValue u v x := by
    apply Finset.sum_nonneg
    intro e _
    exact add_nonneg (add_nonneg (cutBit_nonneg _ _) (cutBit_nonneg _ _)) (cutBit_nonneg _ _)
  unfold guardBest
  rw [guarded_lift_baseline, guarded_lift_gain, min_eq_right (by linarith)]

/-- Fixed four-letter, two-column hardness without adjacent opposite gaps. -/
theorem guarded_alignment_threshold [Nonempty E] (u v : E → V) (k : ℚ) :
    (∃ x : V → Bool, k ≤ cutValue u v x) ↔
    (∃ y : LiftVertex V E → Bool, Proper y ∧ ∃ p, GuardLegal p ∧
      guardCost (liftFirst u v) (liftSecond u v) (fun _ => 1) colour y p ≤
        16 * Fintype.card E - k) := by
  rw [cut_threshold u v k]
  constructor
  · rintro ⟨y, hy, hcut⟩
    obtain ⟨p, hp, heq⟩ := (guardBest_exact (liftFirst u v) (liftSecond u v) (fun _ => 1) colour y).2
    refine ⟨y, hy, p, hp, ?_⟩
    rw [heq, guarded_lift_best]
    linarith
  · rintro ⟨y, hy, p, hp, hcost⟩
    refine ⟨y, hy, ?_⟩
    have hb := (guardBest_exact (liftFirst u v) (liftSecond u v) (fun _ => 1) colour y).1 p hp
    rw [guarded_lift_best] at hb
    linarith

theorem guarded_optimum_transfer [Nonempty E] (u v : E → V) (x : V → Bool)
    (hx : ∀ z : V → Bool, cutValue u v z ≤ cutValue u v x) :
    Proper (extendCut u v x) ∧
    guardCost (liftFirst u v) (liftSecond u v) (fun _ => 1) colour
        (extendCut u v x) [.H, .D, .V] = 16 * Fintype.card E - cutValue u v x ∧
    ∀ y : LiftVertex V E → Bool, Proper y → ∀ p, GuardLegal p →
      16 * Fintype.card E - cutValue u v x ≤
        guardCost (liftFirst u v) (liftSecond u v) (fun _ => 1) colour y p := by
  refine ⟨extension_proper u v x, ?_, ?_⟩
  · rw [(guard_path_costs _ _ _ _ _).2.1, guarded_lift_baseline, guarded_lift_gain, lift_attained]
    ring
  · intro y _ p hp
    have hb := (guardBest_exact (liftFirst u v) (liftSecond u v) (fun _ => 1) colour y).1 p hp
    rw [guarded_lift_best] at hb
    have hl := lift_bound u v y
    have hm := hx (fun a => y (.original a))
    linarith

end BestSplitCuts
