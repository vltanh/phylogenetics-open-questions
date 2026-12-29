module

public import ExactAMA.Defs

@[expose] public section

set_option autoImplicit false

namespace ExactAMAChallenge

open ExactAMA

/-- A nondecreasing rank is constant on mutually reachable vertices. -/
theorem strongly_connected_same_rank {C : Type} (arc : C → C → Prop)
    (rank : C → ℕ) (x y : C) (h : ∀ u v, arc u v → rank u ≤ rank v)
    (hxy : Relation.ReflTransGen arc x y) (hyx : Relation.ReflTransGen arc y x) :
    rank x = rank y := by
  have hm {u v : C} (path : Relation.ReflTransGen arc u v) : rank u ≤ rank v := by
    induction path with
    | refl => exact le_rfl
    | tail _ edge ih => exact ih.trans (h _ _ edge)
  exact le_antisymm (hm hxy) (hm hyx)

/-- Mutual reachability is exactly the equality forced by every feasible rank. -/
theorem forced_rank_eq_iff {C : Type} (arc : C → C → Prop) (u v : C) :
    (∀ rank : C → ℕ, (∀ x y, arc x y → rank x ≤ rank y) → rank u = rank v) ↔
      Relation.ReflTransGen arc u v ∧ Relation.ReflTransGen arc v u := by
  classical
  have recover {x y : C}
      (h : ∀ rank : C → ℕ, (∀ i j, arc i j → rank i ≤ rank j) → rank x = rank y) :
      Relation.ReflTransGen arc x y := by
    let rank (z : C) : ℕ := if Relation.ReflTransGen arc x z then 1 else 0
    have hmono (i j : C) (hij : arc i j) : rank i ≤ rank j := by
      by_cases hi : Relation.ReflTransGen arc x i
      · have hj := hi.tail hij
        simp [rank, hi, hj]
      · simp [rank, hi]
    have he := h rank hmono
    have hx : Relation.ReflTransGen arc x x := .refl
    by_contra hy
    simp [rank, hx, hy] at he
  constructor
  · intro h
    exact ⟨recover h, recover (fun r hr => (h r hr).symm)⟩
  · intro h rank hr
    exact strongly_connected_same_rank arc rank u v hr h.1 h.2

/-- An optimizer for the retained terms loses at most the unused part of the omission bound. -/
theorem omission_bound {A : Type} (kept removed : A → ℝ) (upper : ℝ)
    (opt reducedOpt : A)
    (hRemoved : ∀ a, removed a ≤ upper)
    (hScore : ∀ a, kept a + removed a ≤ kept opt + removed opt)
    (hKept : ∀ a, kept a ≤ kept reducedOpt) :
    0 ≤ (kept opt + removed opt) - (kept reducedOpt + removed reducedOpt) ∧
      (kept opt + removed opt) - (kept reducedOpt + removed reducedOpt) ≤
        upper - removed reducedOpt := by
  constructor
  · exact sub_nonneg.mpr (hScore reducedOpt)
  · linarith [hKept opt, hRemoved opt]

/-- Increasing the false-match penalty cannot increase the expected false pairs of an optimum. -/
theorem false_pairs_monotone {A : Type} (tp fp : A → ℝ) (penalty1 penalty2 : ℝ)
    (a1 a2 : A) (hpenalty : penalty1 < penalty2)
    (h1 : ∀ a, tp a - penalty1 * fp a ≤ tp a1 - penalty1 * fp a1)
    (h2 : ∀ a, tp a - penalty2 * fp a ≤ tp a2 - penalty2 * fp a2) :
    fp a2 ≤ fp a1 := by
  by_contra h
  have hn : 0 < (penalty2 - penalty1) * (fp a2 - fp a1) :=
    mul_pos (sub_pos.mpr hpenalty) (sub_pos.mpr (lt_of_not_ge h))
  nlinarith [h1 a2, h2 a1]

/-- The one-residue AMA contribution equals one minus the mean pair disagreement. -/
theorem one_letter_mirkin (same : Bool) (truth : List Bool) (h : truth ≠ []) :
    oneLetterAMATerm same ((truth.filter id).length / (truth.length : ℝ)) =
      1 - (disagreements same truth : ℝ) / truth.length := by
  have hlen : (truth.length : ℝ) ≠ 0 := by
    exact_mod_cast (List.length_pos_of_ne_nil h).ne'
  have hsum : (truth.filter id).length + (truth.filter (fun b => !b)).length = truth.length := by
    clear h hlen
    induction truth with
    | nil => rfl
    | cons x xs ih => cases x <;> simp at * <;> omega
  cases same
  · have he : (fun b : Bool => b != false) = id := by funext b; cases b <;> rfl
    simp only [oneLetterAMATerm, Bool.false_eq_true, ite_false, disagreements, he]
    ring
  · have he : (fun b : Bool => b != true) = (fun b => !b) := by funext b; cases b <;> rfl
    simp only [oneLetterAMATerm, ite_true, disagreements, he]
    have hs' : ((truth.filter id).length : ℝ) +
        ((truth.filter (fun b => !b)).length : ℝ) = truth.length := by exact_mod_cast hsum
    field_simp [hlen]
    linarith

end ExactAMAChallenge
