module
public import SparseConsensus.Defs

public section
open scoped Classical

namespace SparseConsensus

theorem maxList_nonneg (l : List ℚ) : 0 ≤ maxList l := by
  induction l with
  | nil => simp [maxList]
  | cons x xs ih => exact le_trans ih (le_max_right _ _)

theorem le_maxList_of_mem {l : List ℚ} {x : ℚ} (h : x ∈ l) : x ≤ maxList l := by
  induction l with
  | nil => simp at h
  | cons y ys ih =>
      rcases List.mem_cons.mp h with rfl | hx
      · exact le_max_left _ _
      · exact le_trans (ih hx) (le_max_right _ _)

theorem maxList_le {l : List ℚ} {b : ℚ} (h0 : 0 ≤ b)
    (h : ∀ x ∈ l, x ≤ b) : maxList l ≤ b := by
  induction l with
  | nil => simpa [maxList] using h0
  | cons x xs ih =>
      apply max_le
      · exact h x (by simp)
      · exact ih (fun y hy => h y (by simp [hy]))

theorem maxList_attains (l : List ℚ) :
    maxList l = 0 ∨ ∃ x ∈ l, x = maxList l := by
  induction l with
  | nil => exact Or.inl rfl
  | cons x xs ih =>
      by_cases hx : maxList xs ≤ x
      · exact Or.inr ⟨x, by simp, by simp [maxList, max_eq_left hx]⟩
      · have hle : x ≤ maxList xs := le_of_lt (lt_of_not_ge hx)
        rcases ih with hz | ⟨y, hy, heq⟩
        · exact Or.inl (by simpa [maxList, max_eq_right hle] using hz)
        · exact Or.inr ⟨y, by simp [hy], by simpa [maxList, max_eq_right hle] using heq⟩

theorem maxList_eq_of_mem_iff {l r : List ℚ}
    (h : ∀ x, x ∈ l ↔ x ∈ r) : maxList l = maxList r := by
  apply le_antisymm
  · exact maxList_le (maxList_nonneg r) (fun x hx => le_maxList_of_mem ((h x).mp hx))
  · exact maxList_le (maxList_nonneg l) (fun x hx => le_maxList_of_mem ((h x).mpr hx))

theorem mem_predLabels {E : Finset Point} {f : Point → ℚ} {p : Point} {v : ℚ} :
    v ∈ predLabels E f p ↔ ∃ q ∈ E, Before q p ∧ f q = v := by
  constructor
  · intro h
    rcases List.mem_map.mp h with ⟨q, _, hq⟩
    exact ⟨q.val, (Finset.mem_filter.mp q.property).1,
      (Finset.mem_filter.mp q.property).2, hq⟩
  · rintro ⟨q, hq, hb, rfl⟩
    apply List.mem_map.mpr
    refine ⟨⟨q, Finset.mem_filter.mpr ⟨hq, hb⟩⟩, ?_, rfl⟩
    simp

theorem mem_boxLabels {E : Finset Point} {f : Point → ℚ} {I J : ℕ} {v : ℚ} :
    v ∈ boxLabels E f I J ↔ ∃ p ∈ E, InBox I J p ∧ f p = v := by
  simp [boxLabels, and_assoc]

theorem endpointScore_eq (E : Finset Point) (w : Point → ℚ) (p : Point) :
    endpointScore E w p = w p + maxList (predLabels E (endpointScore E w) p) := by
  rw [endpointScore]
  rfl

theorem weight_le_endpoint (E : Finset Point) (w : Point → ℚ) (p : Point) :
    w p ≤ endpointScore E w p := by
  rw [endpointScore_eq]
  exact le_add_of_nonneg_right (maxList_nonneg _)

theorem predecessor_le_endpoint {E : Finset Point} {w : Point → ℚ}
    {p q : Point} (hq : q ∈ E) (hb : Before q p) :
    endpointScore E w q + w p ≤ endpointScore E w p := by
  rw [endpointScore_eq E w p]
  have h : endpointScore E w q ≤ maxList (predLabels E (endpointScore E w) p) :=
    le_maxList_of_mem (mem_predLabels.mpr ⟨q, hq, hb, rfl⟩)
  linarith

theorem chain_head_mem {E : Finset Point} {p : Point} {tail : List Point}
    (h : IsChain E (p :: tail)) : p ∈ E := by
  cases h with
  | singleton hp => exact hp
  | extend hp _ _ => exact hp

theorem chain_weight_le_endpoint {E : Finset Point} {w : Point → ℚ}
    {l : List Point} (h : IsChain E l) :
    ∀ p tail, l = p :: tail → chainWeight w l ≤ endpointScore E w p := by
  induction h with
  | nil => intro p tail heq; cases heq
  | @singleton p hp =>
      intro q tail heq
      cases heq
      simpa [chainWeight] using weight_le_endpoint E w p
  | @extend p q tail hp hb hc ih =>
      intro a rest heq
      cases heq
      have hprev := ih q tail rfl
      have hstep := predecessor_le_endpoint (w := w) (chain_head_mem hc) hb
      simp only [chainWeight, List.map_cons, List.sum_cons] at *
      linarith

theorem chain_below_head {E : Finset Point} {l : List Point} (h : IsChain E l) :
    ∀ p tail, l = p :: tail → ∀ q ∈ l, q.1 ≤ p.1 ∧ q.2 ≤ p.2 := by
  induction h with
  | nil => intro p tail heq; cases heq
  | singleton hp =>
      intro p tail heq q hq
      cases heq
      simp only [List.mem_singleton] at hq
      subst q
      exact ⟨le_rfl, le_rfl⟩
  | @extend p q tail hp hb hc ih =>
      intro a rest heq x hx
      cases heq
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨le_rfl, le_rfl⟩
      · have hprev := ih q tail rfl x hx
        exact ⟨le_trans hprev.1 (le_of_lt hb.1),
          le_trans hprev.2 (le_of_lt hb.2)⟩

/-- Every Bellman label is realized by an actual increasing chain. -/
theorem endpoint_attained (E : Finset Point) (w : Point → ℚ) (p : Point)
    (hp : p ∈ E) :
    ∃ tail, IsChain E (p :: tail) ∧ chainWeight w (p :: tail) = endpointScore E w p := by
  have aux : ∀ r, ∀ p : Point, p.1 = r → p ∈ E →
      ∃ tail, IsChain E (p :: tail) ∧
        chainWeight w (p :: tail) = endpointScore E w p := by
    intro r
    induction r using Nat.strong_induction_on with
    | ind r ih =>
      intro p hr hp
      rcases maxList_attains (predLabels E (endpointScore E w) p) with hz | ⟨v, hv, heq⟩
      · refine ⟨[], IsChain.singleton hp, ?_⟩
        rw [endpointScore_eq E w p, hz]
        simp [chainWeight]
      · rcases mem_predLabels.mp hv with ⟨q, hq, hb, hqv⟩
        have hqr : q.1 < r := by simpa [hr] using hb.1
        rcases ih q.1 hqr q rfl hq with ⟨tail, hc, hs⟩
        refine ⟨q :: tail, IsChain.extend hp hb hc, ?_⟩
        rw [endpointScore_eq]
        simp only [chainWeight, List.map_cons, List.sum_cons] at hs ⊢
        rw [← heq, ← hqv]
        linarith
  exact aux p.1 p rfl hp

theorem rectangle_nonneg (E : Finset Point) (w : Point → ℚ) (I J : ℕ) :
    0 ≤ rectangleScore E w I J := maxList_nonneg _

theorem endpoint_le_rectangle {E : Finset Point} {w : Point → ℚ}
    {I J : ℕ} {p : Point} (hp : p ∈ E) (hb : InBox I J p) :
    endpointScore E w p ≤ rectangleScore E w I J :=
  le_maxList_of_mem (mem_boxLabels.mpr ⟨p, hp, hb, rfl⟩)

/-- The sparse Bellman specification solves every finite weighted instance. -/
theorem rectangle_optimal (E : Finset Point) (w : Point → ℚ) (I J : ℕ) :
    IsGreatest {v : ℚ | ∃ l, Admissible E I J l ∧ chainWeight w l = v}
      (rectangleScore E w I J) := by
  constructor
  · rcases maxList_attains (boxLabels E (endpointScore E w) I J) with hz | ⟨v, hv, heq⟩
    · refine ⟨[], ⟨IsChain.nil, by simp⟩, ?_⟩
      simpa [chainWeight, rectangleScore] using hz.symm
    · rcases mem_boxLabels.mp hv with ⟨p, hp, hb, hvalue⟩
      rcases endpoint_attained E w p hp with ⟨tail, hc, hs⟩
      refine ⟨p :: tail, ⟨hc, ?_⟩, ?_⟩
      · intro q hq
        have hle := chain_below_head hc p tail rfl q hq
        exact ⟨le_trans hle.1 hb.1, le_trans hle.2 hb.2⟩
      · exact hs.trans (hvalue.trans heq)
  · rintro v ⟨l, ⟨hc, hb⟩, rfl⟩
    cases l with
    | nil => simpa [chainWeight] using rectangle_nonneg E w I J
    | cons p tail =>
        exact le_trans (chain_weight_le_endpoint hc p tail rfl)
          (endpoint_le_rectangle (chain_head_mem hc) (hb p (by simp)))

theorem rectangle_mono {E : Finset Point} {w : Point → ℚ}
    {I J I' J' : ℕ} (hi : I ≤ I') (hj : J ≤ J') :
    rectangleScore E w I J ≤ rectangleScore E w I' J' := by
  apply maxList_le (rectangle_nonneg E w I' J')
  intro v hv
  rcases mem_boxLabels.mp hv with ⟨p, hp, hb, rfl⟩
  exact endpoint_le_rectangle hp ⟨le_trans hb.1 hi, le_trans hb.2 hj⟩

theorem corner_endpoint (E : Finset Point) (w : Point → ℚ) (I J : ℕ) :
    endpointScore E w (I + 1, J + 1) =
      w (I + 1, J + 1) + rectangleScore E w I J := by
  rw [endpointScore_eq]
  congr 1
  apply maxList_eq_of_mem_iff
  intro v
  rw [mem_predLabels, mem_boxLabels]
  constructor <;> rintro ⟨p, hp, hb, hv⟩
  · exact ⟨p, hp, ⟨by exact Nat.le_of_lt_succ hb.1,
      by exact Nat.le_of_lt_succ hb.2⟩, hv⟩
  · exact ⟨p, hp, ⟨Nat.lt_succ_of_le hb.1, Nat.lt_succ_of_le hb.2⟩, hv⟩

theorem rectangle_recurrence (E : Finset Point) (w : Point → ℚ) (I J : ℕ) :
    rectangleScore E w (I + 1) (J + 1) =
      max (rectangleScore E w I (J + 1))
        (max (rectangleScore E w (I + 1) J)
          (if (I + 1, J + 1) ∈ E then
            rectangleScore E w I J + w (I + 1, J + 1) else 0)) := by
  classical
  let c : ℚ := if (I + 1, J + 1) ∈ E then endpointScore E w (I + 1, J + 1) else 0
  have hshape : rectangleScore E w (I + 1) (J + 1) =
      max (rectangleScore E w I (J + 1)) (max (rectangleScore E w (I + 1) J) c) := by
    apply le_antisymm
    · apply maxList_le (le_trans (rectangle_nonneg E w I (J + 1)) (le_max_left _ _))
      intro v hv
      rcases mem_boxLabels.mp hv with ⟨p, hp, hb, rfl⟩
      by_cases hi : p.1 ≤ I
      · exact le_trans (endpoint_le_rectangle hp ⟨hi, hb.2⟩) (le_max_left _ _)
      · by_cases hj : p.2 ≤ J
        · exact le_trans (endpoint_le_rectangle hp ⟨hb.1, hj⟩)
            (le_trans (le_max_left _ _) (le_max_right _ _))
        · unfold InBox at hb
          have heq : p = (I + 1, J + 1) := Prod.ext (by omega) (by omega)
          subst p
          have hc : c = endpointScore E w (I + 1, J + 1) := by simp [c, hp]
          rw [← hc]
          exact le_trans (le_max_right _ _) (le_max_right _ _)
    · apply max_le
      · exact rectangle_mono (Nat.le_succ _) le_rfl
      · apply max_le
        · exact rectangle_mono le_rfl (Nat.le_succ _)
        · by_cases hp : (I + 1, J + 1) ∈ E
          · simpa [c, hp] using endpoint_le_rectangle (w := w) hp ⟨le_rfl, le_rfl⟩
          · simpa [c, hp] using rectangle_nonneg E w (I + 1) (J + 1)
  rw [hshape]
  simp only [c, corner_endpoint, add_comm]

theorem rectangle_zero_left {E : Finset Point} {w : Point → ℚ}
    (hpos : PositiveCoordinates E) (J : ℕ) : rectangleScore E w 0 J = 0 := by
  apply le_antisymm
  · apply maxList_le le_rfl
    intro v hv
    rcases mem_boxLabels.mp hv with ⟨p, hp, hb, _⟩
    unfold InBox at hb
    have hp0 := (hpos p hp).1
    omega
  · exact rectangle_nonneg E w 0 J

theorem rectangle_zero_right {E : Finset Point} {w : Point → ℚ}
    (hpos : PositiveCoordinates E) (I : ℕ) : rectangleScore E w I 0 = 0 := by
  apply le_antisymm
  · apply maxList_le le_rfl
    intro v hv
    rcases mem_boxLabels.mp hv with ⟨p, hp, hb, _⟩
    unfold InBox at hb
    have hp0 := (hpos p hp).2
    omega
  · exact rectangle_nonneg E w I 0

/-- Exact equality with the original rectangular recurrence, over rational weights. -/
theorem sparse_dense_value (E : Finset Point) (w : Point → ℚ)
    (hpos : PositiveCoordinates E) (I J : ℕ) :
    rectangleScore E w I J = denseScore E w I J := by
  induction I generalizing J with
  | zero => simpa [denseScore] using rectangle_zero_left (w := w) hpos J
  | succ I ih =>
      induction J with
      | zero => simpa [denseScore] using rectangle_zero_right (w := w) hpos (I + 1)
      | succ J jh =>
          rw [rectangle_recurrence, denseScore, ih (J + 1), ih J, jh]

end SparseConsensus
