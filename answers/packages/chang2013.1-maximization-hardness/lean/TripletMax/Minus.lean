module

public import TripletMax.Triples

@[expose] public section

namespace TripletMax

theorem minus_linear (c : Goal) (t : Tree) (P : Profile)
    (ht : WellFormed t) (h : Present t P) :
    minusTotal c t P = P.length * baseCost c + slope c * dupTotal t P := by
  induction P with
  | nil => simp [minusTotal,dupTotal]
  | cons q P ih =>
    change minusCost c t q + minusTotal c t P =
      (P.length+1) * baseCost c + slope c * (dup t q.taxa q.resolution + dupTotal t P)
    rw [minus_entry c t q ht (h _ (by simp)), ih (fun x hx => h x (by simp [hx])),
      Nat.add_mul,Nat.one_mul,Nat.mul_add]
    omega

/-- `lem:profile` Affine transformation of all restricted scores. -/
theorem minus_score (c : Goal) (P : Profile) (t : Tree) (h : Feasible P t) :
    minusTotal c t (complement P) = tripThreshold c P.length (agreement t P) := by
  have hp := feasible_present _ _ h
  rw [minus_linear _ _ _ h.1 ((present_complement_iff _ _).mpr hp),
    complement_length, complement_dup_score _ _ h.1 hp, tripThreshold]

/-- `thm:minus` Every restricted score preserves the decision witness. -/
theorem minus_decision (c : Goal) (P : Profile) (k : ℕ) (K : Tree → Prop) :
    (∃ t, Feasible (complement P) t ∧ K t ∧
      tripThreshold c P.length k ≤ minusTotal c t (complement P)) ↔
    (∃ t, Feasible P t ∧ K t ∧ k ≤ agreement t P) := by
  apply exists_congr
  intro t
  rw [complement_feasible_iff]
  apply and_congr_right
  intro ht
  rw [minus_score c P t ht, tripThreshold, tripThreshold]
  apply and_congr Iff.rfl
  cases c <;> simp only [baseCost,slope] <;> omega

/-- `cor:mixtures` Weighted sum of restricted scores. -/
theorem mixed_minus (weights : List (Goal × ℕ)) (P : Profile) (t : Tree)
    (ht : Feasible P t) :
    (weights.map (fun p => p.2 * minusTotal p.1 t (complement P))).sum =
      (weights.map (fun p => p.2 * tripThreshold p.1 P.length 0)).sum +
      (weights.map (fun p => p.2 * slope p.1)).sum * agreement t P := by
  induction weights with
  | nil => simp
  | cons p tail ih =>
    rw [List.map_cons, List.sum_cons, ih, minus_score _ _ _ ht, List.map_cons, List.sum_cons,
      List.map_cons, List.sum_cons]
    simp only [tripThreshold]
    ring

/-- `lem:errors` Scale bound for arbitrary restricted scores. -/
theorem minus_scaled (c : Goal) (m C d : ℕ) (h : m ≤ d * C) :
    tripThreshold c m C ≤ (2 * d * baseCost c + slope c * (d+1)) * C := by
  unfold tripThreshold
  calc
    _ ≤ 2 * (d*C) * baseCost c + slope c * (d*C + C) := by
      exact Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h))
        (Nat.mul_le_mul_left _ (Nat.add_le_add_right h _))
    _ = _ := by ring

/-- `lem:errors` Gap transfer for arbitrary restricted scores. -/
theorem minus_gap (c : Goal) (m C z : ℕ) :
    tripThreshold c m C - tripThreshold c m z = slope c * (C-z) := by
  cases c <;> simp only [tripThreshold, baseCost, slope] <;> omega

/-- `lem:profile` The explicit gene trees realize the specified taxon union. -/
theorem genes_union (P : Profile) : species (genes P) = usedTaxa P := by
  induction P with
  | nil => rfl
  | cons q P ih =>
    change leaves (gene q.taxa q.resolution) ∪ species (genes P) = _
    rw [(gene_on _ _).2,ih]
    rfl

theorem genes_dup (t : Tree) (P : Profile) :
    utility 0 1 t (genes P) = dupTotal t P := by
  induction P with
  | nil => rfl
  | cons q P ih =>
    change linear 0 1 t (gene q.taxa q.resolution) + utility 0 1 t (genes P) = _
    simp [linear,gene_dup,ih,dupTotal]

/-- `lem:profile` The full species tree gives the same duplication identity. -/
theorem direct_dup (P : Profile) (t : Tree) (h : Feasible P t) :
    total .D t (genes (complement P)) = P.length + agreement t P := by
  have m := reconciliation_identity .D t (genes (complement P)) h.1 (by decide)
  simp only [debit,offset,dcWeight,dupWeight,Nat.zero_mul,add_zero,genes_dup] at m
  exact m.trans (complement_dup_score t P h.1 (feasible_present _ _ h))

/-- `lem:cost` The RF event score is the sum of cluster distances. -/
theorem rf_family (P : Family) (t : Tree) : total .RF t P = sumRF t P := by
  rfl

/-- `lem:errors` Rational relative error transfer for any nonnegative affine mixture. -/
theorem affine_error (m C c ε d a s : ℚ) (hε : 0 ≤ ε) (ha : 0 ≤ a) (hs : 0 ≤ s)
    (hbound : m ≤ d * C)
    (happrox : (1 - ε) * (2*m*a + s*(m+C)) ≤ 2*m*a + s*(m+c)) :
    (s - (2*d*a + s*(d+1))*ε)*C ≤ s*c := by
  have le := mul_le_mul_of_nonneg_left hbound
    (mul_nonneg hε (add_nonneg (mul_nonneg (by decide : (0 : ℚ) ≤ 2) ha) hs))
  nlinarith

end TripletMax
