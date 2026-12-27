module

public import TreeSwap.Swaps

@[expose] public section

namespace TreeSwap
open Finset

theorem split_distance_routes {V E : Type*} [DecidableEq E]
    (edges : Finset E) (length : E → ℝ) (side : E → V → Bool)
    (x c y : V) (between : CutBetween side x c y) :
    splitDistance edges length side x y =
      splitDistance edges length side x c + splitDistance edges length side c y := by
  unfold splitDistance
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro e he
  have h := between e
  cases hx : side e x <;> cases hc : side e c <;> cases hy : side e y <;>
    simp_all

theorem separator_cones {V E C : Type*} [DecidableEq V] [DecidableEq E]
    [DecidableEq C] (edges : Finset E) (length : E → ℝ)
    (side : E → V → Bool) (cert : SeparatorCertificate V E C side)
    (U : Finset V) (w r : V → ℝ) (y : V) :
    separatorCones cert (splitDistance edges length side) U w r y =
      coneSum (splitDistance edges length side) U w r y := by
  classical
  let d := splitDistance edges length side
  unfold separatorCones coneSum
  simp only [← sum_sub_distrib]
  rw [sum_comm]
  apply sum_congr rfl
  intro x hx
  obtain ⟨c, hc, huniq⟩ := cert.unique_route x y
  have hlocal (z : C) :
      ((if x ∈ cert.whole z then
          w x * hinge (r x - d x (cert.hub z)) (d (cert.hub z) y) else 0) -
       (if x ∈ cert.blocked z y then
          w x * hinge (r x - d x (cert.hub z)) (d (cert.hub z) y) else 0)) =
       if x ∈ cert.whole z ∧ x ∉ cert.blocked z y then
         w x * hinge (r x - d x (cert.hub z)) (d (cert.hub z) y) else 0 := by
    by_cases hw : x ∈ cert.whole z
    · by_cases hb : x ∈ cert.blocked z y <;> simp [hw, hb]
    · have hb : x ∉ cert.blocked z y := fun hb => hw (cert.blocked_subset z y hb)
      simp [hw, hb]
  dsimp [d] at hlocal
  simp_rw [hlocal]
  rw [sum_eq_single c]
  · simp only [hc.2.1, hc.2.2, not_false_eq_true, and_self, if_true]
    have hd := split_distance_routes edges length side x (cert.hub c) y
      (cert.between x y c hc.1 hc.2.1 hc.2.2)
    change w x * hinge (r x - d x (cert.hub c)) (d (cert.hub c) y) =
      w x * hinge (r x) (d x y)
    congr 1
    unfold hinge
    congr 1
    dsimp [d] at *
    linarith
  · intro z hz hzc
    have hn : ¬ (x ∈ cert.whole z ∧ x ∉ cert.blocked z y) := by
      intro hroute
      exact hzc (huniq z ⟨hz, hroute⟩)
    simp only [if_neg hn]
  · intro hcnot
    exact (hcnot hc.1).elim

theorem certified_swap_scores {V E C : Type*} [DecidableEq V] [DecidableEq E]
    [DecidableEq C] (edges : Finset E) (length : E → ℝ)
    (side : E → V → Bool) (cert : SeparatorCertificate V E C side)
    (U S : Finset V) (w : V → ℝ) (a b : V → V)
    (pairs : ∀ x ∈ U, NearestPair (splitDistance edges length side) S x (a x) (b x))
    (m f : V) :
    cost (splitDistance edges length side) U w (exchange S m f) -
        cost (splitDistance edges length side) U w S =
      certificateScore cert (splitDistance edges length side) U w
        (fun x => splitDistance edges length side x (a x))
        (fun x => splitDistance edges length side x (b x)) a m f := by
  unfold certificateScore
  simp only [separator_cones]
  exact swap_delta_formula (splitDistance edges length side) U S w a b pairs m f

end TreeSwap
