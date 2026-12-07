module

public import ReversibleSnap.Defs

public section

open scoped BigOperators

namespace ReversibleSnap

theorem six_leaf_caterpillar_no_center :
    ∀ i : Fin 4, ∃ j : Fin 4, 1 < (i.val - j.val) + (j.val - i.val) := by
  sorry

theorem depth_legality {I P : Type*} (D : ℕ) (inner : I → ℕ)
    (boundary : P → I) :
    ((∀ i, inner i ≤ D) ∧ (∀ p, D < inner (boundary p) + 1)) ↔
    ((∀ i, inner i ≤ D) ∧ (∀ p, inner (boundary p) = D)) := by
  sorry

theorem slot_base (a b : ℕ) :
    slotCount 0 a b =
      (if (a, b) = (1, 0) then 1 else 0) + (if (a, b) = (0, 1) then 1 else 0) := by
  sorry

theorem slot_convolution (h a b : ℕ) :
    slotCount (h + 1) a b =
      (if (a, b) = (1, 0) then 1 else 0) +
      ∑ i ∈ Finset.range (a + 1), ∑ j ∈ Finset.range (b + 1),
        slotCount h i j * slotCount h (a - i) (b - j) := by
  sorry

theorem slot_capacity (h : ℕ) :
    (∀ s ∈ legalShapes h, s.tips + s.ports ≤ 2^h) ∧
      ∃ s ∈ legalShapes h, s.tips + s.ports = 2^h := by
  sorry

theorem centered_slot_capacity (h ports : ℕ) :
    (∀ slots : Fin ports → Slot, (∀ i, slots i ∈ legalShapes h) →
      ∑ i, ((slots i).tips + (slots i).ports) ≤ ports * 2^h) ∧
      ∃ slots : Fin ports → Slot, (∀ i, slots i ∈ legalShapes h) ∧
        ∑ i, ((slots i).tips + (slots i).ports) = ports * 2^h := by
  sorry

theorem snap_proposal_symmetry {T F : Type*} [Fintype T] [Fintype F]
    (count : F → T → ℝ) (centers : ℝ) (t u : T) :
    snapProposal count centers t u = snapProposal count centers u t := by
  sorry

theorem snap_normalization {T F : Type*} [Fintype T] [Fintype F]
    (count : F → T → ℝ) (centers : ℝ) (hc : 0 < centers)
    (hnonnegative : ∀ f t, 0 ≤ count f t)
    (htotal : ∀ t, ∑ f, count f t = centers) (t : T) :
    (∑ u, snapProposal count centers t u) = 1 := by
  sorry

theorem balanced_ball_fraction (m : ℕ) (hm : 3 ≤ m) :
    ((m.factorial : ℚ) * (2 : ℚ)^(m - 2) * ((m - 2).factorial : ℚ)) /
      (6 * (2 : ℚ)^(m - 3) * ((2 * m - 4).factorial : ℚ)) =
    ((m : ℚ) * ((m - 1 : ℕ) : ℚ)) /
      (3 * ((2 * m - 4).choose (m - 2) : ℚ)) := by
  sorry

theorem psa_trace_acceptance {T B A : Type*}
    (backbone : A → T → B) (h : A → B → B → ℝ)
    (pluck insert : T → A → ℝ) (w : T → ℝ)
    (a : A) (t u : T)
    (hs : h a (backbone a t) (backbone a u) = h a (backbone a u) (backbone a t))
    (hh : 0 < h a (backbone a t) (backbone a u))
    (hp : 0 < w t * pluck t a * insert u a) :
    acceptFlow (w t * tracedProposal backbone h pluck insert a t u)
      (w u * tracedProposal backbone h pluck insert a u t) =
      (w t * tracedProposal backbone h pluck insert a t u) *
      min 1 ((w u * pluck u a * insert t a) / (w t * pluck t a * insert u a)) := by
  sorry

theorem psa_trace_balance {A : Type*} [Fintype A]
    (forward reverse : A → ℝ)
    (hf : ∀ a, 0 ≤ forward a) (hr : ∀ a, 0 ≤ reverse a) :
    (∑ a, acceptFlow (forward a) (reverse a)) =
      ∑ a, acceptFlow (reverse a) (forward a) := by
  sorry

theorem boundary_minimum {I P O : Type*} [Fintype I] [Fintype P] [Fintype O]
    [Nonempty I] [Nonempty O] [DecidableEq P] (core : I → ℝ) (outside : P → I → O → ℝ) :
    minCost (fun x : I × (P → O) => core x.1 + ∑ p, outside p x.1 (x.2 p)) =
      minCost (fun i => core i + ∑ p, minCost (outside p i)) := by
  sorry

end ReversibleSnap
