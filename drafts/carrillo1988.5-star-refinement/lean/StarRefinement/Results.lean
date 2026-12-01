module
public import StarRefinement.Defs
public section
noncomputable section
namespace StarRefinement

theorem block_bijection (T : Profile α k p) (A : Aln α k) :
    compatible T A ↔ ∃! B : Fin (p+1) → Aln α k,
      (∀ j, aligns (B j) (T.slots j)) ∧ interleave B T.anchors = A := by
  -- Cut before and after each successive live center letter. Since none of
  -- the remaining columns has a center letter, its cut index is forced.
  sorry

theorem cost_append (d : Price α) (b : Fin k → Nat) (A B : Aln α k) :
    cost d b (A ++ B) = cost d b A + cost d b B := by
  simp [cost]

theorem independent_minima (I : Type*) [Fintype I] (X : I → Type*) (f : ∀ j, X j → ℝ)
    (x : ∀ j, X j) (best : ∀ j y, f j (x j) ≤ f j y) (H : ℝ) (z : ∀ j, X j) :
    H + ∑ j, f j (x j) ≤ H + ∑ j, f j (z j) := by
  exact add_le_add_left (Finset.sum_le_sum (fun i _ => best i (z i))) H

theorem refinement_value (T : Profile α k p) (d : Price α) (hd : good d) :
    refineValue T d = (∑ j, priceColumn d (fun _ => 1) (T.anchors j)) +
      ∑ j, optimum d (fun _ => 1) (T.slots j) := by
  -- Use block_bijection and additivity of the list sum. All minima are
  -- attained because the width of a clean alignment is bounded by input size.
  sorry

theorem grouped_value (d : Price α) (hd : good d) (g : Fin k → Option (Fin h))
    (v : Fin h → List α) (nonempty : ∀ i, v i ≠ []) (different : Function.Injective v)
    (covered : ∀ i, ∃ j, g j = some i) :
    optimum d (fun _ => 1) (grouped g v) =
      emptyOffset d g v + optimum d (fun i => multiplicity g (some i)) v := by
  -- Choose representatives independently and average cross-class scores;
  -- duplicating each chosen row realizes the reverse inequality.
  sorry

theorem last_column (d : Price α) (b : Fin h → Nat) (v : Fin h → List α)
    (x : Fin h → Nat) (bounded : ∀ i, x i ≤ (v i).length) (live : ∃ i, 0 < x i) (z : ℝ) :
    (∃ A, aligns A (prefixWords v x) ∧ cost d b A = z) ↔
    ∃ J : Finset (Fin h), J.Nonempty ∧ (∀ i ∈ J, 0 < x i) ∧
      ∃ B, aligns B (prefixWords v (previous x J)) ∧
        cost d b B + priceColumn d b (lastCol v x J) = z := by
  -- Remove the last column of A and take its non-gap support; conversely
  -- append lastCol and use positivity exactly on J.
  sorry

theorem table_size (v : Fin h → List α) :
    Fintype.card ((i : Fin h) → Fin ((v i).length+1)) *
      Fintype.card (Finset (Fin h)) = (∏ i, ((v i).length+1))*2^h := by
  simp [Fintype.card_pi]

theorem metric_incumbent (d : Price α) (hd : metric d) (w : Fin k → List α)
    (hk : 2 ≤ k) (c : Fin k) (center : ∀ i, starSum d w c ≤ starSum d w i)
    (A : Aln α k) (spokes : optimalSpokes d w c A) :
    (k : ℝ)*cost d (fun _ => 1) A ≤ 2*((k : ℝ)-1)*lower d w ∧
      lower d w ≤ optimum d (fun _ => 1) w := by
  -- Sum each column triangle through c, then average the k center sums.
  sorry

theorem allowance_drop (U V L d x : ℝ) (decrease : V ≤ U) :
    (U-L+d) - (V-L+d) = U-V ∧ (x ≤ V-L+d → x ≤ U-L+d) := by
  constructor
  · ring
  · intro hx
    linarith

theorem data_center_margin (lengths dist : Fin m → ℝ) (i : Fin m)
    (triangle : ∀ j, lengths j - lengths i ≤ dist j) :
    (m : ℝ) + (∑ j, lengths j) + lengths i ≤
      lengths i + m * (1 + lengths i) + ∑ j, dist j := by
  have h := Finset.sum_le_sum (s := Finset.univ) (fun j _ => triangle j)
  rw [Finset.sum_sub_distrib] at h
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  nlinarith

theorem gadget_unique (w : Fin m → List Bool) (live : ∀ i, w i ≠ []) (i : Fin (2*m+1))
    (other : i ≠ 0) : starSum unitPrice (gadget w) 0 < starSum unitPrice (gadget w) i ∧
    ∃! P : List (PairCol Mark), pairLegal P (gadget w 0) (gadget w i) ∧
      pairCost unitPrice P = distance unitPrice (gadget w 0) (gadget w i) := by
  -- A length-difference optimum has only matches and insertions. The unique
  -- delimiter pins its embedding; the strict center inequalities follow by
  -- summing triangle inequalities against the m data rows.
  sorry

theorem gadget_value (w : Fin m → List Bool) (live : ∀ i, w i ≠ []) :
    starValue unitPrice (gadget w) 0 = (offset w : ℝ) + optimum unitPrice (fun _ => 1) w := by
  -- First anchor: m gaps and m+1 zeroes. Delimiter: all equal. Only the
  -- suffix slot survives, with m+1 empty words. Apply refinement_value.
  sorry

theorem decision_shift (w : Fin m → List Bool) (live : ∀ i, w i ≠ []) (B : ℝ) :
    starValue unitPrice (gadget w) 0 ≤ (offset w : ℝ) + B ↔
      optimum unitPrice (fun _ => 1) w ≤ B := by
  rw [gadget_value w live]
  exact add_le_add_iff_left _

end StarRefinement
