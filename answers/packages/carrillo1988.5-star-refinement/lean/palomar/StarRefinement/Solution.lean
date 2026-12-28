module
public import StarRefinement.Results
public section
noncomputable section

namespace StarRefinementChallenge
open StarRefinement

theorem block_bijection (T : Profile α k p) (A : Aln α k) :
    compatible T A ↔ ∃! B : Fin (p+1) → Aln α k,
      (∀ j, aligns (B j) (T.slots j)) ∧ interleave B T.anchors = A := by
  exact StarRefinement.block_bijection T A

theorem cost_append (d : Price α) (b : Fin k → Nat) (A B : Aln α k) :
    cost d b (A ++ B) = cost d b A + cost d b B := by
  exact StarRefinement.cost_append d b A B

theorem independent_minima (I : Type*) [Fintype I] (X : I → Type*) (f : ∀ j, X j → ℝ)
    (x : ∀ j, X j) (best : ∀ j y, f j (x j) ≤ f j y) (H : ℝ) (z : ∀ j, X j) :
    H + ∑ j, f j (x j) ≤ H + ∑ j, f j (z j) := by
  exact StarRefinement.independent_minima I X f x best H z

theorem refinement_value (T : Profile α k p) (d : Price α) (hd : good d) :
    refineValue T d = (∑ j, priceColumn d (fun _ => 1) (T.anchors j)) +
      ∑ j, optimum d (fun _ => 1) (T.slots j) := by
  exact StarRefinement.refinement_value T d hd

theorem grouped_value (d : Price α) (hd : good d) (g : Fin k → Option (Fin h))
    (v : Fin h → List α) (nonempty : ∀ i, v i ≠ []) (different : Function.Injective v)
    (covered : ∀ i, ∃ j, g j = some i) :
    optimum d (fun _ => 1) (grouped g v) =
      emptyOffset d g v + optimum d (fun i => multiplicity g (some i)) v := by
  exact StarRefinement.grouped_value d hd g v nonempty different covered

theorem last_column (d : Price α) (b : Fin h → Nat) (v : Fin h → List α)
    (x : Fin h → Nat) (bounded : ∀ i, x i ≤ (v i).length) (live : ∃ i, 0 < x i) (z : ℝ) :
    (∃ A, aligns A (prefixWords v x) ∧ cost d b A = z) ↔
    ∃ J : Finset (Fin h), J.Nonempty ∧ (∀ i ∈ J, 0 < x i) ∧
      ∃ B, aligns B (prefixWords v (previous x J)) ∧
        cost d b B + priceColumn d b (lastCol v x J) = z := by
  exact StarRefinement.last_column d b v x bounded live z

theorem table_size (v : Fin h → List α) :
    Fintype.card ((i : Fin h) → Fin ((v i).length+1)) *
      Fintype.card (Finset (Fin h)) = (∏ i, ((v i).length+1))*2^h := by
  exact StarRefinement.table_size v

theorem metric_incumbent (d : Price α) (hd : metric d) (w : Fin k → List α)
    (hk : 2 ≤ k) (c : Fin k) (center : ∀ i, starSum d w c ≤ starSum d w i)
    (A : Aln α k) (spokes : optimalSpokes d w c A) :
    (k : ℝ)*cost d (fun _ => 1) A ≤ 2*((k : ℝ)-1)*lower d w ∧
      lower d w ≤ optimum d (fun _ => 1) w := by
  exact StarRefinement.metric_incumbent d hd w hk c center A spokes

theorem allowance_drop (U V L d x : ℝ) (decrease : V ≤ U) :
    (U-L+d) - (V-L+d) = U-V ∧ (x ≤ V-L+d → x ≤ U-L+d) := by
  exact StarRefinement.allowance_drop U V L d x decrease

theorem data_center_margin (lengths dist : Fin m → ℝ) (i : Fin m)
    (triangle : ∀ j, lengths j - lengths i ≤ dist j) :
    (m : ℝ) + (∑ j, lengths j) + lengths i ≤
      lengths i + m * (1 + lengths i) + ∑ j, dist j := by
  exact StarRefinement.data_center_margin lengths dist i triangle

theorem gadget_unique (w : Fin m → List Bool) (live : ∀ i, w i ≠ []) (i : Fin (2*m+1))
    (other : i ≠ 0) : starSum unitPrice (gadget w) 0 < starSum unitPrice (gadget w) i ∧
    ∃! P : List (PairCol Mark), pairLegal P (gadget w 0) (gadget w i) ∧
      pairCost unitPrice P = distance unitPrice (gadget w 0) (gadget w i) := by
  exact StarRefinement.gadget_unique w live i other

theorem gadget_value (w : Fin m → List Bool) (live : ∀ i, w i ≠ []) :
    starValue unitPrice (gadget w) 0 = (offset w : ℝ) + optimum unitPrice (fun _ => 1) w := by
  exact StarRefinement.gadget_value w live

theorem decision_shift (w : Fin m → List Bool) (live : ∀ i, w i ≠ []) (B : ℝ) :
    starValue unitPrice (gadget w) 0 ≤ (offset w : ℝ) + B ↔
      optimum unitPrice (fun _ => 1) w ≤ B := by
  exact StarRefinement.decision_shift w live B

end StarRefinementChallenge
