module
public import StarRefinement.Defs
public import StarRefinement.LastColumn
public import StarRefinement.RefinementValue
public import StarRefinement.MetricIncumbent
public import StarRefinement.GadgetUnique
public import StarRefinement.GroupedValue
public import StarRefinement.GadgetValue
public section
noncomputable section
namespace StarRefinement

theorem block_bijection (T : Profile α k p) (A : Aln α k) :
    compatible T A ↔ ∃! B : Fin (p+1) → Aln α k,
      (∀ j, aligns (B j) (T.slots j)) ∧ interleave B T.anchors = A := by
  exact block_bijection_core T A

theorem cost_append (d : Price α) (b : Fin k → Nat) (A B : Aln α k) :
    cost d b (A ++ B) = cost d b A + cost d b B := by
  simp [cost]

theorem independent_minima (I : Type*) [Fintype I] (X : I → Type*) (f : ∀ j, X j → ℝ)
    (x : ∀ j, X j) (best : ∀ j y, f j (x j) ≤ f j y) (H : ℝ) (z : ∀ j, X j) :
    H + ∑ j, f j (x j) ≤ H + ∑ j, f j (z j) := by
  have sum_le := Finset.sum_le_sum (s := Finset.univ) (fun i _ => best i (z i))
  linarith

theorem refinement_value (T : Profile α k p) (d : Price α) (hd : good d) :
    refineValue T d = (∑ j, priceColumn d (fun _ => 1) (T.anchors j)) +
      ∑ j, optimum d (fun _ => 1) (T.slots j) := by
  exact refinement_value_core T d

theorem grouped_value (d : Price α) (hd : good d) (g : Fin k → Option (Fin h))
    (v : Fin h → List α) (nonempty : ∀ i, v i ≠ []) (different : Function.Injective v)
    (covered : ∀ i, ∃ j, g j = some i) :
    optimum d (fun _ => 1) (grouped g v) =
      emptyOffset d g v + optimum d (fun i => multiplicity g (some i)) v := by
  exact grouped_value_core d hd g v covered

theorem last_column (d : Price α) (b : Fin h → Nat) (v : Fin h → List α)
    (x : Fin h → Nat) (bounded : ∀ i, x i ≤ (v i).length) (live : ∃ i, 0 < x i) (z : ℝ) :
    (∃ A, aligns A (prefixWords v x) ∧ cost d b A = z) ↔
    ∃ J : Finset (Fin h), J.Nonempty ∧ (∀ i ∈ J, 0 < x i) ∧
      ∃ B, aligns B (prefixWords v (previous x J)) ∧
        cost d b B + priceColumn d b (lastCol v x J) = z := by
  exact last_column_core d b v x bounded live z

/-- Manuscript theorem `dp`, in the original concrete alignment model. -/
theorem table_size (v : Fin h → List α) :
    Fintype.card ((i : Fin h) → Fin ((v i).length+1)) *
      Fintype.card (Finset (Fin h)) = (∏ i, ((v i).length+1))*2^h := by
  simp [Fintype.card_pi]

theorem metric_incumbent (d : Price α) (hd : metric d) (w : Fin k → List α)
    (hk : 2 ≤ k) (c : Fin k) (center : ∀ i, starSum d w c ≤ starSum d w i)
    (A : Aln α k) (spokes : optimalSpokes d w c A) :
    (k : ℝ)*cost d (fun _ => 1) A ≤ 2*((k : ℝ)-1)*lower d w ∧
      lower d w ≤ optimum d (fun _ => 1) w := by
  exact metric_incumbent_core d hd w hk c center A spokes

/-- Manuscript theorem `ratio`, in the original concrete alignment model. -/
theorem allowance_drop (U V L d x : ℝ) (decrease : V ≤ U) :
    (U-L+d) - (V-L+d) = U-V ∧ (x ≤ V-L+d → x ≤ U-L+d) := by
  constructor
  · ring
  · intro hx
    linarith


theorem gadget_unique (w : Fin m → List Bool) (live : ∀ i, w i ≠ []) (i : Fin (2*m+1))
    (other : i ≠ 0) : starSum unitPrice (gadget w) 0 < starSum unitPrice (gadget w) i ∧
    ∃! P : List (PairCol Mark), pairLegal P (gadget w 0) (gadget w i) ∧
      pairCost unitPrice P = distance unitPrice (gadget w 0) (gadget w i) := by
  exact gadget_unique_core w live i other

theorem gadget_value (w : Fin m → List Bool) (live : ∀ i, w i ≠ []) :
    starValue unitPrice (gadget w) 0 = (offset w : ℝ) + optimum unitPrice (fun _ => 1) w := by
  exact gadget_value_core w

/-- Manuscript theorem `hard`, in the original concrete alignment model. -/
theorem decision_shift (w : Fin m → List Bool) (live : ∀ i, w i ≠ []) (B : ℝ) :
    starValue unitPrice (gadget w) 0 ≤ (offset w : ℝ) + B ↔
      optimum unitPrice (fun _ => 1) w ≤ B := by
  rw [gadget_value w live]
  exact add_le_add_iff_left _

end StarRefinement
