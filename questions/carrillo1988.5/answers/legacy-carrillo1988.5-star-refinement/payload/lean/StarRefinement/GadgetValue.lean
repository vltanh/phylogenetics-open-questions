module
public import StarRefinement.GadgetProfile
public import StarRefinement.RefinementValue
@[expose] public noncomputable section
namespace StarRefinement
open scoped BigOperators

theorem first_anchor_cost (m : ℕ) :
    priceColumn (unitPrice (α := Mark)) (fun _ : Fin (2*m+1) => 1) firstAnchor = (m:ℝ)*(m+1) := by
  have row (x : Option Mark) : (∑ i : Fin (2*m+1),unitPrice x (firstAnchor i)) =
      ((m:ℝ)+1)*unitPrice x (some (some false))+(m:ℝ)*unitPrice x none := by
    rw [index_sum_split]
    simp only [first_center,first_short,first_data,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul]
    ring
  have full := weighted_ordered_column unitPrice unit_metric.1 (fun _ : Fin (2*m+1) => 1) firstAnchor
  simp only [Nat.cast_one,one_mul,mul_one] at full
  simp_rw [row] at full
  rw [index_sum_split] at full
  simp [first_center,first_short,first_data,unitPrice] at full
  nlinarith

theorem gadget_anchor_sum (w : Fin m → List Bool) :
    (∑ j : Fin 2,priceColumn unitPrice (fun _ => 1) ((gadgetProfile w).anchors j)) = (m:ℝ)*(m+1) := by
  have first : (gadgetProfile w).anchors 0 = firstAnchor := by simp [gadgetProfile,gadgetAnchors]
  have second : (gadgetProfile w).anchors 1 = fun _ => some none := by simp [gadgetProfile,gadgetAnchors]
  rw [Fin.sum_univ_two,first,second,first_anchor_cost]
  simp [priceColumn,unitPrice]

theorem gadget_slot_zero (w : Fin m → List Bool) : (gadgetProfile w).slots 0 = fun _ => [] := by
  funext i
  simp [gadgetProfile,gadgetSlots]

theorem gadget_slot_one (w : Fin m → List Bool) : (gadgetProfile w).slots 1 = fun _ => [] := by
  funext i
  simp [gadgetProfile,gadgetSlots]

theorem gadget_slot_two (w : Fin m → List Bool) :
    (gadgetProfile w).slots 2 = grouped gadgetClass (fun a => (w a).map some) := by
  rfl

theorem gadget_empty_offset (w : Fin m → List Bool) :
    emptyOffset unitPrice gadgetClass (fun a => (w a).map some) =
      ((m:ℝ)+1)*∑ a,((w a).length:ℝ) := by
  unfold emptyOffset
  rw [class_empty_count]
  simp only [class_multiplicity,Nat.cast_one,one_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  simp [unitPrice,List.map_map,Function.comp_def]

theorem gadget_last_slot (w : Fin m → List Bool) :
    optimum unitPrice (fun _ => 1) ((gadgetProfile w).slots 2) =
      ((m:ℝ)+1)*(∑ a,((w a).length:ℝ))+optimum unitPrice (fun _ => 1) w := by
  rw [gadget_slot_two,grouped_value_core unitPrice unit_metric.1 gadgetClass (fun a => (w a).map some)
    (fun a => ⟨dataIndex a,class_data a⟩),gadget_empty_offset]
  simp only [class_multiplicity]
  rw [option_optimum]

/-- Manuscript theorem `hard`, in the original concrete alignment model. -/
theorem gadget_value_core (w : Fin m → List Bool) :
    starValue unitPrice (gadget w) 0 = (offset w:ℝ)+optimum unitPrice (fun _ => 1) w := by
  rw [starValue_profile,refinement_value_core,gadget_anchor_sum,Fin.sum_univ_three,
    gadget_slot_zero,gadget_slot_one,optimum_empty,gadget_last_slot]
  simp only [zero_add,add_zero,offset,Nat.cast_add,Nat.cast_mul,Nat.cast_sum,Nat.cast_one]
  ring

end StarRefinement
