module
public import StarRefinement.GadgetUnique
public import StarRefinement.OptionWords
@[expose] public noncomputable section
namespace StarRefinement
open scoped BigOperators

def gadgetClass (i : Fin (2*m+1)) : Option (Fin m) :=
  if h : m < i.val then some ⟨i.val-(m+1),by omega⟩ else none

def firstAnchor (i : Fin (2*m+1)) : Option Mark :=
  if i.val = 0 ∨ m < i.val then some (some false) else none

def gadgetAnchors (j : Fin 2) : Col Mark (2*m+1) :=
  if j = 0 then firstAnchor else fun _ => some none

def gadgetSlots (w : Fin m → List Bool) (j : Fin 3) (i : Fin (2*m+1)) : List Mark :=
  if j.val = 2 then (gadgetClass i).elim [] (fun a => (w a).map some) else []

def gadgetProfile (w : Fin m → List Bool) : Profile Mark (2*m+1) 2 where
  center := 0
  anchors := gadgetAnchors
  slots := gadgetSlots w
  anchors_live := by intro j;by_cases zero : j = 0 <;> simp [gadgetAnchors,zero,firstAnchor]
  slots_empty := by intro j;simp [gadgetSlots,gadgetClass]

theorem class_center : gadgetClass (0 : Fin (2*m+1)) = none := by simp [gadgetClass]
theorem class_short (j : Fin m) : gadgetClass (shortIndex j) = none := by
  simp [gadgetClass,shortIndex,show ¬m < j.val+1 by omega]
theorem class_data (j : Fin m) : gadgetClass (dataIndex j) = some j := by
  simp [gadgetClass,dataIndex,show m < m+1+j.val by omega]

theorem first_center : firstAnchor (0 : Fin (2*m+1)) = some (some false) := by simp [firstAnchor]
theorem first_short (j : Fin m) : firstAnchor (shortIndex j) = none := by
  simp [firstAnchor,shortIndex,show ¬j.val+1 = 0 by omega,show ¬m < j.val+1 by omega]
theorem first_data (j : Fin m) : firstAnchor (dataIndex j) = some (some false) := by
  simp [firstAnchor,dataIndex,show m < m+1+j.val by omega]

theorem class_some_iff (i : Fin (2*m+1)) (a : Fin m) : gadgetClass i = some a ↔ i = dataIndex a := by
  constructor
  · intro eq
    by_cases big : m < i.val
    · have index : (⟨i.val-(m+1),by omega⟩ : Fin m) = a := by simpa only [gadgetClass,dif_pos big,Option.some.injEq] using eq
      have val : i.val-(m+1) = a.val := congrArg Fin.val index
      apply Fin.ext
      change i.val = m+1+a.val
      omega
    · simp [gadgetClass,big] at eq
  · intro eq
    rw [eq,class_data]

theorem class_multiplicity (a : Fin m) : multiplicity (gadgetClass (m := m)) (some a) = 1 := by
  have filter : Finset.univ.filter (fun i : Fin (2*m+1) => gadgetClass i = some a) = {dataIndex a} := by
    ext i
    simp [class_some_iff]
  rw [multiplicity,filter,Finset.card_singleton]

theorem multiplicity_as_sum (g : Fin k → Option (Fin h)) (a : Option (Fin h)) :
    (multiplicity g a:ℝ) = ∑ i,if g i = a then 1 else 0 := by
  classical
  unfold multiplicity
  rw [Finset.card_eq_sum_ones]
  simp only [Nat.cast_sum,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  by_cases eq : g i = a <;> simp [eq]

theorem class_empty_count : (multiplicity (gadgetClass (m := m)) none:ℝ) = m+1 := by
  rw [multiplicity_as_sum,index_sum_split]
  simp only [class_center,class_short,class_data,Option.some_ne_none,ite_false,ite_true,
    Finset.sum_const_zero,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
  ring

theorem profile_prescribed (w : Fin m → List Bool) (i : Fin (2*m+1)) :
    prescribed (gadgetProfile w) i =
      (some (some false),firstAnchor i)::(some none,some none)::
        insertedPairs ((gadgetClass i).elim [] (fun a => (w a).map some)) := by
  simp [prescribed,interleave,List.finRange_succ,gadgetProfile,gadgetAnchors,gadgetSlots,
    firstAnchor,gadgetClass,insertedPairs]

theorem prescribed_center (w : Fin m → List Bool) :
    prescribed (gadgetProfile w) 0 = prefixPairs (some false) none [] := by
  rw [profile_prescribed,first_center,class_center]
  rfl

theorem prescribed_short (w : Fin m → List Bool) (j : Fin m) :
    prescribed (gadgetProfile w) (shortIndex j) = (singlePrefixPairs (some false) none []).map Prod.swap := by
  rw [profile_prescribed,first_short,class_short]
  rfl

theorem prescribed_data (w : Fin m → List Bool) (j : Fin m) :
    prescribed (gadgetProfile w) (dataIndex j) = prefixPairs (some false) none ((w j).map some) := by
  rw [profile_prescribed,first_data,class_data]
  rfl

theorem profile_spoke (w : Fin m → List Bool) (i : Fin (2*m+1)) :
    pairLegal (prescribed (gadgetProfile w) i) (gadget w 0) (gadget w i) ∧
      pairCost unitPrice (prescribed (gadgetProfile w) i) = distance unitPrice (gadget w 0) (gadget w i) := by
  by_cases zero : i = 0
  · subst i
    rw [prescribed_center,gadget_center]
    exact ⟨prefixPairs_legal (some false) none [],by rw [prefixPairs_cost,prefix_distance]⟩
  · rcases index_other i zero with ⟨j,rfl⟩|⟨j,rfl⟩
    · rw [prescribed_short,gadget_center,gadget_short]
      refine ⟨pair_swap_legal _ _ _ (singlePrefixPairs_legal (some false) none []),?_⟩
      rw [pairCost_swap unitPrice unit_metric.1,singlePrefixPairs_cost,
        distance_symm unitPrice unit_metric.1]
      simp only [single_prefix_distance,List.length_nil,Nat.cast_zero]
    · rw [prescribed_data,gadget_center,gadget_data]
      exact ⟨prefixPairs_legal (some false) none _,by
        simp only [List.cons_append,List.nil_append]
        rw [prefixPairs_cost,prefix_distance]⟩

theorem every_spoke_unique (w : Fin m → List Bool) (i : Fin (2*m+1)) :
    ∃! P : List (PairCol Mark), pairLegal P (gadget w 0) (gadget w i) ∧
      pairCost unitPrice P = distance unitPrice (gadget w 0) (gadget w i) := by
  by_cases zero : i = 0
  · subst i
    rw [gadget_center]
    exact prefix_unique (some false) none [] (by simp) (by simp)
  · rcases index_other i zero with ⟨j,rfl⟩|⟨j,rfl⟩
    · exact center_short_unique w j
    · exact center_data_unique w j

theorem star_profile_equiv (w : Fin m → List Bool) (A : Aln Mark (2*m+1)) :
    optimalSpokes unitPrice (gadget w) 0 A ↔ compatible (gadgetProfile w) A := by
  constructor
  · intro star
    refine ⟨star.1.1,?_⟩
    intro i
    exact (every_spoke_unique w i).unique
      ⟨proj_legal A (gadget w) star.1 0 i,star.2 i⟩ (profile_spoke w i)
  · intro comp
    change clean A ∧ ∀ i,proj A 0 i = prescribed (gadgetProfile w) i at comp
    have words (i : Fin (2*m+1)) : word A i = gadget w i := by
      rw [← proj_second_word A 0 i,comp.2 i]
      exact (profile_spoke w i).1.2.2
    refine ⟨⟨comp.1,words⟩,?_⟩
    intro i
    rw [comp.2 i]
    exact (profile_spoke w i).2

theorem starValue_profile (w : Fin m → List Bool) : starValue unitPrice (gadget w) 0 = refineValue (gadgetProfile w) unitPrice := by
  unfold starValue refineValue
  congr 1
  ext z
  constructor <;> rintro ⟨A,legal,rfl⟩
  · exact ⟨A,(star_profile_equiv w A).mp legal,rfl⟩
  · exact ⟨A,(star_profile_equiv w A).mpr legal,rfl⟩

end StarRefinement
