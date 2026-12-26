module

public import WeightedPaths.Defs

@[expose] public noncomputable section

namespace WeightedPaths

open scoped Classical BigOperators

theorem twiceInverse_readings (w : WeightVector) :
    twiceInverse (readings w) = w.map (fun v => 2*v) := by
  ext <;> simp [twiceInverse, readings, EdgeVector.map] <;> ring

theorem readings_residual (w : WeightVector) :
    residual (readings w).2.1 (readings w).2.2 := by
  simp [readings, residual]
  constructor <;> ring

private theorem cast_entry (xs : List ℤ) (i : ℕ) :
    ((xs.map Int.cast)[i]?).getD (0 : ℝ) = ((xs[i]?.getD 0 : ℤ) : ℝ) := by
  rw [List.getElem?_map]
  cases xs[i]? <;> simp

private theorem inverse_cast (data : PathRows ℤ) :
    twiceInverse (castRows data) = (twiceInverse data).map Int.cast := by
  simp only [twiceInverse, castRows, cast_entry, EdgeVector.map, Int.cast_add, Int.cast_sub, Int.cast_neg]

private theorem coordinates_map {α β : Type} (f : α → β) (x : EdgeVector α) :
    coordinates (x.map f) = (coordinates x).map f := by rfl

private theorem double_injective : Function.Injective
    (fun w : WeightVector => w.map (fun x => 2*x)) := by
  intro a b hab
  cases a
  cases b
  simp only [EdgeVector.map, EdgeVector.mk.injEq] at hab ⊢
  rcases hab with ⟨hl,hm,hr,ha,hb,hc,hp,hq,hh⟩
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith,
    by linarith, by linarith, by linarith, by linarith⟩

private theorem lift_permutation (target : List ℤ) (row : List ℝ)
    (h : (row : Multiset ℝ) = ((target.map Int.cast) : List ℝ)) :
    ∃ v ∈ target.permutations, row = v.map Int.cast := by
  have hp := Multiset.coe_eq_coe.mp h
  have hm := List.mem_permutations.mpr hp
  rw [← List.map_permutations] at hm
  obtain ⟨v, hv, hv'⟩ := List.mem_map.mp hm
  exact ⟨v, hv, hv'.symm⟩

private theorem find_order (target : PathRows ℤ) (w : WeightVector)
    (h : rowMultisets (readings w) = rowMultisets (castRows target))
    (hw : edgeWeightNonnegative w) :
    ∃ data ∈ admissibleOrders target, readings w = castRows data := by
  have hx := congrArg Prod.fst h
  have ht := congrArg (Prod.fst ∘ Prod.snd) h
  have hy := congrArg (Prod.snd ∘ Prod.snd) h
  obtain ⟨xy, hxy, exy⟩ := lift_permutation target.1 (readings w).1 hx
  obtain ⟨xz, hxz, exz⟩ := lift_permutation target.2.1 (readings w).2.1 ht
  obtain ⟨yz, hyz, eyz⟩ := lift_permutation target.2.2 (readings w).2.2 hy
  let data : PathRows ℤ := (xy,xz,yz)
  have hd : readings w = castRows data :=
    Prod.ext exy (Prod.ext exz eyz)
  have hr := readings_residual w
  rw [hd] at hr
  have hr' : residual xz yz := by
    simp only [residual, castRows, data, cast_entry] at hr ⊢
    exact ⟨by exact_mod_cast hr.1, by exact_mod_cast hr.2⟩
  have hi := twiceInverse_readings w
  rw [hd, inverse_cast] at hi
  have hnoneg : ∀ x ∈ coordinates (twiceInverse data), 0 ≤ x := by
    intro x hmem
    have hx : (x : ℝ) ∈ (coordinates w).map (fun y => 2*y) := by
      rw [← coordinates_map, ← hi, coordinates_map]
      exact List.mem_map.mpr ⟨x,hmem,rfl⟩
    obtain ⟨x',hx',hxx⟩ := List.mem_map.mp hx
    have hp : (0 : ℝ) ≤ (x : ℝ) := by
      rw [← hxx]
      exact mul_nonneg (by norm_num) (hw _ hx')
    exact_mod_cast hp
  refine ⟨data, ?_, hd⟩
  unfold admissibleOrders
  apply List.mem_flatMap.mpr
  refine ⟨xz,hxz,?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨yz,List.mem_filter.mpr ⟨hyz,decide_eq_true hr'⟩,?_⟩
  exact List.mem_filter.mpr ⟨List.mem_map.mpr ⟨xy,hxy,rfl⟩,
    List.all_eq_true.mpr (fun x hx => decide_eq_true (hnoneg x hx))⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 9000000 in
set_option cbv.maxSteps 3000000 in
private theorem certified_multiple :
    ((admissibleOrders exampleRows).map twiceInverse).toFinset =
      {secondInts.map (fun x => 2*x), firstInts.map (fun x => 2*x)} := by
  cbv

set_option maxRecDepth 10000 in
set_option maxHeartbeats 9000000 in
set_option cbv.maxSteps 3000000 in
private theorem certified_unique :
    ((admissibleOrders uniqueRows).map twiceInverse).toFinset =
      {uniqueInts.map (fun x => 2*x)} := by
  cbv

theorem exact_theta_fibre {w : WeightVector} (h : edgeWeightNonnegative w)
    (hd : rowMultisets (readings w) = rowMultisets (castRows exampleRows)) :
    w = firstInts.map Int.cast ∨ w = secondInts.map Int.cast := by
  obtain ⟨data, hm, he⟩ := find_order exampleRows w hd h
  have ht : twiceInverse data ∈ ((admissibleOrders exampleRows).map twiceInverse).toFinset :=
    List.mem_toFinset.mpr (List.mem_map.mpr ⟨data,hm,rfl⟩)
  rw [certified_multiple, Finset.mem_insert, Finset.mem_singleton] at ht
  have htw := twiceInverse_readings w
  rw [he, inverse_cast] at htw
  rcases ht with ht | ht
  · right
    apply double_injective
    change w.map (fun x => 2*x) = _
    rw [← htw, ht]
    simp [EdgeVector.map, Int.cast_mul]
  · left
    apply double_injective
    change w.map (fun x => 2*x) = _
    rw [← htw, ht]
    simp [EdgeVector.map, Int.cast_mul]

theorem exact_unique_theta_fibre {w : WeightVector} (h : edgeWeightNonnegative w)
    (hd : rowMultisets (readings w) = rowMultisets (castRows uniqueRows)) :
    w = uniqueInts.map Int.cast := by
  obtain ⟨data, hm, he⟩ := find_order uniqueRows w hd h
  have ht : twiceInverse data ∈ ((admissibleOrders uniqueRows).map twiceInverse).toFinset :=
    List.mem_toFinset.mpr (List.mem_map.mpr ⟨data,hm,rfl⟩)
  rw [certified_unique, Finset.mem_singleton] at ht
  have htw := twiceInverse_readings w
  apply double_injective
  change w.map (fun x => 2*x) = _
  rw [he, inverse_cast, ht] at htw
  rw [← htw]
  simp [EdgeVector.map, Int.cast_mul]

theorem theta_fibre_total {w : WeightVector} (h : edgeWeightNonnegative w)
    (hd : rowMultisets (readings w) = rowMultisets (castRows exampleRows)) :
    totalWeight w = 39 := by
  rcases exact_theta_fibre h hd with rfl | rfl <;>
    norm_num [totalWeight, coordinates, EdgeVector.map, firstInts, secondInts]

private theorem readings_cast (w : EdgeVector ℤ) :
    readings (w.map Int.cast) = castRows (readings w) := by
  simp [readings, castRows, EdgeVector.map]

private theorem rowMultisets_lift {u v : PathRows ℤ}
    (h : rowMultisets u = rowMultisets v) :
    rowMultisets (castRows u) = rowMultisets (castRows v) := by
  have lifted := congrArg
    (fun rows : Multiset ℤ × Multiset ℤ × Multiset ℤ =>
      (rows.1.map (Int.cast : ℤ → ℝ), rows.2.1.map (Int.cast : ℤ → ℝ),
        rows.2.2.map (Int.cast : ℤ → ℝ))) h
  simpa only [rowMultisets, castRows, Multiset.map_coe] using lifted

theorem theta_witness_rows :
    rowMultisets (readings (firstInts.map Int.cast)) = rowMultisets (castRows exampleRows) ∧
    rowMultisets (readings (secondInts.map Int.cast)) = rowMultisets (castRows exampleRows) ∧
    rowMultisets (readings (uniqueInts.map Int.cast)) = rowMultisets (castRows uniqueRows) := by
  simp only [readings_cast]
  exact ⟨rowMultisets_lift (by decide), rowMultisets_lift (by decide), rowMultisets_lift (by decide)⟩

end WeightedPaths
