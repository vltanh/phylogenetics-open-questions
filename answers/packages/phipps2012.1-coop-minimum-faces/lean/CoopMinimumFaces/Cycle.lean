module

public import CoopMinimumFaces.CombinatorialMap
public import CoopMinimumFaces.Distance

set_option autoImplicit false

@[expose] public section

namespace CoopMinimumFaces

open Finset
open scoped BigOperators

noncomputable section

open scoped Classical

open Equiv Equiv.Perm Function

variable {D : Type} [Finite D]

omit [Finite D] in
theorem perm_swap [DecidableEq D] (f : Perm D) (x y : D) :
    f * swap x y = swap (f x) (f y) * f := by
  ext z
  by_cases hx : z = x
  · simp [hx]
  by_cases hy : z = y
  · simp [hy]
  rw [mul_apply, mul_apply, swap_apply_of_ne_of_ne hx hy,
    swap_apply_of_ne_of_ne (f.injective.ne hx) (f.injective.ne hy)]

theorem return_cons [DecidableEq D] {x : D} {l : List D} (h : (x :: l).Nodup) :
    (x :: l).formPerm.firstReturn {x}ᶜ = l.formPerm := by
  cases l with
  | nil =>
    rw [List.formPerm_singleton, List.formPerm_nil]
    exact firstReturn_eq_self _ (fun _ _ => rfl)
  | cons y l =>
    let f := (y :: l).formPerm
    have hf : f x = x := List.formPerm_apply_of_notMem (List.nodup_cons.mp h).1
    have hs := perm_swap f (f⁻¹ y) x
    rw [show f (f⁻¹ y) = y from f.apply_symm_apply y, hf, swap_comm y x] at hs
    rw [List.formPerm_cons_cons, ← hs]
    have h' := firstReturn_mul_swap_compl f hf (f⁻¹ y)
    rw [Subsingleton.elim (fun a b : D => Classical.propDecidable (a = b)) (inferInstance : DecidableEq D)] at h'
    exact h'

def members (l : List D) : Set D := {x | x ∈ l}

omit [Finite D] in
@[simp] theorem mem_members {l : List D} {x : D} : x ∈ members l ↔ x ∈ l := Iff.rfl

theorem return_append [DecidableEq D] {l r : List D} {x : D} (h : (l ++ x :: r).Nodup) :
    (l ++ x :: r).formPerm.firstReturn {x}ᶜ = (l ++ r).formPerm := by
  have rot : List.IsRotated (l ++ x :: r) ((x :: r) ++ l) := List.isRotated_append
  have hh : (x :: (r ++ l)).Nodup := rot.perm.nodup_iff.mp h
  rw [List.formPerm_eq_of_isRotated h rot, List.cons_append, return_cons hh,
    List.formPerm_eq_of_isRotated (List.nodup_cons.mp hh).2 List.isRotated_append]

theorem return_sublist [DecidableEq D] {l r : List D} (s : l.Sublist r) (h : r.Nodup) :
    r.formPerm.firstReturn (members l) = l.formPerm := by
  suffices ∀ p, (p ++ r).Nodup →
      (p ++ r).formPerm.firstReturn (members (p ++ l)) = (p ++ l).formPerm by
    exact this [] h
  clear h
  induction s with
  | slnil => intro p _; exact firstReturn_eq_self _ fun _ hx => List.formPerm_apply_of_notMem hx
  | @cons l r x s ih =>
    intro p hh
    have h1 : (p ++ l).Sublist (p ++ r) := (List.Sublist.refl _).append s
    have h2 : x ∉ p ++ r := by
      rw [List.nodup_append] at hh
      exact fun hx => (List.mem_append.mp hx).elim
        (fun hx => hh.2.2 _ hx x (by simp) rfl) (List.nodup_cons.mp hh.2.1).1
    have sub : members (p ++ l) ⊆ ({x} : Set D)ᶜ := by
      intro y hy hxy
      obtain rfl : y = x := hxy
      exact h2 (h1.subset hy)
    have hh' : (p ++ r).Nodup := ((List.Sublist.refl p).append
      ((List.Sublist.refl r).cons _)).nodup hh
    rw [← Set.inter_eq_self_of_subset_right sub, ← firstReturn_firstReturn, return_append hh]
    exact ih p hh'
  | @cons_cons l r x s ih =>
    intro p hh
    simpa using ih (p ++ [x]) (by simpa using hh)

def cycleList (f : Perm D) (x : D) : List D :=
  List.ofFn (fun i : Fin (minimalPeriod f x) => (f ^ (i : ℕ)) x)

variable (f : Perm D) (x : D)

theorem period_pos : 0 < minimalPeriod f x :=
  minimalPeriod_pos_of_mem_periodicPts (f.injective.mem_periodicPts x)

omit [Finite D] in
theorem nodup_cycle : (cycleList f x).Nodup := by
  apply List.nodup_ofFn.mpr
  intro i j e
  exact Fin.ext ((iterate_eq_iterate_iff_of_lt_minimalPeriod i.isLt j.isLt).mp e)

@[simp] theorem mem_cycle {y : D} : y ∈ cycleList f x ↔ f.SameCycle x y := by
  rw [cycleList, List.mem_ofFn]
  constructor
  · rintro ⟨i, rfl⟩
    exact sameCycle_pow_right.mpr (SameCycle.refl f x)
  · intro h
    obtain ⟨i, rfl⟩ := h.exists_nat_pow_eq
    exact ⟨⟨_, Nat.mod_lt i (period_pos f x)⟩,
      (isPeriodicPt_minimalPeriod f x).iterate_mod_apply i⟩

theorem cycle_cons : ∃ l, cycleList f x = x :: l := by
  have hl : 0 < (cycleList f x).length := by simpa [cycleList] using period_pos f x
  have h0 : (cycleList f x)[0] = x := by simp [cycleList]
  cases h : cycleList f x with
  | nil => simp [h] at hl
  | cons y t => exact ⟨t, by simp [← show y = x by simpa [h] using h0]⟩

omit [Finite D] in
theorem form_cycle [DecidableEq D] {y : D} (hy : y ∈ cycleList f x) :
    (cycleList f x).formPerm y = f y := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hy
  rw [List.formPerm_apply_getElem _ (nodup_cycle _ _) _ hi]
  simp only [cycleList, List.getElem_ofFn, List.length_ofFn]
  exact ((isPeriodicPt_minimalPeriod f x).iterate_mod_apply (i+1)).trans
    (iterate_succ_apply' f i x)

theorem return_cycle [DecidableEq D] :
    f.firstReturn (members (cycleList f x)) = (cycleList f x).formPerm := by
  ext y
  by_cases h : y ∈ cycleList f x
  · have h' : f y ∈ cycleList f x :=
      (mem_cycle _ _).mpr (sameCycle_apply_right.mpr ((mem_cycle _ _).mp h))
    exact (firstReturn_apply_of_mem f h h').trans (form_cycle f x h).symm
  · exact (firstReturn_apply_of_notMem f h).trans (List.formPerm_apply_of_notMem h).symm

theorem return_of_sublist [DecidableEq D] {l : List D} (hl : l.Sublist (cycleList f x)) :
    f.firstReturn (members l) = l.formPerm := by
  have hs : members l ⊆ members (cycleList f x) := fun _ h => hl.subset h
  rw [← Set.inter_eq_self_of_subset_right hs, ← firstReturn_firstReturn, return_cycle,
    return_sublist hl (nodup_cycle _ _)]

theorem sameCycle_of_return [DecidableEq D] {l : List D} (h : l.Nodup)
    (e : f.firstReturn (members l) = l.formPerm) {x y : D} (hx : x ∈ l) (hy : y ∈ l) :
    f.SameCycle x y := by
  rw [← sameCycle_firstReturn_iff f (s := members l) hx hy, e]
  exact h.isCycleOn_formPerm.2 hx hy

omit [Finite D] in
theorem ext_formPerm [DecidableEq D] {l r : List D} (hl : (x :: l).Nodup)
    (hr : (x :: r).Nodup) (s : ∀ y, y ∈ x :: l ↔ y ∈ x :: r)
    (e : (x :: l).formPerm = (x :: r).formPerm) : x :: l = x :: r := by
  refine List.ext_getElem (le_antisymm (hl.length_le_of_subset (fun _ => (s _).mp))
    (hr.length_le_of_subset (fun _ => (s _).mpr))) fun i hi hj => ?_
  have hh := List.formPerm_pow_apply_head x l hl i
  rw [e, List.formPerm_pow_apply_head _ _ hr] at hh
  simpa only [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] using hh.symm

theorem sublist_of_return [DecidableEq D] {l : List D} (h : (x :: l).Nodup)
    (e : f.firstReturn (members (x :: l)) = (x :: l).formPerm) :
    (x :: l).Sublist (cycleList f x) := by
  let p : D → Bool := fun y => decide (y ∈ x :: l)
  let t := (cycleList f x).filter p
  have ht : t.Sublist (cycleList f x) := List.filter_sublist
  have mem : ∀ y, y ∈ x :: l ↔ y ∈ t := by
    intro y
    simp only [t, p, List.mem_filter, mem_cycle, decide_eq_true_eq]
    exact ⟨fun hy => ⟨sameCycle_of_return f h e (by simp) hy, hy⟩, And.right⟩
  have heq : (x :: l).formPerm = t.formPerm := by
    rw [← e, ← return_of_sublist _ _ ht]
    congr 1
    exact Set.ext mem
  have et : ∃ r, t = x :: r := by
    obtain ⟨r, hr⟩ := cycle_cons f x
    simp [t, hr, p]
  obtain ⟨r, hr⟩ := et
  rw [hr] at heq mem ht
  rw [ext_formPerm _ h (ht.nodup (nodup_cycle f x)) mem heq]
  exact ht

omit [Finite D] in
theorem map_formPerm {E : Type} [DecidableEq D] [DecidableEq E] {l : List D}
    (c : D → E) (hd : (l.map c).Nodup) {x : D} (hx : x ∈ l) :
    (l.map c).formPerm (c x) = c (l.formPerm x) := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
  have hi' : i < (l.map c).length := by simpa using hi
  rw [List.formPerm_apply_getElem _ (List.Nodup.of_map _ hd) _ hi,
    ← show (l.map c)[i] = c l[i] by simp, List.formPerm_apply_getElem _ hd]
  simp

end
end CoopMinimumFaces
