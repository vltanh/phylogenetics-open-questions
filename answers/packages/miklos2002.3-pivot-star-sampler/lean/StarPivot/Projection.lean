module
public import StarPivot.Defs

public section

open scoped BigOperators

namespace StarPivot

private def newbornMask {k : ℕ} (family : Fin k → Family) (j : ℕ) : Finset (Fin k) :=
  Finset.univ.filter (fun i => j < (family i).newborns)

private theorem filter_range_of_le (n b : ℕ) (hn : n ≤ b) :
    ((List.range b).filter fun j => decide (j < n)) = List.range n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [List.range_add, List.filter_append, List.filter_eq_self.mpr]
  · have hn : ((List.range m).map fun j => n+j).filter (fun j => decide (j < n)) = [] := by
      rw [List.filter_eq_nil_iff]
      intro x hx
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hx
      simp
    rw [hn, List.append_nil]
  · intro j hj
    simpa using List.mem_range.mp hj

private theorem newborn_count {k : ℕ} (family : Fin k → Family) (i : Fin k) (js : List ℕ) :
    (List.filter (fun col => decide (i ∈ col.2)) (js.filterMap fun j =>
      let mask := newbornMask family j
      if mask.Nonempty then some ((false, mask) : Bool × Finset (Fin k)) else none)).length =
      (js.filter fun j => decide (j < (family i).newborns)).length := by
  induction js with
  | nil => rfl
  | cons j js ih =>
      have hm : i ∈ newbornMask family j ↔ j < (family i).newborns := by simp [newbornMask]
      by_cases hj : j < (family i).newborns
      · have hne : (newbornMask family j).Nonempty := ⟨i,hm.mpr hj⟩
        simp [hne, hm.mpr hj, hj, ih]
      · by_cases hne : (newbornMask family j).Nonempty
        · simp [hne, hm.not.mpr hj, hj, ih]
        · simp [hne, hj, ih]

private theorem family_consumes {k : ℕ} (family : Fin k → Family) (i : Fin k) :
    ((familyMasks family).filter fun col => decide (i ∈ col.2)).length =
      (family i).newborns + if (family i).survival then 1 else 0 := by
  let s := Finset.univ.filter (fun j => (family j).survival = true)
  let b := ∑ j, (family j).newborns
  have hb : (family i).newborns ≤ b :=
    Finset.single_le_sum (fun j _ => Nat.zero_le (family j).newborns) (Finset.mem_univ i)
  have hnew := newborn_count family i (List.range b)
  rw [filter_range_of_le _ _ hb, List.length_range] at hnew
  have hs : i ∈ s ↔ (family i).survival = true := by simp [s]
  unfold familyMasks
  rw [List.filter_append, List.length_append]
  change ((if s.Nonempty then [(true,s)] else []).filter (fun col => decide (i ∈ col.2))).length +
    (List.filter (fun col => decide (i ∈ col.2)) ((List.range b).filterMap fun j =>
       let mask := newbornMask family j
       if mask.Nonempty then some (false,mask) else none)).length = _
  rw [hnew, Nat.add_comm]
  by_cases hi : (family i).survival = true
  · have hn : s.Nonempty := ⟨i,hs.mpr hi⟩
    simp [hn, hi, hs.mpr hi]
  · by_cases hn : s.Nonempty <;> simp [hn, hi, hs.not.mpr hi]

private theorem sum_at_range {α : Type} (f : α → ℕ) (default : α) (xs : List α) :
    (((List.range xs.length).map fun j => f (xs[j]?.getD default))).sum =
      (xs.map f).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      simpa only [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map, Function.comp_def,
        Nat.succ_eq_add_one, List.getElem?_cons_zero, Option.getD_some, List.getElem?_cons_succ, List.sum_cons]
        using congrArg (fun n => f x + n) ih

theorem marked_consumption {k l : ℕ} (h : Fin k → Trace)
    (hlen : ∀ i, (h i).mortal.length = l) (i : Fin k) :
    ((markedMasks l h).filter fun col => decide (i ∈ col.2)).length =
      (h i).immortal + (((h i).mortal).map fun f =>
        f.newborns + if f.survival then 1 else 0).sum := by
  unfold markedMasks
  rw [List.filter_append, List.length_append, family_consumes, List.filter_flatMap, List.length_flatMap]
  have hI : ((if (h i).immortal = 0 then Family.extinct else Family.born ((h i).immortal - 1)).newborns +
      if (if (h i).immortal = 0 then Family.extinct else Family.born ((h i).immortal - 1)).survival then 1 else 0) =
      (h i).immortal := by
    split <;> simp_all [Family.newborns, Family.survival]
    omega
  rw [hI]
  congr 1
  simp only [family_consumes]
  rw [← hlen i]
  exact sum_at_range (fun f => f.newborns + if f.survival then 1 else 0) .extinct (h i).mortal

end StarPivot
