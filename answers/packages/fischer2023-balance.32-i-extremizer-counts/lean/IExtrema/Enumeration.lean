module

public import IExtrema.Witnesses
import all IExtrema.Defs
import all IExtrema.Witnesses

public noncomputable section
namespace IExtrema

private theorem insertCode_eq (x : List ℕ) (xs : List (List ℕ)) :
    insertCode x xs = List.orderedInsert (· ≤ ·) x xs := by
  induction xs with
  | nil => simp [insertCode]
  | cons a l ih => simp [insertCode, ih]

theorem sortCodes_eq_mergeSort (xs : List (List ℕ)) :
    sortCodes xs = xs.mergeSort (· ≤ ·) := by
  rw [List.mergeSort_eq_insertionSort (r := fun a b : List ℕ => a ≤ b)]
  induction xs with
  | nil => simp [sortCodes]
  | cons a l ih => simp [sortCodes, insertCode_eq, ih]


private def childLists (options : List Summary) : ℕ → ℕ → List (List Summary)
  | 0, n => if n = 0 then [[]] else []
  | k + 1, n => options.flatMap fun t =>
      if t.leaves ≤ n then (childLists options k (n - t.leaves)).map (t :: ·) else []

private theorem mem_childLists {options : List Summary} {k n : ℕ} {cs : List Summary} :
    cs ∈ childLists options k n ↔
      cs.length = k ∧ (cs.map Summary.leaves).sum = n ∧ ∀ t ∈ cs, t ∈ options := by
  induction k generalizing n cs with
  | zero =>
    by_cases hn : n = 0
    · subst n
      cases cs <;> simp [childLists]
    · cases cs <;> simp [childLists, hn, Ne.symm hn]
  | succ k ih =>
    simp only [childLists, List.mem_flatMap]
    constructor
    · rintro ⟨t, ho, ht⟩
      split at ht
      · rename_i hn
        obtain ⟨ds, hd, rfl⟩ := List.mem_map.mp ht
        obtain ⟨hl, hs, hm⟩ := ih.mp hd
        exact ⟨by simp [hl], by simp [hs]; omega, by simpa [ho] using hm⟩
      · simp at ht
    · rintro ⟨hl, hs, hc⟩
      cases cs with
      | nil => simp at hl
      | cons t ds =>
        have hsum : t.leaves + (ds.map Summary.leaves).sum = n := by simpa using hs
        refine ⟨t, hc t List.mem_cons_self, ?_⟩
        rw [ite_eq_left (show t.leaves ≤ n by omega)]
        apply List.mem_map.mpr
        refine ⟨ds, ih.mpr ⟨by simpa using hl, by omega, ?_⟩, rfl⟩
        exact fun x hx => hc x (List.mem_cons_of_mem _ hx)

def enumerate : ℕ → ℕ → List Summary
  | 0, n => if n = 1 then [leaf] else []
  | h + 1, n =>
    if n = 1 then [leaf]
    else
      let children := (List.range' 1 (n - 1)).flatMap (enumerate h)
      (List.range' 2 (n - 1)).flatMap fun k => (childLists children k n).map graft

theorem enumerate_mem {h n : ℕ} {t : Summary} :
    t ∈ enumerate h n ↔ t ∈ shapesAt h n := by
  induction h generalizing n t with
  | zero =>
    by_cases hn : n = 1 <;> simp [enumerate, shapesAt, hn]
  | succ h ih =>
    by_cases hn : n = 1
    · simp [enumerate, shapesAt, hn]
    · simp only [enumerate, ite_eq_right hn, List.mem_flatMap, List.mem_map, List.mem_range'_1]
      constructor
      · rintro ⟨k, hk, cs, hcs, rfl⟩
        obtain ⟨hkl, hku⟩ := hk
        have hk₂ : 2 ≤ k := by omega
        have hkn : k ≤ n := by
          by_cases hz : n = 0
          · omega
          · omega
        obtain ⟨hk, hs, hcl⟩ := mem_childLists.mp hcs
        refine graft_mem_shapesAt hs (hk ▸ hk₂) (hk ▸ hkn) ?_
        intro a ha
        obtain ⟨j, hj, hs⟩ := List.mem_flatMap.mp (hcl a ha)
        obtain ⟨hjl, hju⟩ := List.mem_range'_1.mp hj
        have hma := ih.mp hs
        have hh := (shapesAt_leaf_count hma).1
        rw [hh]
        exact ⟨hjl, by omega, hma⟩
      · simp only [shapesAt, dite_eq_right hn]
        intro ht
        obtain ⟨k, hk, hm⟩ := Finset.mem_biUnion.mp ht
        obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hm).1
        obtain ⟨hkl, hku⟩ := Finset.mem_Icc.mp hk
        refine ⟨k, ⟨hkl, by omega⟩, List.ofFn c, mem_childLists.mpr ⟨List.length_ofFn, ?_, ?_⟩, rfl⟩
        · exact (Finset.mem_filter.mp hm).2
        · intro a ha
          obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
          obtain ⟨j,hj,hm⟩ := Finset.mem_biUnion.mp (Fintype.mem_piFinset.mp hc i)
          obtain ⟨hjl,hju⟩ := Finset.mem_Ico.mp hj
          exact List.mem_flatMap.mpr ⟨j, List.mem_range'_1.mpr ⟨hjl, by omega⟩, ih.mpr hm⟩

private def enumDomain (avg : Bool) (n : ℕ) : List Summary :=
  let all := enumerate n n
  if avg then all.filter (fun t => decide (n < 4 ∨ 0 < t.eligible)) else all

private def enumExtremizers (corr avg maximum : Bool) (n : ℕ) : List Summary :=
  let domain := enumDomain avg n
  (domain.filter fun t => domain.all (fun u =>
    if maximum then decide (statistic corr avg u ≤ statistic corr avg t)
    else decide (statistic corr avg t ≤ statistic corr avg u))).dedup

private theorem enumDomain_eq (avg : Bool) (n : ℕ) :
    (enumDomain avg n).toFinset = (if avg then meanDomain n else shapes n) := by
  classical
  cases avg <;> ext t <;> simp [enumDomain, shapes, meanDomain, enumerate_mem]

private theorem enumExtremizers_eq (corr avg maximum : Bool) (n : ℕ) :
    (enumExtremizers corr avg maximum n).toFinset = extremizers corr avg maximum n := by
  classical
  have hd (t : Summary) : t ∈ enumDomain avg n ↔ t ∈ if avg then meanDomain n else shapes n := by
    rw [← enumDomain_eq, List.mem_toFinset]
  cases maximum <;> ext t <;>
    simp [enumExtremizers, extremizers, List.all_eq_true, hd]

private theorem enumExtremizers_card (corr avg maximum : Bool) (n : ℕ) :
    (extremizers corr avg maximum n).card = (enumExtremizers corr avg maximum n).length := by
  rw [← enumExtremizers_eq]
  apply List.toFinset_card_of_nodup
  apply List.nodup_dedup

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
private theorem exception4 :
    (enumExtremizers true true true 4).length = 2 ∧
    ∀ t ∈ enumExtremizers true true true 4, statistic true true t = (3 / 4 : ℚ) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem exception6 :
    (enumExtremizers true true true 6).length = 2 ∧
    ∀ t ∈ enumExtremizers true true true 6, statistic true true t = (11 / 12 : ℚ) := by
  decide +kernel

theorem exceptional_maximizers (n : ℕ) (hn : n = 4 ∨ n = 6) :
    (extremizers true true true n).card = 2 ∧
    ∀ t ∈ extremizers true true true n,
      statistic true true t = (if n = 4 then 3 / 4 else 11 / 12) := by
  rcases hn with rfl | rfl
  · refine ⟨(enumExtremizers_card true true true 4).trans exception4.1, ?_⟩
    intro t ht
    rw [← enumExtremizers_eq, List.mem_toFinset] at ht
    simpa using exception4.2 t ht
  · refine ⟨(enumExtremizers_card true true true 6).trans exception6.1, ?_⟩
    intro t ht
    rw [← enumExtremizers_eq, List.mem_toFinset] at ht
    simpa using exception6.2 t ht

theorem tiny_sizes (n : ℕ) (hn : 1 ≤ n ∧ n ≤ 3) (corr avg maximum : Bool) :
    (extremizers corr avg maximum n).card = (if n = 3 then 2 else 1) := by
  rw [enumExtremizers_card]
  have hs : n = 1 ∨ n = 2 ∨ n = 3 := by omega
  rcases hs with rfl | rfl | rfl <;> cases corr <;> cases avg <;> cases maximum <;> decide +kernel


end IExtrema
