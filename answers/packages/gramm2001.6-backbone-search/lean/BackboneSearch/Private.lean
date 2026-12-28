module
public import BackboneSearch.SearchSize
@[expose] public section
namespace BackboneSearch

def privateWords (x : Nat) := initial.flatMap (fun B => (grow B [x]).map (fun T =>
  [[0,1,2,x],[0,1,3,x],[0,2,3,x],[1,2,3,x]].map
    (fun q : List Nat => (code T q.toFinset).val)))

theorem privateWords_stable (x : Nat) (hx : 4 ≤ x) : privateWords x = fiveWords := by
  have h012 : ([0,1,2,x] : List Nat).toFinset.sort (· ≤ ·) = [0,1,2,x] :=
    List.SortedLT.sort_toFinset (by rw [List.sortedLT_iff_pairwise]; simp; omega)
  have h013 : ([0,1,3,x] : List Nat).toFinset.sort (· ≤ ·) = [0,1,3,x] :=
    List.SortedLT.sort_toFinset (by rw [List.sortedLT_iff_pairwise]; simp; omega)
  have h023 : ([0,2,3,x] : List Nat).toFinset.sort (· ≤ ·) = [0,2,3,x] :=
    List.SortedLT.sort_toFinset (by rw [List.sortedLT_iff_pairwise]; simp; omega)
  have h123 : ([1,2,3,x] : List Nat).toFinset.sort (· ≤ ·) = [1,2,3,x] :=
    List.SortedLT.sort_toFinset (by rw [List.sortedLT_iff_pairwise]; simp; omega)
  have h0 : x ≠ 0 := by omega
  have h1 : x ≠ 1 := by omega
  have h2 : x ≠ 2 := by omega
  have h3 : x ≠ 3 := by omega
  simp only [privateWords, initial, grow, sites, insertAt, List.flatMap_cons,
    List.flatMap_nil, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
    code, h012, h013, h023, h123]
  simp only [supports, labs]
  simp [List.toFinset_cons, Finset.inter_insert, Finset.inter_singleton, Finset.ext_iff, iff_def, or_imp, forall_and, h0, h1, h2, h3,
    Ne.symm h0, Ne.symm h1, Ne.symm h2, Ne.symm h3]
  have h0124 : ([0,1,2,4] : List Nat).toFinset.sort (· ≤ ·) = [0,1,2,4] :=
    List.SortedLT.sort_toFinset (by decide)
  have h0134 : ([0,1,3,4] : List Nat).toFinset.sort (· ≤ ·) = [0,1,3,4] :=
    List.SortedLT.sort_toFinset (by decide)
  have h0234 : ([0,2,3,4] : List Nat).toFinset.sort (· ≤ ·) = [0,2,3,4] :=
    List.SortedLT.sort_toFinset (by decide)
  have h1234 : ([1,2,3,4] : List Nat).toFinset.sort (· ≤ ·) = [1,2,3,4] :=
    List.SortedLT.sort_toFinset (by decide)
  simp only [fiveWords, initial, grow, sites, insertAt, List.flatMap_cons,
    List.flatMap_nil, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
    code, h0124, h0134, h0234, h1234]
  decide +kernel


def firstBase : BTree := .fork (.fork (.tip 1) (.tip 2)) (.tip 3)

def basePrefer (q : Finset Nat) : Fin 3 :=
  if q = Finset.range 4 then code firstBase q
  else if {0,1,3} ⊆ q then 1
  else if {0,2,3} ⊆ q then 2 else 0

def baseCost : Costs := fun q s => if s = basePrefer q then 0 else 1

theorem firstBase_initial : firstBase ∈ initial := by decide +kernel

theorem firstBase_internal : internal baseCost firstBase = 0 := by
  have hs : (anchorSet firstBase).powersetCard 4 = {Finset.range 4} := by decide +kernel
  simp [internal, hs, baseCost, basePrefer]

def observed (T : BTree) (x : Nat) :=
  [[0,1,2,x],[0,1,3,x],[0,2,3,x],[1,2,3,x]].map
    (fun q : List Nat => (code T q.toFinset).val)

theorem fiveWords_table : fiveWords =
    [[2,2,2,0],[2,1,1,0],[1,1,1,2],[0,1,1,1],[2,0,0,0],
     [2,2,2,1],[1,2,0,1],[1,1,0,2],[1,0,0,0],[0,2,1,1],
     [2,2,2,2],[1,1,2,2],[0,0,2,2],[0,0,1,1],[0,0,0,0]] := by
  have h0124 : ([0,1,2,4] : List Nat).toFinset.sort (· ≤ ·) = [0,1,2,4] :=
    List.SortedLT.sort_toFinset (by decide)
  have h0134 : ([0,1,3,4] : List Nat).toFinset.sort (· ≤ ·) = [0,1,3,4] :=
    List.SortedLT.sort_toFinset (by decide)
  have h0234 : ([0,2,3,4] : List Nat).toFinset.sort (· ≤ ·) = [0,2,3,4] :=
    List.SortedLT.sort_toFinset (by decide)
  have h1234 : ([1,2,3,4] : List Nat).toFinset.sort (· ≤ ·) = [1,2,3,4] :=
    List.SortedLT.sort_toFinset (by decide)
  simp only [fiveWords, initial, grow, sites, insertAt, List.flatMap_cons,
    List.flatMap_nil, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
    code, h0124, h0134, h0234, h1234]
  decide +kernel

theorem observed_mem (B : BTree) (hB : B ∈ initial) (p : List Bool)
    (hp : p ∈ sites B) (x : Nat) : observed (insertAt B p x) x ∈ privateWords x := by
  apply List.mem_flatMap.mpr
  refine ⟨B, hB, List.mem_map.mpr ?_⟩
  refine ⟨insertAt B p x, ?_, rfl⟩
  simp only [grow, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
  exact ⟨p, hp, rfl⟩

theorem observed_lower (B : BTree) (hB : B ∈ initial) (p : List Bool)
    (hp : p ∈ sites B) (x : Nat) (hx : 4 ≤ x) :
    2 ≤ dist [0,1,2,0] (observed (insertAt B p x) x) := by
  have h := observed_mem B hB p hp x
  rw [privateWords_stable x hx, fiveWords_table] at h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  all_goals rw [h]; decide +kernel

theorem first_observed (x : Nat) (hx : 4 ≤ x) :
    observed (insertAt firstBase [] x) x = [2,2,2,0] := by
  have h := congrArg (fun l : List (List Nat) => l.headD []) (privateWords_stable x hx)
  rw [fiveWords_table] at h
  simpa only [privateWords, observed, firstBase, initial, sites, insertAt, grow,
    List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil,
    List.cons_append, List.nil_append, List.headD_cons] using h

theorem word_cost : ∀ a b c d : Fin 3,
    (if a = 0 then (0 : Nat) else 1) + ((if b = 1 then 0 else 1) +
      ((if c = 2 then 0 else 1) + (if d = 0 then 0 else 1))) =
    dist [0,1,2,0] [a.val,b.val,c.val,d.val] := by decide +kernel

theorem base_placement_formula (x : Nat) (hx : 4 ≤ x) (B : BTree) (hB : B ∈ initial)
    (p : List Bool) : placementCost baseCost B x p =
      dist [0,1,2,0] (observed (insertAt B p x) x) := by
  have triple : (Finset.range 4).powersetCard 3 =
      {{0,1,2}, {0,1,3}, {0,2,3}, {1,2,3}} := by decide +kernel
  have h0 : x ≠ 0 := by omega
  have h1 : x ≠ 1 := by omega
  have h2 : x ≠ 2 := by omega
  have h3 : x ≠ 3 := by omega
  have hr : Finset.range 4 = ({0,1,2,3} : Finset Nat) := by decide +kernel
  have pre012 : basePrefer (insert x {0,1,2}) = 0 := by
    simp [basePrefer, hr, Finset.subset_iff, Finset.ext_iff, iff_def, or_imp, forall_and,
      h0, h1, h2, h3, Ne.symm h0, Ne.symm h1, Ne.symm h2, Ne.symm h3]
  have pre013 : basePrefer (insert x {0,1,3}) = 1 := by
    simp [basePrefer, hr, Finset.subset_iff, Finset.ext_iff, iff_def, or_imp, forall_and,
      h0, h1, h2, h3, Ne.symm h0, Ne.symm h1, Ne.symm h2, Ne.symm h3]
  have pre023 : basePrefer (insert x {0,2,3}) = 2 := by
    simp [basePrefer, hr, Finset.subset_iff, Finset.ext_iff, iff_def, or_imp, forall_and,
      h0, h1, h2, h3, Ne.symm h0, Ne.symm h1, Ne.symm h2, Ne.symm h3]
  have pre123 : basePrefer (insert x {1,2,3}) = 0 := by
    simp [basePrefer, hr, Finset.subset_iff, Finset.ext_iff, iff_def, or_imp, forall_and,
      h0, h1, h2, h3, Ne.symm h0, Ne.symm h1, Ne.symm h2, Ne.symm h3]
  simp only [placementCost, (initial_spec B hB).2, triple]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  have e012 : ([0,1,2,x] : List Nat).toFinset = insert x {0,1,2} := by
    ext a
    simp [or_comm, or_left_comm, or_assoc]
  have e013 : ([0,1,3,x] : List Nat).toFinset = insert x {0,1,3} := by
    ext a
    simp [or_comm, or_left_comm, or_assoc]
  have e023 : ([0,2,3,x] : List Nat).toFinset = insert x {0,2,3} := by
    ext a
    simp [or_comm, or_left_comm, or_assoc]
  have e123 : ([1,2,3,x] : List Nat).toFinset = insert x {1,2,3} := by
    ext a
    simp [or_comm, or_left_comm, or_assoc]
  simp only [baseCost, pre012, pre013, pre023, pre123, observed, List.map_cons,
    List.map_nil, e012, e013, e023, e123, dist]
  exact word_cost _ _ _ _


theorem base_placement_lower (x : Nat) (hx : 4 ≤ x) (B : BTree) (hB : B ∈ initial)
    (p : List Bool) (hp : p ∈ sites B) : 2 ≤ placementCost baseCost B x p := by
  rw [base_placement_formula x hx B hB p]
  exact observed_lower B hB p hp x hx

theorem base_placement_attains (x : Nat) (hx : 4 ≤ x) :
    placementCost baseCost firstBase x [] = 2 := by
  rw [base_placement_formula x hx firstBase firstBase_initial [], first_observed x hx]
  decide +kernel

end BackboneSearch
