import NNINeighborhoods.TableDefs

namespace NNINeighborhoods

lemma sortTree_eq_mergeSort (t : CoreTree) : sortTree t = t.mergeSort (· ≤ ·) :=
  (List.mergeSort_eq_insertionSort (· ≤ ·) t).symm

@[simp] lemma table_size {α : Type} (N : ℕ) (f : ℕ → α) :
    (table N f).size = N := by simp [table]

lemma table_get {α : Type} (N : ℕ) (f : ℕ → α) (d : α) (i : ℕ) (h : i < N) :
    (table N f).getD i d = f i := by
  simp [table, Array.getD, h]

abbrev Checked (P : ℕ → Prop) (a len : ℕ) : Prop :=
  ∀ i : Fin len, P (a + i.val)

lemma checked_join {P : ℕ → Prop} {a len k : ℕ} (left : Checked P a len)
    (right : Checked P (a+len) k) : Checked P a (len+k) := by
  intro i
  by_cases h : i.val < len
  · exact left ⟨i.val,h⟩
  · have h' := right ⟨i.val-len,by omega⟩
    simpa only [Nat.add_assoc,Nat.add_sub_of_le (le_of_not_gt h)] using h'

lemma checked_all {P : ℕ → Prop} {N : ℕ} (h : Checked P 0 N) (i : ℕ) (hi : i < N) :
    P i := by simpa only [Nat.zero_add] using h ⟨i,hi⟩

abbrev Expansion (n k : ℕ) (T U : ℕ → CoreTree) (i : ℕ) : Prop :=
  (corePorts n (T i)).map (fun p => insertCoreLeaf n p (T i)) =
    (List.range k).map (fun j => U (i*k+j))

lemma insertion_rows (n k N : ℕ) (T U : ℕ → CoreTree)
    (h : ∀ i < N, Expansion n k T U i) :
    ((table N T).toList.flatMap fun t => (corePorts n t).map
      (fun p => insertCoreLeaf n p t)) = (table (N*k) U).toList := by
  simp only [table, List.toList_toArray]
  induction N with
  | zero => simp
  | succ N ih =>
    rw [List.range_succ,List.map_append,List.flatMap_append,
      ih (fun i hi => h i (by omega)),Nat.succ_mul,List.range_add,List.map_append]
    simp [List.map_map,Function.comp_def,h N (Nat.lt_succ_self N)]

lemma table_nodup (N : ℕ) (T : ℕ → CoreTree) (recover : CoreTree → ℕ)
    (h : ∀ i < N, recover (T i) = i) : (table N T).toList.Nodup := by
  simp only [table,List.toList_toArray]
  apply List.Nodup.map_on _ List.nodup_range
  intro i hi j hj heq
  rw [← h i (List.mem_range.mp hi),← h j (List.mem_range.mp hj),heq]

abbrev CorrectRow (n N : ℕ) (T R : ℕ → List ℕ) (i : ℕ) : Prop :=
  (∀ j ∈ R i, j < N) ∧ (R i).map T = coreNeighbors n (T i)

abbrev CorrectLevel (R : ℕ → List ℕ) (s : ℕ) (L : ℕ → ℕ) (i : ℕ) : Prop :=
  (L i = 0 → i = s) ∧ (∀ j ∈ R i, L i ≤ L j + 1) ∧
  (L i ≠ 0 → ∃ j ∈ R i, L j + 1 = L i)

lemma rows_exact_of_table (n N : ℕ) (T R : ℕ → List ℕ) (s : ℕ) (L : ℕ → ℕ)
    (h : ∀ i < N, CorrectRow n N T R i) :
    RowsExact n (table N T) (tableGraph N R s L) := by
  constructor
  · simp [tableGraph]
  intro i
  have hi : i.val < N := by simpa [tableGraph] using i.isLt
  obtain ⟨hb,he⟩ := h i hi
  simp only [graphRow,tableGraph,table_get _ _ _ _ hi,← he]
  ext x
  simp only [Finset.mem_image,List.mem_toFinset,List.mem_map]
  exact exists_congr fun j => and_congr_right fun hj => by rw [table_get _ _ _ _ (hb _ hj)]

lemma levels_of_table (n N : ℕ) (T R : ℕ → List ℕ) (s : ℕ) (L : ℕ → ℕ)
    (hs : s < N) (hz : L s = 0)
    (h : ∀ i < N, CorrectRow n N T R i)
    (hl : ∀ i < N, CorrectLevel R s L i) :
    RowConditions (tableGraph N R s L) := by
  refine ⟨by simpa [tableGraph] using hs, by simp [tableGraph], ?_, ?_⟩
  · exact (table_get N L 0 s hs).trans hz
  intro i
  have hi : i.val < N := by simpa [tableGraph] using i.isLt
  have hb := (h i hi).1
  obtain ⟨ho,hr,hd⟩ := hl i hi
  simp only [graphRow,graphLevel,tableGraph,table_size,table_get _ _ _ _ hi,List.mem_toFinset]
  refine ⟨ho,?_,?_⟩
  · intro j hj
    rw [table_get _ _ _ _ (hb j hj)]
    exact ⟨hb j hj,hr j hj⟩
  · intro hn
    obtain ⟨j,hj,he⟩ := hd hn
    exact ⟨j,hj,by rw [table_get _ _ _ _ (hb j hj),he]⟩

def tally (f : ℕ → ℕ) (a : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => tally f a k + f (a+k)

lemma tally_eq_sum (f : ℕ → ℕ) (a n : ℕ) :
    tally f a n = ∑ i ∈ Finset.range n, f (a+i) := by
  induction n <;> simp_all [tally,Finset.sum_range_succ]

lemma tally_join (f : ℕ → ℕ) (a len k : ℕ) :
    tally f a (len+k) = tally f a len + tally f (a+len) k := by
  simp only [tally_eq_sum,Finset.sum_range_add,Nat.add_assoc]

def contribution (n shape : ℕ) (T : ℕ → CoreTree) (s : ℕ) (L : ℕ → ℕ)
    (k i : ℕ) : ℕ :=
  if k = 6 then if coreShape n (T i) == shape then 1 else 0
  else if L i = k ∧ Disjoint (T i).toFinset (T s).toFinset then 1 else 0

abbrev Total (P : ℕ → ℕ → ℕ) (a len : ℕ) (v : Fin 7 → ℕ) : Prop :=
  ∀ k, tally (P k.val) a len = v k

lemma total_join {P : ℕ → ℕ → ℕ} {a len m : ℕ} {v w z : Fin 7 → ℕ}
    (left : Total P a len v) (right : Total P (a+len) m w)
    (add : ∀ k, v k + w k = z k) : Total P a (len+m) z := by
  intro k
  rw [tally_join,left k,right k,add]

lemma table_shape (n N shape : ℕ) (T : ℕ → CoreTree) (s : ℕ) (L : ℕ → ℕ)
    (v : Fin 7 → ℕ) (h : Total (contribution n shape T s L) 0 N v) :
    shapeMultiplicity n shape (table N T) = v 6 := by
  rw [← h 6]
  simp only [shapeMultiplicity,table,List.toList_toArray]
  clear h
  induction N with
  | zero => simp [tally]
  | succ N ih =>
    rw [List.range_succ,List.map_append,List.filter_append,List.length_append,ih,tally]
    by_cases hp : coreShape n (T N) = shape <;> simp [contribution,hp]

lemma table_histogram (n N shape : ℕ) (T R : ℕ → List ℕ) (s : ℕ) (L : ℕ → ℕ)
    (hs : s < N) (v : Fin 7 → ℕ) (h : Total (contribution n shape T s L) 0 N v)
    (k : ℕ) (hk : k < 6) :
    fullChangeHistogram (table N T) (tableGraph N R s L) k = v ⟨k,by omega⟩ := by
  rw [← h ⟨k,by omega⟩,tally_eq_sum]
  let f (i : ℕ) := if Disjoint ((table N T).getD i []).toFinset
      ((table N T).getD s []).toFinset ∧ (table N L).getD i 0 = k then 1 else 0
  unfold fullChangeHistogram
  rw [Finset.card_filter]
  change (∑ i : Fin (table N R).size, f i.val) = _
  rw [Fin.sum_univ_eq_sum_range f,table_size]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' := Finset.mem_range.mp hi
  dsimp only [f,contribution]
  rw [Nat.zero_add,if_neg (by omega : k ≠ 6)]
  rw [table_get N T [] i hi', table_get N T [] s hs, table_get N L 0 i hi']
  split_ifs <;> first | rfl | tauto

lemma table_six (n N shape : ℕ) (T R : ℕ → List ℕ) (s : ℕ) (L : ℕ → ℕ)
    (hs : s < N) (v : Fin 7 → ℕ) (h : Total (contribution n shape T s L) 0 N v) :
    fullChangeSix (table N T) (tableGraph N R s L) =
      [v 0,v 1,v 2,v 3,v 4,v 5] := by
  have he := table_histogram n N shape T R s L hs v h
  change [_,_,_,_,_,_] = _
  rw [he 0 (by decide),he 1 (by decide),he 2 (by decide),he 3 (by decide),
    he 4 (by decide),he 5 (by decide)]
  rfl

end NNINeighborhoods
