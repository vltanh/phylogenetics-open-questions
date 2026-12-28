module
public import DecodingAttribution.WindowDefs
public import DecodingAttribution.Optimal
public import DecodingAttribution.Severity

@[expose] public noncomputable section
namespace DecodingAttribution

open Finset

private lemma block_mem {n a b : ℕ} (r : Residue n) :
    r ∈ windowBlock n a b ↔ a ≤ r.1.val ∧ r.1.val < b ∧ r = windowResidue r.1 := by
  simp only [windowBlock,mem_image,mem_univ,mem_filter,true_and]
  constructor
  · rintro ⟨i,hi,rfl⟩
    exact ⟨hi.1,hi.2,rfl⟩
  · exact fun h => ⟨_,⟨h.1,h.2.1⟩,h.2.2.symm⟩

private lemma anchor_mem {n : ℕ} (r : Residue n) :
    r ∈ windowAnchor n ↔ r.1.val < 2 ∧ r.2 = 0 := by
  obtain ⟨i,j⟩ := r
  simp [windowAnchor,eq_comm]

private lemma anchor_width (n : ℕ) (hn : 4 ≤ n) : (windowAnchor n).card = 2 := by
  rw [← card_range 2]
  apply card_bij (fun r _ => r.1.val)
  · exact fun r hr => mem_range.mpr ((anchor_mem r).mp hr).1
  · intro a ha b hb e
    exact Prod.ext (Fin.ext e) (((anchor_mem a).mp ha).2.trans ((anchor_mem b).mp hb).2.symm)
  · intro i hi
    have := mem_range.mp hi
    exact ⟨(⟨i,by omega⟩,0),(anchor_mem _).mpr ⟨this,rfl⟩,rfl⟩

private lemma block_width (n a b : ℕ) (hb : b ≤ n) : (windowBlock n a b).card = b-a := by
  rw [← Nat.card_Ico]
  apply card_bij (fun r _ => r.1.val)
  · intro r hr
    obtain ⟨h,h',_⟩ := (block_mem r).mp hr
    exact mem_Ico.mpr ⟨h,h'⟩
  · intro r hr s hs e
    exact ((block_mem r).mp hr).2.2.trans ((congrArg windowResidue (Fin.ext e)).trans
      ((block_mem s).mp hs).2.2.symm)
  · intro i hi
    obtain ⟨h,h'⟩ := mem_Ico.mp hi
    exact ⟨windowResidue ⟨i,h'.trans_le hb⟩,(block_mem _).mpr ⟨h,h',rfl⟩,rfl⟩

private lemma anchor_disjoint (n a b : ℕ) : Disjoint (windowAnchor n) (windowBlock n a b) := by
  rw [disjoint_left]
  intro r hr h
  obtain ⟨hi,hj⟩ := (anchor_mem r).mp hr
  have he := congrArg Prod.snd ((block_mem r).mp h).2.2
  simp [windowResidue,hi,hj] at he

private lemma single_block {n : ℕ} (i : Fin n) :
    windowBlock n i.val (i.val+1) = {windowResidue i} := by
  ext r
  rw [block_mem,mem_singleton]
  constructor
  · rintro ⟨a,b,e⟩
    exact e.trans (congrArg _ (Fin.ext (by omega)))
  · rintro rfl
    exact ⟨le_rfl, Nat.lt_succ_self _,rfl⟩

private lemma anchor_row {n : ℕ} (i : Fin n) :
    ((windowAnchor n).filter fun r => r.1 = i) =
      if i.val < 2 then {(i,0)} else ∅ := by
  ext ⟨k,j⟩
  simp only [mem_filter,anchor_mem]
  split <;> simp <;> grind

private lemma block_row {n : ℕ} (i : Fin n) (a b : ℕ) :
    ((windowBlock n a b).filter fun r => r.1 = i) =
      if a ≤ i.val ∧ i.val < b then {windowResidue i} else ∅ := by
  ext ⟨k,j⟩
  simp only [mem_filter,block_mem]
  split <;> simp [windowResidue] <;> grind

private def rawWindow (n j : ℕ) : Alignment n :=
  [windowBlock n 0 j, windowBlock n j (j+1),
    windowBlock n (j+1) (j+2), windowBlock n (j+2) n]

private lemma draw_eq (n j : ℕ) :
    windowDraw n j = windowAnchor n :: (rawWindow n j).filter (fun C => decide C.Nonempty) := rfl

private lemma trace_filter {n : ℕ} (i : Fin n) (A : Alignment n) :
    rowTrace i (A.filter fun C => decide C.Nonempty) = rowTrace i A := by
  induction A with
  | nil => rfl
  | cons c A ih =>
    unfold rowTrace at *
    by_cases h : c.Nonempty
    · simp [h,ih]
    · obtain rfl := not_nonempty_iff_eq_empty.mp h
      simp [ih]

private lemma trace_raw {n : ℕ} (i : Fin n) (j : ℕ) :
    rowTrace i (rawWindow n j) = [(windowResidue i).2] := by
  simp only [rawWindow,rowTrace,List.flatMap_cons,List.flatMap_nil,block_row]
  split_ifs <;> first | omega | simp

private def tailList (n t : ℕ) : Alignment n :=
  (List.range t).map fun i => windowBlock n i (i+1)

private lemma tail_succ (n t : ℕ) : tailList n (t+1) =
    tailList n t ++ [windowBlock n t (t+1)] := by
  simp [tailList,List.range_succ]

private lemma decode_eq (n : ℕ) : windowDecode n = windowAnchor n :: tailList n n := by
  have h : (List.finRange n).map Fin.val = List.range n := by
    apply List.ext_getElem
    · simp
    · intro i hi h
      simp
  rw [windowDecode, tailList, ← h,List.map_map]
  simp [Function.comp_def,single_block]

private lemma trace_tail {n : ℕ} (i : Fin n) (t : ℕ) :
    rowTrace i (tailList n t) = if i.val < t then [(windowResidue i).2] else [] := by
  induction t with
  | zero => simp [rowTrace,tailList]
  | succ t ih =>
    rw [tail_succ]
    unfold rowTrace at *
    simp only [List.flatMap_append, ih,List.flatMap_cons,List.flatMap_nil,block_row]
    split_ifs <;> first | omega | simp

private lemma valid_tail {n : ℕ} (hn : 4 ≤ n) (T : Alignment n)
    (shape : ∀ C ∈ T, C.Nonempty ∧ ∃ a b, C = windowBlock n a b)
    (tr : ∀ i, rowTrace i T = [(windowResidue i).2]) :
    Valid (windowLengths n) (windowAnchor n :: T) := by
  constructor
  · intro C h
    rcases List.mem_cons.mp h with rfl|ht
    · refine ⟨card_pos.mp (by rw [anchor_width _ hn]; decide),?_⟩
      intro p hp q hq e
      exact Prod.ext e (((anchor_mem p).mp hp).2.trans ((anchor_mem q).mp hq).2.symm)
    · obtain ⟨hne,a,b,rfl⟩ := shape C ht
      refine ⟨hne,?_⟩
      intro p hp q hq e
      exact ((block_mem p).mp hp).2.2.trans ((congrArg windowResidue e).trans
        ((block_mem q).mp hq).2.2.symm)
  · intro i
    have h := tr i
    unfold rowTrace at *
    rw [List.flatMap_cons,h,anchor_row]
    by_cases hi : i.val < 2 <;> simp [hi,windowLengths,windowResidue]; rfl

private lemma raw_mem {n j : ℕ} {C : Column n} (hc : C ∈ rawWindow n j) :
    ∃ a b, C = windowBlock n a b := by
  simp only [rawWindow,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl|rfl|rfl|rfl <;> exact ⟨_,_,rfl⟩

theorem allWindowsValid (n : ℕ) (hn : 4 ≤ n) :
    ∀ A ∈ windowDecode n :: windowDraws n, Valid (windowLengths n) A := by
  intro A h
  rcases List.mem_cons.mp h with rfl|hd
  · rw [decode_eq]
    apply valid_tail hn
    · intro C hC
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hC
      exact ⟨by rw [single_block (⟨i,List.mem_range.mp hi⟩ : Fin n)]; simp,_,_,rfl⟩
    · intro i
      rw [trace_tail,ite_eq_left i.isLt]
  · obtain ⟨j,_,rfl⟩ := List.mem_map.mp hd
    rw [draw_eq]
    apply valid_tail hn
    · intro C hC
      obtain ⟨hc,he⟩ := List.mem_filter.mp hC
      exact ⟨of_decide_eq_true he,raw_mem hc⟩
    · intro i
      rw [trace_filter,trace_raw]

private def countsAt (n t : ℕ) : Counts n :=
  fun i => (if i.val < 2 then 1 else 0) + (if i.val < t then 1 else 0)

private lemma count_anchor (n : ℕ) :
    addColumn (fun _ => 0) (windowAnchor n) = countsAt n 0 := by
  funext i
  simp only [addColumn,anchor_row,countsAt]
  split <;> simp

private lemma count_step (n a b : ℕ) (h : a ≤ b) :
    addColumn (countsAt n a) (windowBlock n a b) = countsAt n b := by
  funext i
  simp only [addColumn,block_row,countsAt]
  split_ifs <;> simp <;> omega

private lemma transitions_append {n : ℕ} (A B : Alignment n) (c : Counts n) :
    transitions c (A ++ B) =
      transitions c A ++ transitions (A.foldl addColumn c) B := by
  induction A generalizing c with
  | nil => rfl
  | cons a A ih => simp [transitions,ih]

private lemma transition_exists {n : ℕ} (c : Counts n) (A B : Alignment n) (C : Column n)
    (hne : C.Nonempty) :
    (A.foldl addColumn c,addColumn (A.foldl addColumn c) C,C) ∈
      transitions c ((A ++ C :: B).filter (fun D => decide D.Nonempty)) := by
  induction A generalizing c with
  | nil => simp [hne,transitions]
  | cons a A ih =>
    by_cases h : a.Nonempty
    · simp only [List.cons_append,List.filter_cons, decide_eq_true h,ite_true,List.foldl_cons,
        transitions]
      exact List.mem_cons_of_mem _ (ih _)
    · obtain rfl := not_nonempty_iff_eq_empty.mp h
      have he : addColumn c ∅ = c := by funext i; simp [addColumn]
      simpa [he] using ih c

private lemma tail_count (n t : ℕ) :
    (tailList n t).foldl addColumn (countsAt n 0) = countsAt n t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [tail_succ,List.foldl_append,ih,List.foldl_cons,List.foldl_nil,count_step _ _ _ (by omega)]

private lemma in_draw (n i : ℕ) (hn : 4 ≤ n) (hi : i < n) :
    ∃ A ∈ windowDraws n, (countsAt n i, countsAt n (i+1), windowBlock n i (i+1)) ∈
      transitions (fun _ => 0) A := by
  have tip : (windowBlock n i (i+1)).Nonempty := by
    rw [single_block (⟨i,hi⟩ : Fin n)]
    simp
  by_cases h : i+1 < n
  · refine ⟨windowDraw n i,List.mem_map.mpr ⟨i,List.mem_range.mpr (by omega),rfl⟩,?_⟩
    rw [draw_eq,transitions,count_anchor]
    apply List.mem_cons_of_mem
    have a := transition_exists (countsAt n 0) [windowBlock n 0 i]
      [windowBlock n (i+1) (i+2),windowBlock n (i+2) n] _ tip
    rw [List.foldl_cons,List.foldl_nil,count_step _ _ _ (by omega),count_step _ _ _ (by omega)] at a
    exact a
  · let j := n-2
    have hj : i = j+1 := by unfold j; omega
    subst i
    refine ⟨windowDraw n j,List.mem_map.mpr ⟨j,List.mem_range.mpr (by unfold j; omega),rfl⟩,?_⟩
    rw [draw_eq,transitions,count_anchor]
    apply List.mem_cons_of_mem
    have a := transition_exists (countsAt n 0) [windowBlock n 0 j,windowBlock n j (j+1)]
      [windowBlock n (j+2) n] _ tip
    simp only [List.foldl_cons,List.foldl_nil] at a
    rw [count_step _ _ _ (by omega),count_step _ _ _ (by omega),
      count_step _ _ _ (by omega)] at a
    exact a

theorem allWindowsFeasible (n : ℕ) (hn : 4 ≤ n) :
    Feasible (windowLengths n) (windowDraws n) (windowDecode n) := by
  refine ⟨allWindowsValid n hn _ List.mem_cons_self,?_⟩
  rw [decode_eq,transitions,count_anchor]
  intro e he
  rcases List.mem_cons.mp he with rfl | he
  · refine ⟨windowDraw n 0,List.mem_map.mpr ⟨0,List.mem_range.mpr (by omega),rfl⟩,?_⟩
    rw [draw_eq,transitions,count_anchor]
    exact List.mem_cons_self
  · suffices aux : ∀ t ≤ n, e ∈ transitions (countsAt n 0) (tailList n t) →
        ∃ A ∈ windowDraws n, e ∈ transitions (fun _ => 0) A from aux n le_rfl he
    intro t ht h
    induction t with
    | zero => simp [tailList,transitions] at h
    | succ t ih =>
      rw [tail_succ,transitions_append,tail_count,transitions,count_step _ _ _ (by omega),
        List.mem_append] at h
      simp only [transitions,List.mem_singleton] at h
      rcases h with h | rfl
      · exact ih (by omega) h
      · exact in_draw n t hn ht

private lemma block_eq {n a b c d : ℕ} (hab : a < b) (hb : b ≤ n) (hd : d ≤ n) :
    windowBlock n a b = windowBlock n c d ↔ a = c ∧ b = d := by
  constructor
  · intro h
    have hc := congrArg Finset.card h
    rw [block_width n a b hb, block_width n c d hd] at hc
    have ha : a < n := by omega
    have hd' : c < n := by omega
    have ha' : windowResidue (⟨a,ha⟩ : Fin n) ∈ windowBlock n c d :=
      h ▸ (block_mem _).mpr ⟨le_rfl,hab,rfl⟩
    have hc' : windowResidue (⟨c,hd'⟩ : Fin n) ∈ windowBlock n a b := by
      rw [h]
      exact (block_mem _).mpr ⟨le_rfl,by change c < d; omega,rfl⟩
    have h1 : c ≤ a := ((block_mem _).mp ha').1
    have h2 : a ≤ c := ((block_mem _).mp hc').1
    omega
  · rintro ⟨rfl,rfl⟩
    rfl

private lemma block_in_draw {n a b j : ℕ} (hn : 4 ≤ n) (hab : a < b) (hb : b ≤ n)
    (hj : j+2 ≤ n) :
    windowBlock n a b ∈ windowDraw n j ↔
      (a = 0 ∧ b = j) ∨ (a = j ∧ b = j+1) ∨
      (a = j+1 ∧ b = j+2) ∨ (a = j+2 ∧ b = n) := by
  have ne : windowBlock n a b ≠ windowAnchor n := by
    intro e
    have h := anchor_disjoint n a b
    rw [e] at h
    have pos : 0 < (windowAnchor n).card := by rw [anchor_width n hn]; decide
    exact (card_pos.mp pos).ne_empty (disjoint_self.mp h)
  have hne : (windowBlock n a b).Nonempty := card_pos.mp (by rw [block_width _ _ _ hb]; omega)
  simp only [draw_eq,List.mem_cons,ne,false_or,List.mem_filter,decide_eq_true hne,and_true,
    rawWindow,List.not_mem_nil,or_false,block_eq hab hb (show j ≤ n by omega),
    block_eq hab hb (show j+1 ≤ n by omega), block_eq hab hb hj,block_eq hab hb le_rfl]

private lemma frequency_as_count {n : ℕ} (C : Column n) (P : ℕ → Prop) [DecidablePred P]
    (h : ∀ j, j+2 ≤ n → (C ∈ windowDraw n j ↔ P (j+1))) :
    ((windowDraws n).filter (fun D => decide (C ∈ D))).length =
      ((Ico 1 n).filter P).card := by
  rw [windowDraws,List.filter_map,List.length_map,
    ← List.toFinset_card_of_nodup (List.nodup_range.filter _),
    List.toFinset_filter,List.toFinset_range]
  apply card_bij (fun j _ => j+1)
  · intro j hj
    simp only [mem_filter,mem_range,Function.comp_apply,decide_eq_true_eq] at hj
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,by omega⟩,(h j (by omega)).mp hj.2⟩
  · intro i _ j _ e
    omega
  · intro i hi
    obtain ⟨hi,hp⟩ := mem_filter.mp hi
    obtain ⟨h₁,h₂⟩ := mem_Ico.mp hi
    refine ⟨i-1,?_,by omega⟩
    simp only [mem_filter,mem_range,Function.comp_apply,decide_eq_true_eq]
    exact ⟨by omega,(h _ (by omega)).mpr (by rwa [Nat.sub_add_cancel h₁])⟩

private lemma block_frequency {n a b : ℕ} (hn : 4 ≤ n) (hab : a < b) (hb : b ≤ n)
    (obs : ∃ j, j+2 ≤ n ∧ windowBlock n a b ∈ windowDraw n j) :
    ((windowDraws n).filter (fun D => decide (windowBlock n a b ∈ D))).length =
      if (windowBlock n a b).card = 1 then 2 else 1 := by
  rw [block_width _ _ _ hb]
  split
  · rename_i h
    rw [← star_singleton_count n (a+1) hn (by omega) (by omega)]
    apply frequency_as_count
    intro j hj
    rw [block_in_draw hn hab hb hj]
    omega
  · rename_i h
    obtain ⟨j,hj,hmem⟩ := obs
    rw [block_in_draw hn hab hb hj] at hmem
    have r := star_interval_count n (a+1) b (by omega)
    rw [ite_eq_left (by omega)] at r
    rw [← r]
    apply frequency_as_count
    intro j hj
    rw [block_in_draw hn hab hb hj]
    omega

theorem allWindowsFrequency (n : ℕ) (hn : 4 ≤ n) :
    ∀ A ∈ windowDraws n, ∀ C ∈ A, C ≠ windowAnchor n →
      ((windowDraws n).filter fun D => decide (C ∈ D)).length =
        if C.card = 1 then 2 else 1 := by
  intro A hA C hC ne
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hA
  have hj' := List.mem_range.mp hj
  have he := ((allWindowsValid n hn _ (List.mem_cons_of_mem _
    (List.mem_map.mpr ⟨j,hj,rfl⟩))).1 C hC).1
  have raw := (List.mem_filter.mp ((List.mem_cons.mp hC).resolve_left ne)).1
  simp only [List.mem_cons,List.not_mem_nil,or_false] at raw
  rcases raw with rfl|rfl|rfl|rfl <;>
    apply block_frequency hn _ (by omega) ⟨j,by omega,hC⟩ <;>
    have pos := card_pos.mpr he <;>
    rw [block_width _ _ _ (by omega)] at pos <;> omega

theorem allWindowsAnchored (n : ℕ) (hn : 4 ≤ n) :
    ∀ A ∈ windowDraws n, ∃ T, A = windowAnchor n :: T ∧ windowAnchor n ∉ T := by
  intro A hA
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hA
  refine ⟨_,rfl,?_⟩
  intro h
  obtain ⟨a,b,e⟩ := raw_mem (List.mem_filter.mp h).1
  have hd := anchor_disjoint n a b
  rw [← e] at hd
  have pos : 0 < (windowAnchor n).card := by rw [anchor_width n hn]; decide
  exact (card_pos.mp pos).ne_empty (disjoint_self.mp hd)

private lemma singleton_frequency {n : ℕ} (hn : 4 ≤ n) (i : Fin n) :
    ((windowDraws n).filter (fun D => decide ({windowResidue i} ∈ D))).length = 2 := by
  rw [← single_block]
  have h := block_frequency hn (Nat.lt_succ_self i.val) i.isLt (by
    by_cases hi : i.val+2 ≤ n
    · exact ⟨i.val,hi,(block_in_draw hn (Nat.lt_succ_self _) i.isLt hi).mpr (by omega)⟩
    · have hj : n-2+2 ≤ n := by omega
      exact ⟨n-2,hj,(block_in_draw hn (Nat.lt_succ_self _) i.isLt hj).mpr (by omega)⟩)
  simpa [single_block] using h

theorem allWindowsScore (n : ℕ) (hn : 4 ≤ n) :
    weightedScore (windowDraws n) (windowDecode n) = 2*(n-1) + 2*n := by
  have all : ((windowDraws n).filter fun D => decide (windowAnchor n ∈ D)) = windowDraws n := by
    apply List.filter_eq_self.mpr
    intro A h
    obtain ⟨_,rfl,_⟩ := allWindowsAnchored n hn A h
    exact decide_eq_true List.mem_cons_self
  simp only [weightedScore,windowDecode,List.map_cons,List.map_map,Function.comp_def,
    anchor_width n hn,all,card_singleton,singleton_frequency hn,List.map_const',
    List.sum_cons,List.sum_replicate,List.length_finRange,smul_eq_mul]
  simp [windowDraws,mul_comm]

private lemma total_count (n : ℕ) (hn : 4 ≤ n) :
    ∑ i, windowLengths n i = 2+n := by
  have h := total_width _ _ (allWindowsValid n hn _ List.mem_cons_self)
  rw [←h]
  simp [windowDecode,anchor_width n hn,Function.comp_def]

theorem allWindowsOptimal (n : ℕ) (hn : 4 ≤ n) :
    Maximizes (windowLengths n) (windowDraws n) (windowDecode n) ∧
      ∀ B : Alignment n, Maximizes (windowLengths n) (windowDraws n) B →
        weightedScore (windowDraws n) B = 2*(n-1) + 2*n ∧ B.length = n+1 ∧
        pairs B = pairs [windowAnchor n] := by
  obtain ⟨top,eq⟩ := singleton_optimum (windowLengths n) (windowDraws n)
    (windowAnchor n) (windowDecode n) (allWindowsAnchored n hn)
    (card_pos.mp (by rw [anchor_width n hn]; decide)) ⟨⟨0,by omega⟩,by simp [windowLengths]⟩
    (allWindowsFrequency n hn) (allWindowsFeasible n hn)
    (by rw [allWindowsScore n hn,anchor_width n hn,total_count n hn]; simp [windowDraws])
  refine ⟨top,?_⟩
  intro B hB
  have score := le_antisymm (top.2 B hB.1) (hB.2 _ top.1)
  obtain ⟨hl,h⟩ := eq B hB
  rw [anchor_width n hn,total_count n hn] at hl
  exact ⟨score.trans (allWindowsScore n hn),by omega,h⟩

private lemma columnSize {n : ℕ} (C : Column n)
    (h : ∀ p ∈ C, ∀ q ∈ C, p.1 = q.1 → p = q) :
    (columnPairs C).card = C.card.choose 2 := by
  let u := (C ×ˢ C).filter (fun p => p.1.1 < p.2.1)
  let v := (C ×ˢ C).filter (fun p => p.2.1 < p.1.1)
  have hd : Disjoint u v := by
    simp only [Finset.disjoint_left,u,v,Finset.mem_filter]
    exact fun _ p q => (not_lt_of_ge p.2.le) q.2
  have hu : u ∪ v = C.offDiag := by
    ext ⟨a,b⟩
    simp only [u,v,Finset.mem_union,Finset.mem_filter,Finset.mem_product,Finset.mem_offDiag]
    grind
  have he : u.card = v.card := by
    apply Finset.card_equiv (Equiv.prodComm _ _)
    simp [u,v,and_comm]
  have hc := Finset.card_union_of_disjoint hd
  rw [hu, Finset.offDiag_card, ← he, ← Nat.mul_sub_one] at hc
  change u.card = _
  rw [Nat.choose_two_right]
  omega

private lemma firstInPair {n : ℕ} (A : Alignment n) (e : Homology n) (he : e ∈ pairs A) :
    ∃ C ∈ A, e.1 ∈ C := by
  induction A with
  | nil => simp [pairs] at he
  | cons C A ih =>
    rcases Finset.mem_union.mp he with h | h
    · exact ⟨C,List.mem_cons_self,(Finset.mem_product.mp (Finset.mem_filter.mp h).1).1⟩
    · obtain ⟨D,hD,h⟩ := ih h
      exact ⟨D,List.mem_cons_of_mem _ hD,h⟩

private lemma pairsSize {n : ℕ} (A : Alignment n) (disj : A.Pairwise Disjoint)
    (h : ∀ C ∈ A, C.Nonempty ∧ ∀ p ∈ C, ∀ q ∈ C, p.1 = q.1 → p = q) :
    (pairs A).card = (A.map fun C => C.card.choose 2).sum := by
  induction A with
  | nil => simp [pairs]
  | cons C A ih =>
    obtain ⟨head,tail⟩ := List.pairwise_cons.mp disj
    have hd : Disjoint (columnPairs C) (pairs A) := by
      apply Finset.disjoint_left.mpr
      intro e hc ha
      obtain ⟨D,hD,hp⟩ := firstInPair A e ha
      exact Finset.disjoint_left.mp (head D hD)
        (Finset.mem_product.mp (Finset.mem_filter.mp hc).1).1 hp
    rw [pairs, Finset.card_union_of_disjoint hd, columnSize C (h C List.mem_cons_self).2,
      ih tail (fun D hD => h D (List.mem_cons_of_mem _ hD)), List.map_cons, List.sum_cons]


private lemma disjoint_blocks {n a b c d : ℕ} (h : b ≤ c) :
    Disjoint (windowBlock n a b) (windowBlock n c d) := by
  apply disjoint_left.mpr
  intro r h₁ h₂
  exact ((block_mem r).mp h₁).2.1.not_ge (h.trans ((block_mem r).mp h₂).1)

private lemma draw_disjoint (n j : ℕ) : (windowDraw n j).Pairwise Disjoint := by
  have h : (rawWindow n j).Pairwise Disjoint := by
    simp [rawWindow,List.pairwise_cons]
    repeat' apply And.intro
    all_goals apply disjoint_blocks; omega
  rw [draw_eq,List.pairwise_cons]
  refine ⟨?_,h.filter _⟩
  intro C hC
  obtain ⟨a,b,rfl⟩ := raw_mem (List.mem_filter.mp hC).1
  exact anchor_disjoint n a b

private lemma choose_filter {n : ℕ} (A : Alignment n) :
    ((A.filter fun c => decide c.Nonempty).map (fun c => c.card.choose 2)).sum =
      (A.map fun c => c.card.choose 2).sum := by
  induction A with
  | nil => rfl
  | cons c A ih =>
    by_cases h : c.Nonempty
    · simp [h,ih]
    obtain rfl := Finset.not_nonempty_iff_eq_empty.mp h
    simp [ih]

private lemma anchor_pairs (n : ℕ) (hn : 4 ≤ n) : (pairs [windowAnchor n]).card = 1 := by
  have h := (allWindowsValid n hn _ List.mem_cons_self).1 (windowAnchor n) List.mem_cons_self
  simp [pairs,columnSize _ h.2,anchor_width n hn]

theorem allWindowsPairCount (n j : ℕ) (hn : 4 ≤ n) (hj : j+2 ≤ n) :
    (pairs (windowDraw n j)).card = 1 + j.choose 2 + (n-j-2).choose 2 := by
  have valid := allWindowsValid n hn (windowDraw n j)
    (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨j,List.mem_range.mpr (by omega),rfl⟩))
  rw [pairsSize _ (draw_disjoint n j) valid.1,draw_eq,List.map_cons,List.sum_cons,choose_filter]
  simp only [rawWindow,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    anchor_width n hn,block_width n _ j (by omega),block_width n _ (j+1) (by omega),
    block_width _ _ (j+2) hj,block_width _ _ n le_rfl]
  rw [show n-(j+2) = n-j-2 by omega]
  simp [Nat.add_assoc]

theorem allWindowsMetrics (n : ℕ) (hn : 4 ≤ n) :
    (pairs [windowAnchor n]).card = 1 ∧
      ∀ R ∈ windowDraws n, pairs [windowAnchor n] ⊆ pairs R ∧
        4 + (n-2)*(n-4) ≤ 4*(pairs R).card ∧ 1 ≤ R.length ∧ R.length ≤ 5 := by
  refine ⟨anchor_pairs n hn,?_⟩
  intro R hR
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hR
  have h := List.mem_range.mp hj
  refine ⟨by simp [draw_eq,pairs],?_,?_,?_⟩
  · rw [allWindowsPairCount n j hn (by omega)]
    have e := (star_severity n (j+1) hn (by omega) (by omega)).2.2.1
    rw [show n-(j+1)-1 = n-j-2 by omega] at e
    exact e
  · simp [draw_eq]
  · rw [draw_eq,List.length_cons]
    exact Nat.succ_le_succ (List.length_filter_le _ _)

theorem allWindowsMaximizer (n : ℕ) (hn : 4 ≤ n) :
    Maximizes (windowLengths n) (windowDraws n) (windowDecode n) ∧
      ∀ B : Alignment n, Maximizes (windowLengths n) (windowDraws n) B →
        weightedScore (windowDraws n) B = 2*(n-1) + 2*n ∧ B.length = n+1 ∧
        pairs B = pairs [windowAnchor n] ∧
        ∀ R ∈ windowDraws n, ((n : ℚ)+1)/5 ≤ expansion B R ∧
          precision B R = 1 ∧ «recall» B R ≤ 4 / (4 + ((n-2 : ℕ) : ℚ) * (n-4 : ℕ)) := by
  obtain ⟨top,h⟩ := allWindowsOptimal n hn
  refine ⟨top,?_⟩
  intro B hB
  obtain ⟨hw,hl,hp⟩ := h B hB
  refine ⟨hw,hl,hp,?_⟩
  intro R hR
  obtain ⟨hs,hk,h₀,h₁⟩ := (allWindowsMetrics n hn).2 R hR
  have pos : (0 : ℚ) < (pairs R).card := by exact_mod_cast (show 0 < (pairs R).card by omega)
  rw [expansion,precision,«recall»,hl,hp,Finset.inter_eq_left.mpr hs,anchor_pairs n hn]
  push_cast
  refine ⟨div_le_div_of_nonneg_left (by positivity) (by exact_mod_cast h₀)
    (by exact_mod_cast h₁),div_one _,?_⟩
  rw [div_le_div_iff₀ pos (by positivity),one_mul]
  exact_mod_cast hk

theorem allWindowsLength (n j : ℕ) (hj : j+2 ≤ n) :
    (windowDraw n j).length =
      3 + (if 0 < j then 1 else 0) + (if j+2 < n then 1 else 0) := by
  have ne (a b : ℕ) (hb : b ≤ n) : (windowBlock n a b).Nonempty ↔ a < b := by
    rw [← card_pos,block_width n a b hb]
    omega
  simp only [draw_eq,rawWindow,List.filter_cons,List.filter_nil,List.length_cons,
    decide_eq_true_eq,ne _ j (by omega),ne _ (j+1) (by omega),ne _ (j+2) hj,ne _ n le_rfl]
  split_ifs <;> simp <;> omega

private lemma exact_count (n j : ℕ) (hn : 4 ≤ n) (hj : j+2 ≤ n) :
    4 * (pairs (windowDraw n j)).card = 4 + (n-2)*(n-4) +
      ((2*(j+1)-n)+(n-2*(j+1)))^2 := by
  rw [allWindowsPairCount n j hn hj]
  apply Nat.cast_injective (R := ℚ)
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,Nat.cast_one,Nat.cast_pow,
    Nat.cast_choose_two]
  rw [Nat.cast_sub (show 2 ≤ n-j by omega),Nat.cast_sub (show j ≤ n by omega),
    Nat.cast_sub (show 2 ≤ n by omega),Nat.cast_sub hn]
  rcases le_total (2*(j+1)) n with h|h
  · rw [Nat.sub_eq_zero_of_le h,Nat.cast_sub h]
    push_cast
    ring
  · rw [Nat.sub_eq_zero_of_le h,Nat.cast_sub h]
    push_cast
    ring

/-- The central window simultaneously minimizes expansion and maximizes
recall over the supported truths. The parity term is exact. -/
theorem windowExtrema (n : ℕ) (hn : 4 ≤ n) (B : Alignment n)
    (opt : Maximizes (windowLengths n) (windowDraws n) B) :
    let k := 4 + (n-2)*(n-4) + n%2
    let R := windowDraw n (n/2-1)
    R ∈ windowDraws n ∧ expansion B R = ((n : ℚ)+1)/5 ∧ «recall» B R = 4 / k ∧
      ∀ A ∈ windowDraws n, expansion B R ≤ expansion B A ∧ «recall» B A ≤ «recall» B R := by
  intro k R
  obtain ⟨_,hl,hp⟩ := (allWindowsOptimal n hn).2 B opt
  have member : R ∈ windowDraws n :=
    List.mem_map.mpr ⟨n/2-1,List.mem_range.mpr (by omega),rfl⟩
  have len : R.length = 5 := by
    rw [show R = windowDraw n (n/2-1) from rfl,allWindowsLength _ _ (by omega)]
    split_ifs <;> omega
  have central : 4 * (pairs R).card = k := by
    unfold R k
    rw [exact_count n _ hn (by omega)]
    have he : ((2*(n/2-1+1)-n)+(n-2*(n/2-1+1))) = n%2 := by omega
    rw [he]
    rcases (show n%2 = 0 ∨ n%2 = 1 by omega) with h | h <;> simp [h]
  have recEq (A : Alignment n) (h : A ∈ windowDraws n) :
      «recall» B A = 1 / (pairs A).card := by
    rw [«recall»,hp,inter_eq_left.mpr ((allWindowsMetrics n hn).2 A h).1,anchor_pairs _ hn,
      Nat.cast_one]
  have he : expansion B R = ((n : ℚ)+1)/5 := by rw [expansion,hl,len]; norm_num
  refine ⟨member,he,?_,?_⟩
  · rw [recEq _ member,← central]
    push_cast
    ring
  intro A hA
  refine ⟨he.le.trans (((allWindowsMaximizer n hn).2 B opt).2.2.2 A hA).1,?_⟩
  rw [recEq _ hA,recEq _ member]
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hA
  have hj' := List.mem_range.mp hj
  have hδ : n%2 ≤ ((2*(j+1)-n)+(n-2*(j+1)))^2 := by
    have h : n%2 ≤ (2*(j+1)-n)+(n-2*(j+1)) := by omega
    exact h.trans (Nat.le_self_pow (by decide : (2:ℕ) ≠ 0) _)
  have hk : (pairs R).card ≤ (pairs (windowDraw n j)).card := by
    have h := exact_count n j hn (by omega)
    unfold k at central
    omega
  have pos : 0 < (pairs R).card := by unfold k at central; omega
  exact div_le_div_of_nonneg_left (by norm_num) (by exact_mod_cast pos) (by exact_mod_cast hk)

end DecodingAttribution
