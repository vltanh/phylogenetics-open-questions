module
public import SecondaryCut.Defs
public section
noncomputable section
namespace SecondaryCut
open Letter

theorem same_word_zero (d : Option α → Option α → Nat) (hm : IsMetricCost d)
    (w : List α) (i : Nat) : secondary d w w i i = 0 := by
  have self : ∀ u : List α, edit d u u=0 := by
    intro u
    induction u with
    | nil => simp [edit]
    | cons a u ih => simp [edit, (hm.1 (some a) (some a)).2 rfl,ih]
  simp [secondary,self]

private theorem edit_symmetric (d : Option α → Option α → Nat)
    (sym : ∀ a b, d a b = d b a) (x y : List α) : edit d x y = edit d y x := by
  induction x,y using edit.induct with
  | case1 ys =>
    induction ys with
    | nil => rfl
    | cons y ys ih =>
      rw [edit.eq_1, List.map_cons, List.sum_cons, edit.eq_2, ← ih, ← sym none (some y)]
      rw [edit.eq_1]
  | case2 x xs ih =>
    rw [edit.eq_2, edit.eq_1, List.map_cons, List.sum_cons, sym (some x) none, ih, edit.eq_1]
  | case3 a as b bs hd hi hj =>
    rw [edit.eq_3 d a as b bs, edit.eq_3 d b bs a as, hd, hi, hj,
      sym (some a) (some b), sym (some a) none, sym none (some b)]
    rw [min_comm (d none (some a) + edit d (b::bs) as)]

private theorem secondary_symmetric (d : Option α → Option α → Nat) (hm : IsMetricCost d)
    (x y : List α) (i j : Nat) : secondary d x y i j = secondary d y x j i := by
  unfold secondary
  rw [edit_symmetric d hm.2.1 (x.take i) (y.take j),
    edit_symmetric d hm.2.1 (x.drop i) (y.drop j),edit_symmetric d hm.2.1 x y]

private theorem symmetry_doubles (f : V n → V n → ℝ)
    (sym : ∀ i j, f i j = f j i) (diag : ∀ i, f i i = 0) :
    (∑ e ∈ pairs n, f e.1 e.2) = (∑ i, ∑ j, f i j)/2 := by
  have full : (∑ i, ∑ j, f i j) = ∑ e : V n × V n, f e.1 e.2 := by
    simpa only [Finset.univ_product_univ] using
      (Finset.sum_product Finset.univ Finset.univ (fun e : V n × V n => f e.1 e.2)).symm
  have reverse :
      (∑ e : V n × V n, if e.1 < e.2 then f e.1 e.2 else 0) =
      ∑ e : V n × V n, if e.2 < e.1 then f e.1 e.2 else 0 := by
    let g (e : V n × V n) := if e.1 < e.2 then f e.1 e.2 else 0
    have h := Equiv.sum_comp (Equiv.prodComm (V n) (V n)) g
    rw [← h]
    refine Finset.sum_congr rfl fun e _ => ?_
    change (if e.2 < e.1 then f e.2 e.1 else 0) = _
    rw [sym e.2 e.1]
  have both :
      (∑ e : V n × V n, if e.1 < e.2 then f e.1 e.2 else 0) +
      (∑ e : V n × V n, if e.2 < e.1 then f e.1 e.2 else 0) =
      ∑ e : V n × V n, f e.1 e.2 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    rcases lt_trichotomy e.1 e.2 with h | h | h
    · simp [h,not_lt_of_ge h.le]
    · simp [h,diag]
    · simp [h,not_lt_of_ge h.le]
  rw [full]
  unfold pairs
  rw [Finset.sum_filter]
  linarith

private def unaryCost (d : Option α → Option α → Nat)
    (a : List α) (h : Nat) (anchorWeight : ℝ) (rows : V n → List α)
    (w : V n → ℝ) (c : V n → Nat) (i : V n) : ℝ :=
  anchorWeight*w i*secondary d a (rows i) h (c i)

private def pairCost (d : Option α → Option α → Nat)
    (rows : V n → List α) (w : V n → ℝ) (c : V n → Nat) (i j : V n) : ℝ :=
  w i * w j * secondary d (rows i) (rows j) (c i) (c j)

private theorem pairCost_symm (d : Option α → Option α → Nat) (hm : IsMetricCost d)
    (rows : V n → List α) (w : V n → ℝ) (c : V n → Nat) (i j : V n) :
    pairCost d rows w c i j = pairCost d rows w c j i := by
  unfold pairCost
  rw [secondary_symmetric d hm (rows i) (rows j) (c i) (c j), mul_comm (w i) (w j)]

private theorem factCost_square (d : Option α → Option α → Nat) (hm : IsMetricCost d)
    (a : List α) (h : Nat) (anchorWeight : ℝ) (rows : V n → List α) (w : V n → ℝ) (c : V n → Nat) :
    factCost d a h anchorWeight rows w c =
      (∑ i, unaryCost d a h anchorWeight rows w c i) + (∑ i, ∑ j, pairCost d rows w c i j)/2 := by
  unfold factCost
  congr 1
  exact symmetry_doubles _ (pairCost_symm d hm rows w c) (fun i => by
    simp [pairCost, same_word_zero d hm])

private theorem sum_by_type [DecidableEq α] (rows : V n → List α) (w : V n → ℝ)
    (f : List α → ℝ) :
    (∑ i, w i * f (rows i)) = ∑ t ∈ types rows, mass rows w t * f t := by
  rw [← Finset.sum_fiberwise_of_maps_to (t := types rows)
    (fun i _ => Finset.mem_image_of_mem rows (Finset.mem_univ i)) (fun i => w i * f (rows i))]
  refine Finset.sum_congr rfl fun t _ => ?_
  unfold mass
  rw [← Finset.sum_filter, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2]

theorem aggregated_value [DecidableEq α] (d : Option α → Option α → Nat) (hm : IsMetricCost d)
    (a : List α) (h : Nat) (anchorWeight : ℝ) (rows : V n → List α) (w : V n → ℝ) (g : List α → Nat) :
    groupCost d a h anchorWeight rows w g = factCost d a h anchorWeight rows w (fun i => g (rows i)) := by
  rw [factCost_square d hm]
  unfold groupCost
  dsimp only
  congr 1
  · unfold unaryCost
    symm
    convert sum_by_type rows w (fun t => anchorWeight * secondary d a t h (g t)) using 1
    · exact Finset.sum_congr rfl fun i _ => by ring
    · exact Finset.sum_congr rfl fun t _ => by ring
  · congr 1
    unfold pairCost
    symm
    calc
      _ = ∑ i, w i * ∑ j, w j * secondary d (rows i) (rows j) (g (rows i)) (g (rows j)) := by
        simp_rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      _ = ∑ i, w i * ∑ u ∈ types rows, mass rows w u *
            secondary d (rows i) u (g (rows i)) (g u) := by
        exact Finset.sum_congr rfl fun i _ => congrArg (w i * ·)
          (sum_by_type rows w (fun u => secondary d (rows i) u (g (rows i)) (g u)))
      _ = _ := by
        rw [sum_by_type rows w (fun t => ∑ u ∈ types rows, mass rows w u * secondary d t u (g t) (g u))]
        simp_rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun u _ => by ring

private theorem factCost_blocks (d : Option α → Option α → Nat) (hm : IsMetricCost d)
    (a : List α) (h : Nat) (anchorWeight : ℝ) (rows : V n → List α)
    (w : V n → ℝ) (c : V n → Nat) (S : Finset (V n)) :
    let O := Finset.univ \ S
    let P := pairCost d rows w c
    factCost d a h anchorWeight rows w c =
      ((∑ i ∈ O, unaryCost d a h anchorWeight rows w c i) +
        (∑ i ∈ O, ∑ j ∈ O, P i j)/2) +
      (∑ i ∈ S, w i * (anchorWeight * secondary d a (rows i) h (c i) +
        ∑ j ∈ O, w j * secondary d (rows i) (rows j) (c i) (c j))) +
      (∑ i ∈ S, ∑ j ∈ S, P i j)/2 := by
  let O := (Finset.univ : Finset (V n)) \ S
  let P := pairCost d rows w c
  let J := unaryCost d a h anchorWeight rows w c
  change factCost d a h anchorWeight rows w c =
    ((∑ i ∈ O, J i) + (∑ i ∈ O, ∑ j ∈ O, P i j)/2) +
      (∑ i ∈ S, w i * (anchorWeight * secondary d a (rows i) h (c i) +
        ∑ j ∈ O, w j * secondary d (rows i) (rows j) (c i) (c j))) +
      (∑ i ∈ S, ∑ j ∈ S, P i j)/2
  have split_sum (f : V n → ℝ) : (∑ i, f i) = ∑ i ∈ O, f i + ∑ i ∈ S, f i :=
    (Finset.sum_sdiff (Finset.subset_univ S)).symm
  have column (i : V n) : (∑ j, P i j) = ∑ j ∈ O, P i j + ∑ j ∈ S, P i j :=
    split_sum (P i)
  have swap : (∑ i ∈ O, ∑ j ∈ S, P i j) = ∑ i ∈ S, ∑ j ∈ O, P i j := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ =>
      pairCost_symm d hm rows w c i j
  have inside :
      (∑ i ∈ S, w i * (anchorWeight * secondary d a (rows i) h (c i) +
          ∑ j ∈ O, w j * secondary d (rows i) (rows j) (c i) (c j))) =
        (∑ i ∈ S, J i) + ∑ i ∈ S, ∑ j ∈ O, P i j := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp [J, P, unaryCost, pairCost]
    rw [mul_add, Finset.mul_sum]
    congr 1
    · ring
    · exact Finset.sum_congr rfl fun j _ => by ring
  rw [factCost_square d hm]
  change (∑ i, J i) + (∑ i, ∑ j, P i j)/2 = _
  rw [split_sum J, split_sum (fun i => ∑ j, P i j), inside]
  simp_rw [column, Finset.sum_add_distrib]
  rw [swap]
  ring

private theorem improve_word_class [DecidableEq α] (d : Option α → Option α → Nat)
    (hm : IsMetricCost d) (a t : List α) (h : Nat) (anchorWeight : ℝ) (rows : V n → List α)
    (w : V n → ℝ) (hw : ∀ i, 0 ≤ w i) (c : V n → Nat) (hc : feasible rows c) :
    ∃ k ≤ t.length, factCost d a h anchorWeight rows w (fun i => if rows i=t then k else c i)
      ≤ factCost d a h anchorWeight rows w c := by
  let S := Finset.univ.filter (fun i : V n => rows i=t)
  let O := (Finset.univ : Finset (V n)) \ S
  let entry (k : Nat) : ℝ := anchorWeight * secondary d a t h k +
    ∑ j ∈ O, w j * secondary d t (rows j) k (c j)
  have nonempty : (Finset.range (t.length+1)).Nonempty := ⟨0,by simp⟩
  obtain ⟨k,hk,hbest⟩ := Finset.exists_min_image _ entry nonempty
  let c' (i : V n) : Nat := if rows i=t then k else c i
  refine ⟨k,by simpa using hk,?_⟩
  change factCost d a h anchorWeight rows w c' ≤ _
  have same (i : V n) (hi : i ∈ O) : c' i = c i := by
    have he : rows i ≠ t := fun e => (Finset.mem_sdiff.mp hi).2
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _,e⟩)
    simp [c',he]
  have group (i : V n) (hi : i ∈ S) : rows i = t := (Finset.mem_filter.mp hi).2
  have allSame (i : V n) (hi : i ∈ S) : c' i = k := by simp [c',group i hi]
  have unarySame :
      (∑ i ∈ O, unaryCost d a h anchorWeight rows w c' i) =
        ∑ i ∈ O, unaryCost d a h anchorWeight rows w c i := by
    exact Finset.sum_congr rfl fun i hi => by rw [unaryCost,unaryCost,same i hi]
  have outerSame :
      (∑ i ∈ O, ∑ j ∈ O, pairCost d rows w c' i j) =
        ∑ i ∈ O, ∑ j ∈ O, pairCost d rows w c i j := by
    exact Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => by
      rw [pairCost,pairCost,same i hi,same j hj]
  have middle (q : V n → Nat) (i : V n) (hi : i ∈ S) (sameOutside : ∀ j ∈ O, q j = c j) :
      (anchorWeight * secondary d a (rows i) h (q i) +
        ∑ j ∈ O, w j * secondary d (rows i) (rows j) (q i) (q j)) =
        entry (q i) := by
    unfold entry
    rw [group i hi]
    congr 1
    exact Finset.sum_congr rfl fun j hj => by rw [sameOutside j hj]
  have improve :
      (∑ i ∈ S, w i * (anchorWeight * secondary d a (rows i) h (c' i) +
        ∑ j ∈ O, w j * secondary d (rows i) (rows j) (c' i) (c' j))) ≤
      ∑ i ∈ S, w i * (anchorWeight * secondary d a (rows i) h (c i) +
        ∑ j ∈ O, w j * secondary d (rows i) (rows j) (c i) (c j)) := by
    refine Finset.sum_le_sum fun i hi => ?_
    rw [middle c' i hi same,middle c i hi (fun _ _ => rfl),allSame i hi]
    apply mul_le_mul_of_nonneg_left _ (hw i)
    apply hbest
    have feas := hc i
    rw [group i hi] at feas
    simpa using feas
  have withinZero : (∑ i ∈ S, ∑ j ∈ S, pairCost d rows w c' i j) = 0 := by
    refine Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun j hj => ?_
    rw [pairCost,group i hi,group j hj,allSame i hi,allSame j hj,same_word_zero d hm]
    simp
  have withinNonneg : 0 ≤ ∑ i ∈ S, ∑ j ∈ S, pairCost d rows w c i j := by
    exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      mul_nonneg (mul_nonneg (hw i) (hw j)) (Nat.cast_nonneg _)
  have cBlocks := factCost_blocks d hm a h anchorWeight rows w c S
  have c'Blocks := factCost_blocks d hm a h anchorWeight rows w c' S
  dsimp only at cBlocks c'Blocks
  rw [cBlocks,c'Blocks,unarySame,outerSame,withinZero]
  linarith

theorem coalesce [DecidableEq α] (d : Option α → Option α → Nat) (hm : IsMetricCost d)
    (a : List α) (h : Nat) (anchorWeight : ℝ) (h₀ : 0 ≤ anchorWeight) (rows : V n → List α)
    (w : V n → ℝ) (hw : ∀ i, 0 ≤ w i) (c : V n → Nat) (hc : feasible rows c) :
    ∃ g : List α → Nat, (∀ t ∈ types rows, g t ≤ t.length) ∧
      factCost d a h anchorWeight rows w (fun i => g (rows i)) ≤ factCost d a h anchorWeight rows w c := by
  classical
  have process (S : Finset (List α)) :
      ∃ c' : V n → Nat, feasible rows c' ∧
        (∀ i j, rows i = rows j → rows i ∈ S → c' i = c' j) ∧
        factCost d a h anchorWeight rows w c' ≤ factCost d a h anchorWeight rows w c := by
    induction S using Finset.induction_on with
    | empty => exact ⟨c,hc,by simp,le_rfl⟩
    | @insert t S ht ih =>
      obtain ⟨z,hz,hconst,hOld⟩ := ih
      obtain ⟨k,hk,hbetter⟩ := improve_word_class d hm a t h anchorWeight rows w hw z hz
      let out (i : V n) := if rows i=t then k else z i
      refine ⟨out,?_,?_,hbetter.trans hOld⟩
      · intro i
        by_cases hi : rows i=t
        · simpa [out,hi] using hk
        · simpa [out,hi] using hz i
      · intro i j he hi
        rcases Finset.mem_insert.mp hi with hit | hin
        · simp [out,hit,← he]
        · have no : rows i ≠ t := fun eq => ht (eq ▸ hin)
          have nj : rows j ≠ t := he ▸ no
          simpa [out,no,nj] using hconst i j he hin
  obtain ⟨z,hz,hconst,hle⟩ := process (types rows)
  have witness (t : List α) (ht : t ∈ types rows) : ∃ i, rows i=t :=
    ((Finset.mem_image.mp ht).imp fun _ h => h.2)
  let g (t : List α) : Nat := if ht : t ∈ types rows then z (Classical.choose (witness t ht)) else 0
  have align (i : V n) : g (rows i) = z i := by
    have ht : rows i ∈ types rows := Finset.mem_image_of_mem rows (Finset.mem_univ _)
    unfold g
    rw [dite_eq_left ht]
    exact (hconst i _ (Classical.choose_spec (witness _ ht)).symm ht).symm
  refine ⟨g,?_,?_⟩
  · intro t ht
    unfold g
    rw [dite_eq_left ht]
    have he := Classical.choose_spec (witness t ht)
    exact (hz (Classical.choose (witness t ht))).trans_eq (congrArg List.length he)
  · simpa only [align] using hle

theorem exact_type_search [DecidableEq α] (d : Option α → Option α → Nat) (hm : IsMetricCost d)
    (a : List α) (h : Nat) (anchorWeight : ℝ) (h₀ : 0 ≤ anchorWeight) (rows : V n → List α)
    (w : V n → ℝ) (hw : ∀ i, 0 ≤ w i) (U : ℝ) :
    (∃ c, feasible rows c ∧ factCost d a h anchorWeight rows w c ≤ U) ↔
    (∃ g : List α → Nat, (∀ t ∈ types rows, g t ≤ t.length) ∧ groupCost d a h anchorWeight rows w g ≤ U) := by
  constructor
  · rintro ⟨c,hc,hU⟩
    obtain ⟨g,hg,hle⟩ := coalesce d hm a h anchorWeight h₀ rows w hw c hc
    exact ⟨g,hg,(aggregated_value d hm a h anchorWeight rows w g) ▸ hle.trans hU⟩
  · rintro ⟨g,hg,hU⟩
    rw [aggregated_value d hm a h anchorWeight rows w g] at hU
    exact ⟨_,fun i => hg _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)),hU⟩

end SecondaryCut
