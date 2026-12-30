module

public import KmerOverlap.LimitDefs

public section

open scoped BigOperators
open Function

namespace KmerOverlap

variable {A I : Type} {h k : ℕ}

private theorem wordCount_sum [Fintype A] [DecidableEq A] (row : List A) :
    (∑ w : Fin k → A, wordCount row w) = row.length + 1 - k := by
  classical
  have window (w : Fin k → A) : wordCount row w =
      ∑ j ∈ Finset.range (row.length + 1 - k),
        if (row.drop j).take k = List.ofFn w then 1 else 0 := by
    unfold wordCount
    rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _), List.toFinset_filter,
      List.toFinset_range, Finset.card_filter]
    simp
  simp_rw [window]
  rw [Finset.sum_comm]
  calc
    _ = ∑ _j ∈ Finset.range (row.length + 1 - k), (1 : ℕ) := by
      apply Finset.sum_congr rfl
      intro j hj
      have hk : k ≤ (row.drop j).length := by
        rw [Finset.mem_range] at hj
        simp only [List.length_drop]
        omega
      have hw : ((row.drop j).take k).length = k := List.length_take.trans (Nat.min_eq_left hk)
      let w : Fin k → A := fun i => ((row.drop j).take k)[i.val]'(by omega)
      have hw' : List.ofFn w = (row.drop j).take k := by
        apply List.ext_getElem
        · simp [hw]
        · simp [w]
      simp_rw [← hw', List.ofFn_inj]
      simp
    _ = _ := by simp

private def shiftContext (a : A) (v : Fin h → A) : Fin h → A :=
  Fin.tail (Fin.snoc (α := fun _ => A) v a)

private theorem iterate_shiftContext (a : A) (v : Fin h → A)
    (n : ℕ) (i : Fin h) (hi : h ≤ (i : ℕ) + n) : (shiftContext a)^[n] v i = a := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    change Fin.snoc (α := fun _ => A) ((shiftContext a)^[n] v) a i.succ = a
    by_cases hb : (i : ℕ) + 1 < h
    · let j : Fin h := ⟨(i : ℕ) + 1, hb⟩
      have hj : j.castSucc = i.succ := Fin.ext rfl
      rw [← hj, Fin.snoc_castSucc]
      apply ih
      change h ≤ (i : ℕ) + 1 + n
      omega
    · have hj : i.succ = Fin.last h := by
        apply Fin.ext
        simp only [Fin.val_succ, Fin.val_last]
        omega
      rw [hj, Fin.snoc_last]

private theorem balanced_flow_zero {V : Type} [Fintype V] [DecidableEq V]
    (f : V → V) (g : V → ℤ) (n : ℕ) (r : V)
    (collapse : ∀ v, f^[n] v = r)
    (balance : ∀ u, g u = ∑ v, if f v = u then g v else 0)
    (total : ∑ v, g v = 0) (u : V) : g u = 0 := by
  have step (p : V → V) : (∑ v, if p v = u then g v else 0) =
      ∑ v, if p (f v) = u then g v else 0 := by
    calc
      _ = ∑ v, ∑ w, if p v = u ∧ f w = v then g w else 0 := by
        apply Finset.sum_congr rfl
        intro v _
        rw [balance v]
        by_cases hv : p v = u <;> simp [hv]
      _ = ∑ w, ∑ v, if p v = u ∧ f w = v then g w else 0 := Finset.sum_comm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro w _
        rw [Finset.sum_eq_single (f w)]
        · simp
        · intro v _ hne
          simp [Ne.symm hne]
        · simp
  have iter (j : ℕ) : g u = ∑ v, if f^[j] v = u then g v else 0 := by
    induction j with
    | zero =>
      rw [Finset.sum_eq_single u]
      · simp
      · intro v _ hne
        simp [hne]
      · simp
    | succ j ih =>
      simp only [Function.iterate_succ_apply]
      exact ih.trans (step (f^[j]))
  rw [iter n]
  simp only [collapse]
  by_cases hru : r = u <;> simp [hru, total]

private theorem sum_omitted [Fintype A] [DecidableEq A] (a : A)
    (g : (Fin (h + 1) → A) → ℤ) (hg : ∀ w, w (Fin.last h) ≠ a → g w = 0)
    (test : (Fin (h + 1) → A) → Prop) [DecidablePred test] :
    (∑ w, if test w then g w else 0) =
      ∑ v : Fin h → A, if test (Fin.snoc v a) then g (Fin.snoc v a) else 0 := by
  classical
  let e : A × (Fin h → A) ≃ (Fin (h + 1) → A) := Fin.snocEquiv (fun _ => A)
  rw [← Fintype.sum_equiv e _ _ (fun _ => rfl), Fintype.sum_prod_type]
  rw [Finset.sum_eq_single a]
  · rfl
  · intro b _ hba
    apply Finset.sum_eq_zero
    intro v _
    have hz : g (Fin.snoc v b) = 0 := hg _ (by simpa using hba)
    change (if test (Fin.snoc v b) then g (Fin.snoc v b) else 0) = 0
    simp [hz]
  · simp

private theorem sum_init_eq [Fintype A] [DecidableEq A] (g : (Fin (h + 1) → A) → ℤ)
    (u : Fin h → A) :
    (∑ x, if Fin.init x = u then g x else 0) = ∑ b : A, g (Fin.snoc u b) := by
  classical
  let e : A × (Fin h → A) ≃ (Fin (h + 1) → A) := Fin.snocEquiv (fun _ => A)
  rw [← Fintype.sum_equiv e _ _ (fun _ => rfl), Fintype.sum_prod_type]
  simp only [e, Fin.snocEquiv_apply, Fin.init_snoc]
  apply Finset.sum_congr rfl
  intro b _
  simp [Finset.sum_ite_eq']

private theorem sum_tail_eq [Fintype A] [DecidableEq A] (g : (Fin (h + 1) → A) → ℤ)
    (u : Fin h → A) :
    (∑ x, if Fin.tail x = u then g x else 0) = ∑ b : A, g (Fin.cons b u) := by
  classical
  let e : A × (Fin h → A) ≃ (Fin (h + 1) → A) := Fin.consEquiv (fun _ => A)
  rw [← Fintype.sum_equiv e _ _ (fun _ => rfl), Fintype.sum_prod_type]
  simp only [e, Fin.consEquiv_apply, Fin.tail_cons]
  apply Finset.sum_congr rfl
  intro b _
  simp [Finset.sum_ite_eq']

theorem retained_and_flow_determine_counts [Fintype A] [DecidableEq A] (a : A) (h : ℕ)
    (xs ys : List (Column A I)) (hl : xs.length = ys.length)
    (hFlow : countDelta (listCounts (h+1) xs) = countDelta (listCounts (h+1) ys))
    (hc : ∀ j, retainedCount a h xs j = retainedCount a h ys j) :
    listCounts (h+1) xs = listCounts (h+1) ys := by
  classical
  funext i w
  let g (x : Fin (h + 1) → A) : ℤ :=
    (listCounts (h+1) xs i x : ℤ) - (listCounts (h+1) ys i x : ℤ)
  have support (x : Fin (h + 1) → A) (hx : x (Fin.last h) ≠ a) : g x = 0 := by
    have e : listCounts (h+1) xs i x = listCounts (h+1) ys i x := hc (i, ⟨x, hx⟩)
    simp [g, e]
  have total : ∑ x, g x = 0 := by
    simp only [g, listCounts, Finset.sum_sub_distrib, ← Nat.cast_sum, wordCount_sum,
      List.length_map, hl, sub_self]
  have vertex_balance (v : Fin h → A) :
      (∑ x, if Fin.init x = v then g x else 0) =
        ∑ x, if Fin.tail x = v then g x else 0 := by
    rw [sum_init_eq, sum_tail_eq]
    have hv := congrFun (congrFun hFlow i) v
    simp only [countDelta] at hv
    simp only [g, Finset.sum_sub_distrib]
    omega
  let f (v : Fin h → A) := g (Fin.snoc v a)
  have total' : ∑ v, f v = 0 := by
    simpa [f] using (sum_omitted a g support (fun _ => True)).symm.trans total
  have vertex_balance' (v : Fin h → A) : f v = ∑ u, if shiftContext a u = v then f u else 0 := by
    have hv := vertex_balance v
    rw [sum_omitted a g support (fun x => Fin.init x = v),
      sum_omitted a g support (fun x => Fin.tail x = v)] at hv
    calc
      f v = ∑ u : Fin h → A, if Fin.init (Fin.snoc (α := fun _ => A) u a) = v
          then g (Fin.snoc u a) else 0 := by
        simp only [Fin.init_snoc]
        rw [Finset.sum_ite_eq']
        simp [f]
      _ = ∑ u : Fin h → A, if Fin.tail (Fin.snoc (α := fun _ => A) u a) = v
          then g (Fin.snoc u a) else 0 := hv
      _ = _ := by
        apply Finset.sum_congr rfl
        intro u _
        by_cases hu : shiftContext a u = v <;> simp [shiftContext, f] at hu ⊢ <;> simp [hu]
  have collapse (v : Fin h → A) : (shiftContext a)^[h] v = fun _ => a := by
    funext j
    exact iterate_shiftContext a v h j (by omega)
  have hz : g w = 0 := by
    by_cases hw : w (Fin.last h) = a
    · have hw' : Fin.snoc (Fin.init w) a = w := by
        rw [← hw, Fin.snoc_init_self]
      have hzero := balanced_flow_zero (shiftContext a) f h (fun _ => a)
        collapse vertex_balance' total' (Fin.init w)
      simpa [f, hw'] using hzero
    · exact support w hw
  simp only [g] at hz
  omega

theorem jc_transition_positive {t : ℝ} (ht : 0 < t) (a b : Fin 4) :
    0 < jcTransition t a b := by
  have he : Real.exp (-t) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hp : 0 < (1 - Real.exp (-t)) / 4 := by linarith
  unfold jcTransition
  split
  · linarith [Real.exp_pos (-t)]
  · simpa using hp

theorem jc_transition_normalized (t : ℝ) (a : Fin 4) :
    (∑ b, jcTransition t a b) = 1 := by
  simp [jcTransition, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.sum_const,
    nsmul_eq_mul]
  ring

theorem jc_transition_stationary (t : ℝ) (b : Fin 4) :
    (∑ a : Fin 4, (1 / 4 : ℝ) * jcTransition t a b) = 1 / 4 := by
  rw [← Finset.mul_sum]
  have symmetry (a : Fin 4) : jcTransition t a b = jcTransition t b a := by
    simp [jcTransition, eq_comm]
  simp_rw [symmetry, jc_transition_normalized, mul_one]

private theorem init_word_list (w : Fin (h + 1) → A) :
    (List.ofFn w).take h = List.ofFn (Fin.init w) := by
  apply List.ext_getElem
  · simp
  · intro i _ _
    simp only [List.getElem_take, List.getElem_ofFn, Fin.init]
    congr 1

private theorem tail_word_list (w : Fin (h + 1) → A) :
    (List.ofFn w).drop 1 = List.ofFn (Fin.tail w) := by
  apply List.ext_getElem
  · simp
  · simp [Fin.tail]

private theorem count_as_window_sum [Fintype A] [DecidableEq A]
    (row : List A) (u : Fin h → A) (edge : (Fin (h+1) → A) → (Fin h → A))
    (part : List A → List A)
    (edgePart : ∀ w, part (List.ofFn w) = List.ofFn (edge w)) :
    (∑ w, if edge w = u then (wordCount row w : ℤ) else 0) =
      ∑ j ∈ Finset.range (row.length - h),
        if part ((row.drop j).take (h+1)) = List.ofFn u then 1 else 0 := by
  classical
  have window (w : Fin (h+1) → A) : (wordCount row w : ℤ) =
      ∑ j ∈ Finset.range (row.length - h),
        if (row.drop j).take (h+1) = List.ofFn w then 1 else 0 := by
    unfold wordCount
    simp only [Nat.add_sub_add_right]
    rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _), List.toFinset_filter,
      List.toFinset_range, Finset.card_filter, Nat.cast_sum]
    norm_cast
    simp
  calc
    _ = ∑ w, ∑ j ∈ Finset.range (row.length - h),
          if edge w = u ∧ (row.drop j).take (h+1) = List.ofFn w then (1 : ℤ) else 0 := by
      apply Finset.sum_congr rfl
      intro w _
      by_cases hw : edge w = u <;> simp [hw, window]
    _ = ∑ j ∈ Finset.range (row.length - h), ∑ w,
          if edge w = u ∧ (row.drop j).take (h+1) = List.ofFn w then (1 : ℤ) else 0 :=
        Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j hj
      have hlen : h+1 ≤ (row.drop j).length := by
        rw [Finset.mem_range] at hj
        simp only [List.length_drop]
        omega
      have hlen' : ((row.drop j).take (h+1)).length = h+1 := List.length_take.trans (Nat.min_eq_left hlen)
      let w : Fin (h+1) → A := fun i => ((row.drop j).take (h+1))[i.val]'(by omega)
      have as_word : List.ofFn w = (row.drop j).take (h+1) := by
        apply List.ext_getElem
        · simp [hlen']
        · intro i _ _
          simp only [List.getElem_ofFn, w]
      rw [← as_word, edgePart]
      simp only [List.ofFn_inj]
      rw [Finset.sum_eq_single w]
      · simp
      · intro z _ hne
        simp [Ne.symm hne]
      · simp

private theorem telescope_hits (f : ℕ → ℤ) (N : ℕ) :
    (∑ j ∈ Finset.range N, (f j - f (j + 1))) = f 0 - f N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    ring

private theorem row_count_flow [Fintype A] [DecidableEq A] (h : ℕ) (row : List A)
    (hlen : h ≤ row.length) (u : Fin h → A) :
    (∑ b : A, (wordCount row (Fin.snoc u b) : ℤ)) -
        (∑ b : A, (wordCount row (Fin.cons b u) : ℤ)) =
      (if row.take h = List.ofFn u then 1 else 0) -
        (if row.drop (row.length - h) = List.ofFn u then 1 else 0) := by
  let f (j : ℕ) : ℤ := if (row.drop j).take h = List.ofFn u then 1 else 0
  have takeShift (j : ℕ) : ((row.drop j).take (h+1)).take h = (row.drop j).take h := by
    rw [List.take_take, Nat.min_eq_left (by omega)]
  have dropShift (j : ℕ) : ((row.drop j).take (h+1)).drop 1 = (row.drop (j+1)).take h := by
    simp [List.drop_take, List.drop_drop]
  rw [← sum_init_eq (fun w => (wordCount row w : ℤ)) u,
      ← sum_tail_eq (fun w => (wordCount row w : ℤ)) u,
      count_as_window_sum row u Fin.init (fun xs => xs.take h) init_word_list,
      count_as_window_sum row u Fin.tail (fun xs => xs.drop 1) tail_word_list]
  simp only [takeShift, dropShift]
  change (∑ j ∈ Finset.range (row.length - h), f j) -
      (∑ j ∈ Finset.range (row.length - h), f (j+1)) = _
  rw [← Finset.sum_sub_distrib, telescope_hits]
  have end_len : (row.drop (row.length - h)).length ≤ h := by
    simp only [List.length_drop]
    omega
  simp [f, List.take_of_length_le end_len]

theorem count_flow_is_imbalance [Fintype A] [DecidableEq A] (h : ℕ)
    (xs : List (Column A I)) (hlen : h ≤ xs.length) :
    countDelta (listCounts (h + 1) xs) = endpointsDelta h xs := by
  funext i u
  have len : h ≤ (xs.map (fun x => x i)).length := by simpa
  simp only [countDelta, endpointsDelta, listCounts, lastColumns]
  have flow := row_count_flow h (xs.map (fun x => x i)) len u
  simp only [← List.map_take, ← List.map_drop, List.length_map] at flow
  convert flow using 1
  by_cases hs : (xs.take h).map (fun x => x i) = List.ofFn u <;>
    by_cases ht : (xs.drop (xs.length - h)).map (fun x => x i) = List.ofFn u <;>
    simp only [hs, ht, ite_true, ite_false]

theorem retained_counts_determine_full [Fintype A] [DecidableEq A] (a : A) (h : ℕ)
    (xs ys : List (Column A I)) (hl : xs.length = ys.length)
    (hstart : xs.take h = ys.take h) (hfinish : lastColumns h xs = lastColumns h ys)
    (hc : ∀ j, retainedCount a h xs j = retainedCount a h ys j) :
    listCounts (h + 1) xs = listCounts (h + 1) ys := by
  by_cases hh : h ≤ xs.length
  · apply retained_and_flow_determine_counts a h xs ys hl _ hc
    rw [count_flow_is_imbalance h xs hh, count_flow_is_imbalance h ys (by omega)]
    funext i u
    unfold endpointsDelta
    rw [hstart, hfinish]
  · funext i w
    simp [listCounts, wordCount, hl, show (ys.length + 1) - (h + 1) = 0 by omega]


private theorem context_pair_unique [DecidableEq A] {s t u v : Context A I h}
    (different : ∀ i, s i ≠ t i) (same : contextDelta u v = contextDelta s t) :
    u = s ∧ v = t := by
  constructor
  · funext i
    have atStart := congrFun (congrFun same i) (s i)
    by_contra bad
    simp only [contextDelta, bad, Ne.symm (different i), ite_false, ite_true,
      sub_zero] at atStart
    split at atStart <;> omega
  · funext i
    have atEnd := congrFun (congrFun same i) (t i)
    by_contra bad
    simp only [contextDelta, bad, different i, ite_false, ite_true, sub_zero] at atEnd
    split at atEnd <;> omega

theorem imbalance_mass_of_distinct_contexts [Fintype A] [Fintype I] [DecidableEq A]
    (p : Column A I → ℝ) (s t : Context A I h) (different : ∀ i, s i ≠ t i) :
    imbalanceLaw p (contextDelta s t) = contextMass p s * contextMass p t := by
  classical
  unfold imbalanceLaw
  rw [Finset.sum_eq_single s]
  · rw [Finset.sum_eq_single t]
    · simp
    · intro v _ hne
      by_cases heq : contextDelta s v = contextDelta s t
      · exact (hne (context_pair_unique different heq).2).elim
      · simp [heq]
    · simp
  · intro u _ hne
    apply Finset.sum_eq_zero
    intro v _
    by_cases heq : contextDelta u v = contextDelta s t
    · exact (hne (context_pair_unique different heq).1).elim
    · simp [heq]
  · simp

theorem imbalance_identifies_column [Fintype A] [Fintype I] [DecidableEq A] [Nonempty I]
    (p q : Column A I → ℝ) {h : ℕ}
    (hp : PositiveLaw p) (hq : PositiveLaw q)
    (threeContexts : 3 ≤ Fintype.card (Fin h → A))
    (equal : ∀ d : Imbalance A I h, imbalanceLaw p d = imbalanceLaw q d) : p = q := by
  classical
  have masses (s : Context A I h) : contextMass p s = contextMass q s := by
    have second (i : I) : ∃ b, b ≠ s i :=
      Fintype.exists_ne_of_one_lt_card (by omega) (s i)
    choose t ht using second
    have third (i : I) : ∃ b : Fin h → A, b ≠ s i ∧ b ≠ t i := by
      by_contra! none
      have subset : (Finset.univ : Finset (Fin h → A)) ⊆ {s i, t i} := by
        intro b _
        by_cases eq : b = s i
        · simp [eq]
        · simp [none b eq]
      have leTwo : Fintype.card (Fin h → A) ≤ 2 :=
        (Finset.card_le_card subset).trans Finset.card_le_two
      omega
    choose u hus hut using third
    have product {e f : Context A I h} (hne : ∀ i, e i ≠ f i) :
        contextMass p e * contextMass p f = contextMass q e * contextMass q f := by
      have eq := equal (contextDelta e f)
      rwa [imbalance_mass_of_distinct_contexts _ _ _ hne,
        imbalance_mass_of_distinct_contexts _ _ _ hne] at eq
    have st := product (fun i => (ht i).symm)
    have su := product (fun i => (hus i).symm)
    have tu := product (fun i => (hut i).symm)
    have positive (r : Column A I → ℝ) (hr : PositiveLaw r) (e : Context A I h) :
        0 < contextMass r e := by
      exact Finset.prod_pos fun j _ => hr.1 (fun i => e i j)
    have numerator : contextMass p s ^ 2 * (contextMass p t * contextMass p u) =
        contextMass q s ^ 2 * (contextMass p t * contextMass p u) := by
      calc
        _ = (contextMass p s * contextMass p t) *
            (contextMass p s * contextMass p u) := by ring
        _ = (contextMass q s * contextMass q t) *
            (contextMass q s * contextMass q u) := by rw [st, su]
        _ = _ := by rw [tu]; ring
    have twoNe : (2 : ℕ) ≠ 0 := by decide
    exact (pow_left_inj₀ (positive p hp s).le (positive q hq s).le twoNe).mp
      (mul_right_cancel₀ (mul_pos (positive p hp t) (positive p hp u)).ne' numerator)
  have hh : h ≠ 0 := by
    intro e
    subst h
    simp at threeContexts
  funext x
  have powers := masses (fun i _ => x i)
  simp only [contextMass, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at powers
  exact (pow_left_inj₀ (hp.1 x).le (hq.1 x).le hh).mp powers

end KmerOverlap
