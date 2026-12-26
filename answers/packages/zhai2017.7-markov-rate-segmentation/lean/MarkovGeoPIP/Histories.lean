import MarkovGeoPIP.Model

namespace MarkovGeoPIP

open scoped BigOperators

theorem traceBlocks_length {C : Type*} {n : ℕ} (x : State C n) (xs : List (State C n)) :
    (traceBlocks x xs).length = xs.length + 1 := by
  induction xs generalizing x with
  | nil => rfl
  | cons y ys ih => simp [traceBlocks, ih]

theorem traceBlocks_head_category {C : Type*} {n : ℕ}
    (x : State C n) (xs : List (State C n)) :
    ((traceBlocks x xs).map Prod.fst).head? = some x.2 := by
  cases xs <;> rfl

theorem traceBlocks_sum {C : Type*} {n : ℕ} (x : State C n) (xs : List (State C n))
    (hx : validTrace x xs) :
    ((traceBlocks x xs).map Prod.snd).sum = n - x.1.val := by
  induction xs generalizing x with
  | nil => simp [traceBlocks]
  | cons y ys ih =>
      have hxy : x.1.val ≤ y.1.val := hx.1
      have hy : y.1.val ≤ n := by omega
      simp only [traceBlocks, List.map_cons, List.sum_cons]
      rw [ih y hx.2]
      omega

theorem invalid_trace_weight_zero {C : Type*} [Fintype C] {n : ℕ}
    (M : Model C n) (x : State C n) (xs : List (State C n))
    (hx : ¬ validTrace x xs) : listValue M.kernel M.terminal x xs = 0 := by
  induction xs generalizing x with
  | nil => exact False.elim (hx trivial)
  | cons y ys ih =>
      by_cases hxy : x.1 ≤ y.1
      · have htail : ¬ validTrace y ys := fun h => hx ⟨hxy, h⟩
        simp [listValue, ih y htail]
      · have hyx : y.1 < x.1 := lt_of_not_ge hxy
        simp [listValue, Model.kernel, M.block_lower _ _ _ hyx]

theorem endpointBlock_eq {C : Type*} [Fintype C] {n : ℕ}
    (M : Model C n) (a : C) (i j : Position n) (hij : i ≤ j) :
    endpointBlock M a i.val (j.val - i.val) = M.block a i j := by
  have hi : i.val ≤ n := by omega
  have hj : j.val ≤ n := by omega
  have hsum : i.val + (j.val - i.val) = j.val := Nat.add_sub_of_le hij
  simp [endpointBlock, hi, hsum, hj]

theorem rawWeight_trace {C : Type*} [Fintype C] {n : ℕ}
    (M : Model C n) (x : State C n) (xs : List (State C n))
    (hx : validTrace x xs) :
    rawWeight M.rho M.transition (endpointBlock M) x.1.val (traceBlocks x xs) =
      listValue M.kernel M.terminal x xs := by
  induction xs generalizing x with
  | nil =>
      simpa [traceBlocks, rawWeight, listValue, Model.terminal] using
        congrArg (fun z => M.rho * z)
          (endpointBlock_eq M x.2 x.1 (Fin.last n) (Fin.le_last _))
  | cons y ys ih =>
      have hsum : x.1.val + (y.1.val - x.1.val) = y.1.val := Nat.add_sub_of_le hx.1
      have ht := ih y hx.2
      have hb := endpointBlock_eq M x.2 x.1 y.1 hx.1
      cases ys with
      | nil =>
          simp only [traceBlocks, rawWeight, listValue] at ht ⊢
          rw [hsum, hb, ht]
          rfl
      | cons z zs =>
          simp only [traceBlocks, rawWeight, listValue] at ht ⊢
          rw [hsum, hb, ht]
          rfl

theorem traceBlocks_injective {C : Type*} {n : ℕ} (x : State C n)
    (xs ys : List (State C n)) (hx : validTrace x xs) (hy : validTrace x ys)
    (heq : traceBlocks x xs = traceBlocks x ys) : xs = ys := by
  induction xs generalizing x ys with
  | nil =>
      have hl := congrArg List.length heq
      simp only [traceBlocks_length, List.length_nil] at hl
      exact (List.length_eq_zero_iff.mp (by omega)).symm
  | cons y xs ih =>
      cases ys with
      | nil =>
          have hl := congrArg List.length heq
          simp only [traceBlocks_length, List.length_cons, List.length_nil] at hl
          omega
      | cons z ys =>
          have hp := List.cons.inj heq
          have hlen := congrArg Prod.snd hp.1
          have hc := congrArg (fun l : List (C × ℕ) => (l.map Prod.fst).head?) hp.2
          rw [traceBlocks_head_category, traceBlocks_head_category] at hc
          have hcat : y.2 = z.2 := Option.some.inj hc
          have hpos : y.1.val = z.1.val := by
            have hxy : x.1.val ≤ y.1.val := hx.1
            have hxz : x.1.val ≤ z.1.val := hy.1
            dsimp at hlen
            omega
          have hyz : y = z := Prod.ext (Fin.ext hpos) hcat
          subst z
          exact congrArg (List.cons y) (ih y ys hx.2 hy.2 hp.2)

theorem raw_history_has_trace {C : Type*} {n : ℕ} (x : State C n)
    (blocks : List (C × ℕ)) (hne : blocks ≠ [])
    (hhead : (blocks.map Prod.fst).head? = some x.2)
    (hsum : (blocks.map Prod.snd).sum = n - x.1.val) :
    ∃ xs : List (State C n), validTrace x xs ∧ traceBlocks x xs = blocks := by
  induction blocks generalizing x with
  | nil => exact False.elim (hne rfl)
  | cons block tail ih =>
      rcases block with ⟨a, h⟩
      have ha : a = x.2 := Option.some.inj hhead
      subst a
      cases tail with
      | nil =>
          have hh : h = n - x.1.val := by simpa using hsum
          exact ⟨[], trivial, by simp [traceBlocks, hh]⟩
      | cons next rest =>
          have hi : x.1.val ≤ n := Nat.lt_succ_iff.mp x.1.isLt
          change h + ((next :: rest).map Prod.snd).sum = n - x.1.val at hsum
          have hlen : x.1.val + h ≤ n := by omega
          let y : State C n := (⟨x.1.val + h, by omega⟩, next.1)
          have ht : ((next :: rest).map Prod.snd).sum = n - y.1.val := by
            change ((next :: rest).map Prod.snd).sum = n - (x.1.val + h)
            omega
          obtain ⟨ys, hvalid, hblocks⟩ := ih y (by simp) (by rfl) ht
          have hxy : x.1 ≤ y.1 := by
            change x.1.val ≤ x.1.val + h
            exact Nat.le_add_right _ _
          refine ⟨y :: ys, ⟨hxy, hvalid⟩, ?_⟩
          simp only [traceBlocks, hblocks]
          have hdiff : y.1.val - x.1.val = h := by
            change x.1.val + h - x.1.val = h
            omega
          rw [hdiff]

theorem raw_history_word_coordinates {C : Type*} {n : ℕ} (x : State C n)
    (blocks : List (C × ℕ)) (hne : blocks ≠ [])
    (hhead : (blocks.map Prod.fst).head? = some x.2)
    (hsum : (blocks.map Prod.snd).sum = n - x.1.val) :
    ∃ r : ℕ, ∃ w : Words (State C n) r,
      validTrace x (wordList r w) ∧ traceBlocks x (wordList r w) = blocks ∧
      r + 1 = blocks.length := by
  obtain ⟨xs, hv, hb⟩ := raw_history_has_trace x blocks hne hhead hsum
  obtain ⟨w, hw⟩ := wordList_surjective xs
  refine ⟨xs.length, w, ?_, ?_, ?_⟩
  · simpa [hw] using hv
  · simpa [hw] using hb
  · rw [← hb, traceBlocks_length]

end MarkovGeoPIP
