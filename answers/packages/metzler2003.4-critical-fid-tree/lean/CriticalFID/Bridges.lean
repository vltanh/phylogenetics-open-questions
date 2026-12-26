module

public import CriticalFID.Transitions

@[expose] public section

namespace CriticalFIDChallenge

open CriticalFID State

private def turnWord (w : List State) : List State :=
  w.reverse.map flipState

private theorem turnWord_involutive : Function.Involutive turnWord := by
  intro w
  simp [turnWord, ← List.map_reverse, List.map_map, flipState_involutive]

private theorem consumed_sum (w : List State) :
    consumed w = ((w.map (fun s => (emissions s).1)).sum, (w.map (fun s => (emissions s).2)).sum) := by
  have hf (q : List State) (p : ℕ × ℕ) :
      q.foldl (fun old s => (old.1 + (emissions s).1, old.2 + (emissions s).2)) p =
        (p.1 + (q.map (fun s => (emissions s).1)).sum, p.2 + (q.map (fun s => (emissions s).2)).sum) := by
    induction q generalizing p with
    | nil => simp
    | cons s q ih => simp [List.foldl_cons, ih, Nat.add_assoc]
  simpa [consumed] using hf w (0, 0)

private theorem consumed_turnWord (w : List State) : consumed (turnWord w) = (consumed w).swap := by
  have h₁ : (fun s => (emissions s).1) ∘ flipState = (fun s => (emissions s).2) := by
    funext s
    cases s <;> rfl
  have h₂ : (fun s => (emissions s).2) ∘ flipState = (fun s => (emissions s).1) := by
    funext s
    cases s <;> rfl
  simp [turnWord, consumed_sum, List.map_map, h₁, h₂, List.map_reverse, Prod.swap]

private theorem word_mem (alphabet : List State) (n : ℕ) (w : List State) :
    w ∈ wordsOver alphabet n ↔ w.length = n ∧ ∀ a ∈ w, a ∈ alphabet := by
  induction n generalizing w with
  | zero => cases w <;> simp [wordsOver]
  | succ n ih =>
    cases w with
    | nil => simp [wordsOver, List.mem_flatMap]
    | cons a w =>
      constructor
      · intro h
        obtain ⟨b, hb, h⟩ := List.mem_flatMap.mp h
        obtain ⟨v, hv, he⟩ := List.mem_map.mp h
        have he' := List.cons.inj he
        rcases he' with ⟨rfl, rfl⟩
        obtain ⟨hlen, hmem⟩ := (ih _).1 hv
        exact ⟨by simp [hlen], fun d hd =>
          (List.mem_cons.mp hd).elim (fun h => h.symm ▸ hb) (hmem d)⟩
      · rintro ⟨hlen, hmem⟩
        have hlen' : w.length = n := Nat.succ.inj hlen
        exact List.mem_flatMap.mpr ⟨a, hmem a List.mem_cons_self,
          List.mem_map.mpr ⟨w, (ih _).2 ⟨hlen', fun d hd =>
            hmem d (List.mem_cons_of_mem _ hd)⟩, rfl⟩⟩

private theorem words_nodup {alphabet : List State} (ha : alphabet.Nodup) (n : ℕ) :
    (wordsOver alphabet n).Nodup := by
  induction n with
  | zero => simp [wordsOver]
  | succ n ih =>
    simp only [wordsOver, List.nodup_flatMap]
    refine ⟨fun _ _ => ih.map (fun _ _ h => (List.cons.inj h).2), ?_⟩
    apply ha.imp
    intro a b hne w hwa hwb
    obtain ⟨u, _, hu⟩ := List.mem_map.mp hwa
    obtain ⟨v, _, hv⟩ := List.mem_map.mp hwb
    exact hne (List.cons.inj (hu.trans hv.symm)).1

private theorem turnWord_mem {alphabet : List State} (hflip : ∀ s, flipState s ∈ alphabet ↔ s ∈ alphabet)
    (w : List State) : (∀ s ∈ turnWord w, s ∈ alphabet) ↔ (∀ s ∈ w, s ∈ alphabet) := by
  constructor
  · intro h s hs
    exact (hflip s).1 (h _ (List.mem_map.mpr ⟨s, List.mem_reverse.mpr hs, rfl⟩))
  · intro h s hs
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hs
    exact (hflip a).2 (h _ (List.mem_reverse.mp ha))

private theorem turnWord_perm (paths : List (List State)) (hn : paths.Nodup)
    (h : ∀ w, turnWord w ∈ paths ↔ w ∈ paths) : (paths.map turnWord).Perm paths := by
  apply (List.perm_ext_iff_of_nodup (hn.map turnWord_involutive.injective) hn).2
  intro w
  constructor
  · intro hw
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hw
    exact (h v).2 hv
  · intro hw
    exact List.mem_map.mpr ⟨turnWord w, (h w).2 hw, turnWord_involutive w⟩

private theorem summed_weights_reverse (x γ : ℝ) (hx : 0 < x) (hγ : 1 ≤ γ)
    (paths : List (List State)) (hn : paths.Nodup)
    (h : ∀ w, turnWord w ∈ paths ↔ w ∈ paths) (a b : ℕ) :
    ((paths.filter fun w => decide (consumed w = (a, b))).map (pathWeight x γ)).sum =
      ((paths.filter fun w => decide (consumed w = (b, a))).map (pathWeight x γ)).sum := by
  have hp := ((turnWord_perm paths hn h).filter (fun w => decide (consumed w = (a, b)))).map (pathWeight x γ)
  have he := hp.sum_eq
  have hc (w : List State) : consumed (turnWord w) = (a, b) ↔ consumed w = (b, a) := by
    rw [consumed_turnWord]
    exact Prod.swap_inj (q := (b, a))
  have hw (w : List State) : pathWeight x γ (turnWord w) = pathWeight x γ w :=
    (flanked_path_reversal x γ hx hγ w).symm
  have hpick : (fun w => decide (consumed w = (a, b))) ∘ turnWord =
      (fun w => decide (consumed w = (b, a))) := by
    funext w
    simp only [Function.comp_apply, hc]
  have hmass : pathWeight x γ ∘ turnWord = pathWeight x γ := funext hw
  simpa only [List.filter_map, List.map_map, hpick, hmass] using he.symm

/-- Summing gap paths between homologous flanks is symmetric in the row lengths. -/
theorem gap_weight_reversal (x γ : ℝ) (hx : 0 < x) (hγ : 1 ≤ γ) (a b : ℕ) :
    gapWeight x γ a b = gapWeight x γ b a := by
  unfold gapWeight
  rw [Nat.add_comm b a]
  refine summed_weights_reverse x γ hx hγ (wordsOver [deletion, insertion] (a + b))
    (words_nodup (by decide) _) (fun w => ?_) a b
  simp only [word_mem, turnWord, List.length_map, List.length_reverse]
  exact and_congr_right (fun _ => turnWord_mem (fun s => by cases s <;> decide) w)

private def allPaths (maxLength : ℕ) : List (List State) :=
  (List.range (maxLength + 1)).flatMap (wordsOver [matchColumn, deletion, insertion])

private theorem mem_allPaths (w : List State) (maxLength : ℕ) :
    w ∈ allPaths maxLength ↔ w.length ≤ maxLength := by
  have ha (s : State) : s ∈ [matchColumn, deletion, insertion] := by cases s <;> decide
  simp only [allPaths, List.mem_flatMap, List.mem_range, word_mem, ha, implies_true, and_true]
  constructor
  · rintro ⟨n, hn, he⟩
    omega
  · intro h
    exact ⟨w.length, Nat.lt_succ_of_le h, rfl⟩

private theorem allPaths_nodup (maxLength : ℕ) : (allPaths maxLength).Nodup := by
  simp only [allPaths, List.nodup_flatMap]
  refine ⟨fun n _ => words_nodup (by decide) n, ?_⟩
  apply (List.nodup_range (n := maxLength + 1)).imp
  intro a b hne w ha hb
  exact hne (((word_mem _ _ _).1 ha).1.symm.trans ((word_mem _ _ _).1 hb).1)

private theorem gap_sizes_transpose (h : Matching) (n m : ℕ) :
    gapSizes (transpose h) m n = (gapSizes h n m).map Prod.swap := by
  let step (p : (ℕ × ℕ) × (ℕ × ℕ)) :=
    (p.2.1 - p.1.1 - 1, p.2.2 - p.1.2 - 1)
  have hm (a b : List (ℕ × ℕ)) :
      ((a.map Prod.swap).zip (b.map Prod.swap)).map step = ((a.zip b).map step).map Prod.swap := by
    induction a generalizing b with
    | nil => rfl
    | cons p ps ih =>
      cases b with
      | nil => rfl
      | cons q qs =>
        simp only [List.map_cons, List.zip_cons_cons, ih]
        rfl
  let labels := (0, 0) :: (h ++ [(n + 1, m + 1)])
  have hlabels : labels.map Prod.swap = (0, 0) :: (transpose h ++ [(m + 1, n + 1)]) := by
    simp [labels, transpose, Prod.swap]
  have hd : (labels.map Prod.swap).drop 1 = (labels.drop 1).map Prod.swap := rfl
  unfold gapSizes
  rw [← hlabels]
  change (((labels.map Prod.swap).zip ((labels.map Prod.swap).drop 1)).map step) =
    ((labels.zip (labels.drop 1)).map step).map Prod.swap
  rw [hd]
  exact hm labels (labels.drop 1)

/-- Swapping rows preserves the weight of a given increasing matching. -/
theorem homology_weight_reversal (x γ : ℝ) (hx : 0 < x) (hγ : 1 ≤ γ)
    (h : Matching) (n m : ℕ) :
    homologyWeight x γ h n m = homologyWeight x γ (transpose h) m n := by
  unfold homologyWeight
  rw [gap_sizes_transpose, List.map_map]
  have hfun : ((fun p : ℕ × ℕ => gapWeight x γ p.1 p.2) ∘ Prod.swap) =
      (fun p : ℕ × ℕ => gapWeight x γ p.1 p.2) := by
    funext p
    exact gap_weight_reversal x γ hx hγ p.2 p.1
  rw [hfun]

/-- The finite fixed-length normalizer is strictly positive and symmetric. -/
theorem normalizer_reversal (x γ : ℝ) (hx : 0 < x) (hγ : 1 ≤ γ) (n m : ℕ) :
    0 < normalizer x γ n m ∧ normalizer x γ n m = normalizer x γ m n := by
  constructor
  · unfold normalizer
    apply List.sum_pos
    · intro weight hw
      obtain ⟨w, _, rfl⟩ := List.mem_map.mp hw
      exact pathWeight_positive x γ hx hγ w
    · let w := List.replicate n deletion ++ List.replicate m insertion
      have hw : w ∈ allPaths (n + m) := (mem_allPaths _ _).2 (by simp [w])
      have hc : consumed w = (n, m) := by
        simp [w, consumed_sum, emissions, List.sum_append, List.sum_replicate]
      have hf : w ∈ (allPaths (n + m)).filter (fun w => decide (consumed w = (n, m))) :=
        List.mem_filter.mpr ⟨hw, by simp [hc]⟩
      intro he
      have hm := List.mem_map_of_mem (f := pathWeight x γ) hf
      change ((allPaths (n + m)).filter _ |>.map _ ) = [] at he
      rw [he] at hm
      cases hm
  · change ((allPaths (n + m)).filter _ |>.map _).sum = ((allPaths (m + n)).filter _ |>.map _).sum
    rw [Nat.add_comm m n]
    refine summed_weights_reverse x γ hx hγ (allPaths (n + m)) (allPaths_nodup _) ?_ n m
    intro w
    simp [mem_allPaths, turnWord]

/-- Dividing flanked path weights by the fixed-length normalizer gives total mass one. -/
theorem fixed_length_path_mass (x γ : ℝ) (hx : 0 < x) (hγ : 1 ≤ γ) (n m : ℕ) :
    let paths := (List.range (n + m + 1)).flatMap
      (wordsOver [matchColumn, deletion, insertion])
    ((paths.filter fun w => decide (consumed w = (n, m))).map
      (fun w => pathWeight x γ w / normalizer x γ n m)).sum = 1 := by
  dsimp only
  have divide_sum (l : List (List State)) (z : ℝ) :
      (l.map (fun w => pathWeight x γ w / z)).sum = (l.map (pathWeight x γ)).sum / z := by
    induction l with
    | nil => simp
    | cons w rest ih => simp only [List.map_cons, List.sum_cons, ih, add_div]
  rw [divide_sum]
  change normalizer x γ n m / normalizer x γ n m = 1
  exact div_self (normalizer_reversal x γ hx hγ n m).1.ne'

end CriticalFIDChallenge
