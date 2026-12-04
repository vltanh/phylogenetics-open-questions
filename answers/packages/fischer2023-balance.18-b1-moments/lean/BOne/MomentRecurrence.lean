module
public import BOne.Algebra

public noncomputable section
open scoped BigOperators Classical
namespace BOne

private def momentsOn (M : Model) (L : ℚ) (score : Tree → ℚ) (ts : List Tree) : Moment :=
  total (ts.map fun t => singleton (weight M t) (L * score t))

private def below (h : ℕ) (ts : List Tree) : List Tree :=
  ts.filter fun t => decide (height t ≤ h)

private theorem leaves_pos (t : Tree) : 0 < leaves t := by
  induction t with
  | leaf => decide
  | fork a b ha hb => simp [leaves]; omega

private theorem height_lt_leaves (t : Tree) : height t < leaves t := by
  induction t with
  | leaf => decide
  | fork a b ha hb =>
    have hpa := leaves_pos a
    have hpb := leaves_pos b
    simp [height, leaves]
    omega

theorem leaves_of_tree {m : ℕ} {t : Tree} (ht : t ∈ trees m) : leaves t = m+1 := by
  induction m using Nat.strong_induction_on generalizing t with
  | ind m ih =>
    cases m with
    | zero =>
      have ht' : t = .leaf := by simpa [trees] using ht
      subst t
      rfl
    | succ m =>
      rw [trees] at ht
      obtain ⟨i, _, hit⟩ := List.mem_flatMap.mp ht
      obtain ⟨a, ha, hat⟩ := List.mem_flatMap.mp hit
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hat
      have hI := i.isLt
      have hA := ih i.val (by omega) ha
      have hB := ih (m-i.val) (by omega) hb
      simp [leaves, hA, hB]
      omega

private theorem total_append (a b : List Moment) : total (a ++ b) = plus (total a) (total b) := by
  induction a with
  | nil => ext <;> simp [total, plus]
  | cons u a ih =>
    change plus u (total (a ++ b)) = plus (plus u (total a)) (total b)
    rw [ih]
    ext <;> simp [plus, add_assoc]

private theorem total_flatMap {α : Type*} (a : List α) (f : α → List Moment) :
    total (a.flatMap f) = total (a.map (fun x => total (f x))) := by
  induction a with
  | nil => rfl
  | cons x a ih =>
    rw [List.flatMap_cons, total_append, ih]
    rfl

private theorem total_scale (w : ℚ) (a : List Moment) :
    total (a.map (scale w)) = scale w (total a) := by
  induction a with
  | nil => ext <;> simp [total, scale]
  | cons x a ih =>
    change plus (scale w x) (total (a.map (scale w))) = scale w (plus x (total a))
    rw [ih]
    ext <;> simp [plus, scale, mul_add]

private theorem total_const_sub (t : Tree) (h : ℕ) (hs : height t = h+1) (L : ℚ) :
    L * full t = L * proper t + L / (h+1 : ℕ) := by
  unfold proper toll
  rw [hs, div_eq_mul_inv]
  ring

private theorem momentsOn_cons (M : Model) (L : ℚ) (score : Tree → ℚ) (t : Tree) (ts : List Tree) :
    momentsOn M L score (t::ts) = plus (singleton (weight M t) (L * score t))
      (momentsOn M L score ts) := rfl

private theorem below_cons (h : ℕ) (t : Tree) (ts : List Tree) :
    below h (t::ts) = if height t ≤ h then t :: below h ts else below h ts := by
  by_cases ht : height t ≤ h <;> simp [below, ht]

private theorem plus_assoc (a b c : Moment) : plus (plus a b) c = plus a (plus b c) := by
  ext <;> simp [plus, add_assoc]

private theorem plus_left_comm (a b c : Moment) : plus a (plus b c) = plus b (plus a c) := by
  ext <;> simp [plus, add_left_comm]

private theorem cancel_common (a b c : Moment) : minus (plus a b) (plus a c) = minus b c := by
  ext <;> simp [minus, plus] <;> ring

private theorem minus_plus (a b c : Moment) : minus (plus a b) c = plus a (minus b c) := by
  ext <;> simp [minus, plus] <;> ring

private theorem move_plus (s : ℚ) (a b : Moment) :
    move s (plus a b) = plus (move s a) (move s b) := by
  ext <;> simp [move, plus] <;> ring

private theorem slice_update (M : Model) (L : ℚ) (h : ℕ) (ts : List Tree) :
    momentsOn M L full (below (h+1) ts) =
      plus (momentsOn M L full (below h ts))
        (move (L / (h+1 : ℕ)) (minus (momentsOn M L proper (below (h+1) ts))
          (momentsOn M L proper (below h ts)))) := by
  induction ts with
  | nil => ext <;> simp [momentsOn, below, total, plus, move, minus]
  | cons t ts ih =>
    by_cases hi : height t ≤ h
    · have hj : height t ≤ h+1 := by omega
      simp only [below_cons, hi, hj, if_true, momentsOn_cons, cancel_common]
      rw [plus_assoc, ← ih]
    · by_cases hj : height t ≤ h+1
      · have he : height t = h+1 := by omega
        simp only [below_cons, hi, hj, if_true, if_false, momentsOn_cons, minus_plus, move_plus,
          shift_singleton, ← total_const_sub t h he L, plus_left_comm]
        rw [← ih]
      · simpa [below_cons, hi, hj] using ih

private theorem below_forks (h : ℕ) (as bs : List Tree) :
    below (h+1) (as.flatMap fun a => bs.map (Tree.fork a)) =
      (below h as).flatMap fun a => (below h bs).map (Tree.fork a) := by
  unfold below
  rw [List.filter_flatMap]
  induction as with
  | nil => simp
  | cons a as ih =>
    rw [List.flatMap_cons, List.filter_cons, List.filter_map]
    by_cases ha : height a ≤ h
    · simp only [ha, decide_true, ite_true, List.flatMap_cons, ih]
      simp [Function.comp_def, height_condition, ha]
    · simp only [ha, decide_false, ite_false]
      have he : (bs.filter ((fun t => decide (height t ≤ h+1)) ∘ Tree.fork a)) = [] := by
        simp [Function.comp_def, height_condition, ha]
      simp [he, ih]

private theorem fork_moments (M : Model) (L : ℚ) (as bs : List Tree) (k l : ℕ)
    (ha : ∀ a ∈ as, leaves a = k) (hb : ∀ b ∈ bs, leaves b = l) :
    momentsOn M L proper (as.flatMap fun a => bs.map (Tree.fork a)) =
      scale (mult M (k+l) k) (join (momentsOn M L full as) (momentsOn M L full bs)) := by
  let vals (ts : List Tree) := ts.map fun t => ((weight M t : ℚ), L * full t)
  have ht (ts : List Tree) : tally (vals ts) = momentsOn M L full ts := by
    simp [vals, tally, momentsOn, List.map_map, Function.comp_def]
  have hmap :
      ((as.flatMap fun a => bs.map (Tree.fork a)).map
          fun t => singleton (weight M t) (L * proper t)) =
      ((paired (vals as) (vals bs)).map fun x => scale (mult M (k+l) k) (singleton x.1 x.2)) := by
    simp only [List.map_flatMap, paired, vals, List.flatMap_map, List.map_map]
    apply List.flatMap_congr
    intro a hin
    apply List.map_congr_left
    intro b hbn
    ext <;> simp [Function.comp_def, root_omission, weight, ha a hin, hb b hbn, singleton, scale] <;> ring
  change total _ = _
  rw [hmap]
  have he : ((paired (vals as) (vals bs)).map fun x =>
      scale (mult M (k+l) k) (singleton x.1 x.2)) =
        (((paired (vals as) (vals bs)).map fun x => singleton x.1 x.2).map (scale (mult M (k+l) k))) := by
    simp [List.map_map, Function.comp_def]
  rw [he, total_scale]
  change scale _ (tally (paired (vals as) (vals bs))) = _
  rw [product_lists, ht, ht]

theorem actual_fork (M : Model) (L : ℚ) (m h : ℕ) :
    actual M L proper (m+2) (h+1) =
    total ((List.finRange (m+1)).map fun i =>
      let k := i.val+1
      scale (mult M (m+2) k) (join (actual M L full k h)
        (actual M L full (m+2-k) h))) := by
  change momentsOn M L proper (below (h+1) (trees (m+2-1))) = _
  have hn : m+2-1 = m+1 := by omega
  rw [hn, trees]
  unfold below at *
  rw [List.filter_flatMap]
  unfold momentsOn
  rw [List.map_flatMap, total_flatMap]
  apply congrArg total
  apply List.map_congr_left
  intro i _
  have hi := i.isLt
  change momentsOn M L proper (below (h+1) ((trees i.val).flatMap
      fun a => (trees (m-i.val)).map (Tree.fork a))) = _
  rw [below_forks, fork_moments M L _ _ (i.val+1) (m-i.val+1)]
  · have he : i.val+1+(m-i.val+1) = m+2 := by omega
    have hr : m+1-i.val-1 = m-i.val := by omega
    simp [he, actual, momentsOn, below, hr]
  · intro a ha
    exact leaves_of_tree (List.mem_filter.mp ha).1
  · intro a ha
    exact leaves_of_tree (List.mem_filter.mp ha).1

theorem recurrence_correct (M : Model) (L : ℚ) (n h : ℕ) (hn : 1 ≤ n) :
    row M L h n = (actual M L full n h, actual M L proper n h) := by
  induction h generalizing n with
  | zero =>
    cases n with
    | zero => omega
    | succ n =>
      cases n with
      | zero => simp [row, actual, trees, height, weight, full, proper, toll, total, plus, singleton]
      | succ m =>
        have filt : below 0 (trees (m+1)) = [] := by
          rw [trees]
          unfold below
          simp [List.filter_flatMap, List.filter_map, Function.comp_def, height]
        have hn' : m+2-1 = m+1 := by omega
        change row M L 0 (m+2) = (momentsOn M L full (below 0 (trees (m+2-1))),
          momentsOn M L proper (below 0 (trees (m+2-1))))
        rw [hn', filt]
        simp [row, momentsOn, total, singleton]
  | succ h ih =>
    cases n with
    | zero => omega
    | succ n =>
      cases n with
      | zero => simp [row, ih, actual, trees, height, weight, full, proper, toll, total, plus, singleton]
      | succ m =>
        rw [row, if_neg (by omega : ¬m+2≤1), ih (m+2) (by omega)]
        dsimp only
        have he : (total ((List.finRange (m+2-1)).map fun i =>
           let k := i.val+1
           scale (mult M (m+2) k) (join (row M L h k).1 (row M L h (m+2-k)).1))) =
            actual M L proper (m+2) (h+1) := by
          rw [actual_fork M L m h]
          congr 1
          have hn' : m+2-1 = m+1 := by omega
          simp only [hn']
          apply List.map_congr_left
          intro i _
          have hi := i.isLt
          rw [ih (i.val+1) (by omega), ih (m+2-(i.val+1)) (by omega)]
        rw [he]
        congr 1
        exact (slice_update M L h (trees (m+2-1))).symm

private theorem coordinates (M : Model) (L : ℚ) (f : Tree → ℚ) (ts : List Tree) :
    let r := momentsOn M L f ts
    r.count = (ts.map (fun t => (weight M t : ℚ))).sum ∧
    r.first = L * (ts.map (fun t => (weight M t : ℚ) * f t)).sum ∧
    r.second = L^2 * (ts.map (fun t => (weight M t : ℚ) * (f t)^2)).sum := by
  induction ts with
  | nil => simp [momentsOn, total]
  | cons t ts ih =>
    obtain ⟨hc,hf,hs⟩ := ih
    change (plus (singleton (weight M t) (L * f t)) (momentsOn M L f ts)).count = _ ∧ _ ∧ _
    simp [momentsOn, total, plus, singleton] at hc hf hs ⊢
    rw [hc, hf, hs]
    refine ⟨?_, ?_, ?_⟩ <;> first | trivial | ring

theorem raw_readout (M : Model) (L : ℚ) (n : ℕ) (hn : 0 < n) (hL : 0 < L) :
    let r := (row M L (n-1) n).2
    mean M n = r.first/(L*r.count) ∧
    variance M n = r.second/(L^2*r.count) - (r.first/(L*r.count))^2 := by
  rw [recurrence_correct M L n (n-1) hn]
  have hfilter : below (n-1) (trees (n-1)) = trees (n-1) := by
    apply List.filter_eq_self.mpr
    intro t ht
    have hh := height_lt_leaves t
    have hl := leaves_of_tree ht
    exact decide_eq_true (show height t ≤ n-1 by omega)
  have hactual : actual M L proper n (n-1) = momentsOn M L proper (trees (n-1)) := by
    change momentsOn M L proper (below (n-1) (trees (n-1))) = _
    rw [hfilter]
  rw [hactual]
  dsimp only
  obtain ⟨hc,hf,hs⟩ := coordinates M L proper (trees (n-1))
  rw [hc,hf,hs]
  have h₁ : mean M n = L * ((trees (n-1)).map (fun t => weight M t * proper t)).sum /
      (L * mass M n) := by
    unfold mean avg
    rw [mul_div_mul_left _ _ hL.ne']
  constructor
  · exact h₁
  · unfold variance
    rw [h₁, mul_div_mul_left _ _ (pow_ne_zero 2 hL.ne')]
    rfl

theorem cubic_visits (N : ℕ) : numberOfSplits N ≤ N^3 := by
  unfold numberOfSplits
  calc
    _ ≤ ∑ _n ∈ Finset.Icc 2 N, N^2 := by
      apply Finset.sum_le_sum
      intro n hn
      exact Nat.pow_le_pow_left (by have := (Finset.mem_Icc.mp hn).2; omega) 2
    _ = (N+1-2)*N^2 := by simp [Nat.card_Icc, nsmul_eq_mul]
    _ ≤ N*N^2 := Nat.mul_le_mul_right _ (by omega)
    _ = N^3 := by ring

theorem six_moments :
    (mean .yule 6, variance .yule 6) = (257/90,2257/16200) ∧
    (mean .pda 6, variance .pda 6) = (109/42,80/441) := by
  decide +kernel

theorem actual_all (M : Model) (L : ℚ) (f : Tree → ℚ) (n h : ℕ) (hh : n-1 ≤ h) :
    (actual M L f n h).count = mass M n ∧
    (actual M L f n h).first =
      L * ((trees (n-1)).map (fun t => (weight M t : ℚ) * f t)).sum ∧
    (actual M L f n h).second =
      L^2 * ((trees (n-1)).map (fun t => (weight M t : ℚ) * (f t)^2)).sum := by
  have hfilter : below h (trees (n-1)) = trees (n-1) := by
    apply List.filter_eq_self.mpr
    intro t ht
    have hl := leaves_of_tree ht
    have hb := height_lt_leaves t
    exact decide_eq_true (show height t ≤ h by omega)
  have he : actual M L f n h = momentsOn M L f (trees (n-1)) := by
    change momentsOn M L f (below h (trees (n-1))) = _
    rw [hfilter]
  rw [he]
  exact coordinates M L f (trees (n-1))

end BOne
