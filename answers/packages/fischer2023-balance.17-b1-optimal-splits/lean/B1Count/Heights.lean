module
public import B1Count.Binary
public import B1Count.Splits

@[expose] public noncomputable section
namespace B1Count

def Tree.height (t : Tree) : ℕ :=
  Tree.rec 0 (fun _ _ a b => max a b+1) t

@[simp] theorem Tree.height_fork (a b : Tree) :
    (a.fork b).height = max a.height b.height+1 := rfl

def Tree.tailCount (t : Tree) (k : ℕ) : ℕ :=
  Tree.rec 0 (fun l r a b => a+b+if k≤(l.fork r).height then 1 else 0) t

theorem Tree.tailCount_fork (l r : Tree) (k : ℕ) :
    (l.fork r).tailCount k = l.tailCount k+r.tailCount k+
      (if k≤(l.fork r).height then 1 else 0) := rfl

private theorem height_le_iff (s d : ℕ) : height s≤d ↔ s≤2^d := by
  unfold height
  by_cases hs : s≤1
  · simp only [ite_eq_left hs,zero_le,true_iff]
    have hp : 0 < (2^d : ℕ) := by positivity
    omega
  · rw [ite_eq_right hs]
    have h := Nat.log_lt_iff_lt_pow (by decide : 1 < (2:ℕ))
      (x := d) (y := s-1) (by omega)
    omega

private theorem parent_height {a b d : ℕ} (ha : 0<a) (hb : 0<b)
    (hor : ((a-1) ||| (b-1))=2^d-1) : max (height a) (height b) = d := by
  have aa := Nat.left_le_or (n := a-1) (m := b-1)
  have bb := Nat.right_le_or (n := a-1) (m := b-1)
  rw [hor] at aa bb
  have hp : 0 < (2^d : ℕ) := by positivity
  have hA := (height_le_iff a d).mpr (by omega)
  have hB := (height_le_iff b d).mpr (by omega)
  refine le_antisymm (max_le hA hB) ?_
  by_contra! h
  cases d with
  | zero => omega
  | succ d =>
    have h₁ : a≤2^d := (height_le_iff a d).mp (by
      have hh := le_max_left (height a) (height b)
      omega)
    have h₂ : b≤2^d := (height_le_iff b d).mp (by
      have hh := le_max_right (height a) (height b)
      omega)
    have hh := Nat.or_lt_two_pow (n := d) (by omega : a-1<2^d)
      (by omega : b-1<2^d)
    rw [hor,pow_succ] at hh
    have hp' : 0 < (2^d : ℕ) := by positivity
    omega

private theorem root_bits {a b : ℕ} (ha : 0<a) (hb : 0<b)
    (hroot : min a b ∈ splits (a+b)) :
    ((a-1) ||| (b-1)) = 2^(h (a+b))-1 := by
  have hs := (Finset.mem_filter.mp hroot).2
  have he : a+b-min a b = max a b := by omega
  rw [he] at hs
  have ho := hs.2.2.2.1
  rcases le_total a b with h | h
  · simpa [min_eq_left h,max_eq_right h] using ho
  · simpa [min_eq_right h,max_eq_left h,Nat.lor_comm (b-1) (a-1)] using ho

private theorem div_split_le (a b q : ℕ) (hq : 0<q) :
    a/q+b/q≤(a+b+1)/q := by
  apply (Nat.le_div_iff_mul_le hq).mpr
  rw [Nat.add_mul]
  have ha := Nat.div_mul_le_self a q
  have hb := Nat.div_mul_le_self b q
  omega

theorem grammar_profile (t : Tree) (ht : grammar t) :
    t.height=height t.size ∧ ∀ k, 1≤k → t.tailCount k = tail t.size k := by
  induction t with
  | leaf => exact ⟨rfl, fun _ _ => by simp [Tree.tailCount,Tree.size,tail]⟩
  | fork l r il ir =>
    obtain ⟨hroot,hl,hr⟩ := ht
    obtain ⟨hL,pL⟩ := il hl
    obtain ⟨hR,pR⟩ := ir hr
    have ha := l.size_pos
    have hb := r.size_pos
    have hor := root_bits ha hb hroot
    let d := h (l.size+r.size)
    have hm := parent_height ha hb hor
    have hn : ¬l.size+r.size≤1 := by omega
    have hh : (Tree.fork l r).height=d+1 := by
      rw [Tree.height_fork,hL,hR,hm]
    have hp : 0 < (2^d : ℕ) := by positivity
    have hpowA : l.size-1 < 2^d := by
      have he := Nat.left_le_or (n := l.size-1) (m := r.size-1)
      rw [hor] at he
      change _ ≤ 2^d-1 at he
      omega
    have hpowB : r.size-1 < 2^d := by
      have he := Nat.right_le_or (n := l.size-1) (m := r.size-1)
      rw [hor] at he
      change _ ≤ 2^d-1 at he
      omega
    constructor
    · change (Tree.fork l r).height = B1Count.height (l.size+r.size)
      rw [B1Count.height,ite_eq_right hn]
      exact hh
    intro k hk
    have hcarry := (full_carry_pattern hpowA hpowB).mpr hor (k-1)
    have hn' : l.size-1+(r.size-1)+1 = l.size+r.size-1 := by omega
    have hle := div_split_le (l.size-1) (r.size-1) (2^(k-1)) (by positivity)
    rw [hn'] at hle
    rw [carry,hn'] at hcarry
    have hindicator : (if k-1≤d then 1 else 0) = (if k≤d+1 then 1 else 0) := by
      congr 1
      exact propext (by omega)
    rw [hindicator] at hcarry
    rw [Tree.tailCount_fork,pL _ hk,pR _ hk,hh,Tree.size]
    unfold tail
    omega

theorem grammar_exists (n : ℕ) (hn : 1≤n) : ∃ t : Tree, t.size=n ∧ grammar t := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h₁ : n=1
    · subst n
      exact ⟨.leaf,rfl,trivial⟩
    · have hn2 : 2≤n := by omega
      have hp : 0<(splits n).card := by
        rw [split_count n hn2]
        positivity
      obtain ⟨i,hi⟩ := Finset.card_pos.mp hp
      have hr := Finset.mem_Icc.mp (Finset.mem_filter.mp hi).1
      obtain ⟨l,hl,hgl⟩ := ih i (by omega) hr.1
      obtain ⟨r,hr',hgr⟩ := ih (n-i) (by omega) (by omega)
      have ht : l.size+r.size=n := by rw [hl,hr']; omega
      refine ⟨.fork l r,ht,?_⟩
      change min l.size r.size ∈ splits (l.size+r.size) ∧ _
      rw [ht,hl,hr',min_eq_left (by omega : i≤n-i)]
      exact ⟨hi,hgl,hgr⟩

def Tree.internalHeights (t : Tree) : List ℕ :=
  Tree.rec [] (fun l r a b => a++b++[(l.fork r).height]) t

def Tree.score (t : Tree) : ℚ :=
  (t.internalHeights.map (fun k : ℕ => (1:ℚ)/(k:ℚ))).sum-(1:ℚ)/t.height

theorem Tree.internalHeights_fork (l r : Tree) :
    (l.fork r).internalHeights = l.internalHeights++r.internalHeights++[(l.fork r).height] := rfl

private theorem heights_range {t : Tree} {v : ℕ} (hv : v ∈ t.internalHeights) :
    v ∈ Finset.Icc 1 t.height := by
  induction t with
  | leaf => simp [Tree.internalHeights] at hv
  | fork l r il ir =>
    simp only [Tree.internalHeights_fork,List.mem_append,List.mem_singleton] at hv
    rw [Finset.mem_Icc]
    rcases hv with (hv | hv) | rfl
    · obtain ⟨h₁,h₂⟩ := Finset.mem_Icc.mp (il hv)
      exact ⟨h₁,h₂.trans ((le_max_left _ _).trans (Nat.le_succ _))⟩
    · obtain ⟨h₁,h₂⟩ := Finset.mem_Icc.mp (ir hv)
      exact ⟨h₁,h₂.trans ((le_max_right _ _).trans (Nat.le_succ _))⟩
    · exact ⟨by simp [Tree.height],le_rfl⟩

private theorem tail_count_list (t : Tree) (k : ℕ) :
    t.tailCount k = t.internalHeights.countP (fun v => decide (k≤v)) := by
  induction t with
  | leaf => rfl
  | fork l r il ir =>
    simp only [Tree.tailCount_fork,Tree.internalHeights_fork,il,ir,List.countP_append,    List.countP_cons,List.countP_nil,decide_eq_true_eq,Nat.zero_add,Nat.add_assoc]

private theorem tail_drop_list (l : List ℕ) (k : ℕ) :
    l.countP (fun v => decide (k≤v)) =
      l.count k+l.countP (fun v => decide (k+1≤v)) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.countP_cons,List.count_cons,decide_eq_true_eq]
    rcases lt_trichotomy a k with h | h | h
    · simp [not_le_of_gt h,h.le,ne_of_lt h,ih]
    · subst a
      simp [ih]
      omega
    · simp [h.le,(by omega : k+1≤a),ne_of_gt h,ih]
      omega

private theorem tail_drop (t : Tree) (k : ℕ) :
    t.tailCount k - t.tailCount (k+1) = t.internalHeights.count k := by
  rw [tail_count_list,tail_count_list,tail_drop_list,Nat.add_sub_cancel]

/-- Each grammar tree attains the value given by the published height formula. -/
theorem grammar_value (t : Tree) (ht : grammar t) : t.score = maximum t.size := by
  obtain ⟨hh,hprofile⟩ := grammar_profile t ht
  unfold Tree.score maximum
  rw [← hh]
  congr 1
  calc
    _ = ∑ k ∈ t.internalHeights.toFinset, (t.internalHeights.count k : ℚ)/k := by
      simpa only [nsmul_eq_mul,div_eq_mul_inv,one_mul] using
        (Finset.sum_list_map_count t.internalHeights (fun k : ℕ => (1:ℚ)/(k:ℚ)))
    _ = ∑ k ∈ Finset.Icc 1 t.height, (t.internalHeights.count k : ℚ)/k := by
      apply Finset.sum_subset
      · intro k hk
        exact heights_range (List.mem_toFinset.mp hk)
      · intro k _ hk
        have hz : t.internalHeights.count k=0 := List.count_eq_zero_of_not_mem
          (fun h => hk (List.mem_toFinset.mpr h))
        simp [hz]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro k hk
      have he := (Finset.mem_Icc.mp hk).1
      rw [← tail_drop t k,hprofile k he,hprofile (k+1) (by omega)]

end B1Count
