module
public import SiteConsistency.Defs
public noncomputable section
namespace SiteConsistency

theorem tail_order {α : Type} {a b : Arm α} (h : Tail a b) :
    ∃ x y : List α, a.down = x ++ b.down ∧ a.up = b.up ++ y := by
  induction h with
  | here a => exact ⟨[], [], by simp, by simp⟩
  | later t h ih =>
    obtain ⟨x,y,hx,hy⟩ := ih
    exact ⟨t.order ++ x, y ++ t.order, by simp [Arm.down, hx, List.append_assoc],
      by simp [Arm.up, hy, List.append_assoc]⟩

private theorem extend {α : Type} {s t : List α} (l r : List α)
    (h : contiguous s t) : contiguous s (l ++ t ++ r) := by
  obtain ⟨x,y,rfl⟩ := h
  exact ⟨l ++ x, y ++ r, by simp [List.append_assoc]⟩

mutual
  theorem gain_interval {α : Type} {n : Net α} {s : List α} (h : Gain n s) :
      contiguous s n.order := by
    cases h with
    | empty n => exact ⟨[], n.order, by simp⟩
    | full n => exact ⟨[], [], by simp⟩
    | left r g => simpa [Net.order] using extend [] r.order (gain_interval g)
    | right l g => simpa [Net.order] using extend l.order [] (gain_interval g)
    | bottom l r g => exact extend l.down r.up (gain_interval g)
    | inLeft r b g =>
      simpa [Net.order, List.append_assoc] using extend [] (b.order ++ r.up) (arm_interval g).1
    | inRight l b g =>
      simpa [Net.order, List.append_assoc] using extend (l.down ++ b.order) [] (arm_interval g).2
    | leftTail r b keep ht =>
      obtain ⟨x,y,hx,hy⟩ := tail_order ht
      cases keep
      · exact ⟨x, b.order ++ r.up, by simp [Net.order, hx, List.append_assoc]⟩
      · exact ⟨x, r.up, by simp [Net.order, hx, List.append_assoc]⟩
    | rightTail l b keep ht =>
      obtain ⟨x,y,hx,hy⟩ := tail_order ht
      cases keep
      · exact ⟨l.down ++ b.order, y, by simp [Net.order, hy, List.append_assoc]⟩
      · exact ⟨l.down, y, by simp [Net.order, hy, List.append_assoc]⟩
  theorem arm_interval {α : Type} {a : Arm α} {s : List α} (h : ArmGain a s) :
      contiguous s a.down ∧ contiguous s a.up := by
    cases h with
    | front a g =>
      exact ⟨by simpa [Arm.down] using extend [] a.down (gain_interval g),
        by simpa [Arm.up] using extend a.up [] (gain_interval g)⟩
    | later t g =>
      exact ⟨by simpa [Arm.down] using extend t.order [] (arm_interval g).1,
        by simpa [Arm.up] using extend [] t.order (arm_interval g).2⟩
end

theorem conflict_iff {α : Type} (A B : Set α) :
    (¬(Disjoint A B ∨ A ⊆ B ∨ B ⊆ A)) ↔
      (∃ x, x ∈ A ∧ x ∈ B) ∧ (∃ y, y ∈ A ∧ y ∉ B) ∧ (∃ z, z ∈ B ∧ z ∉ A) := by
  classical
  simp only [Set.disjoint_left, Set.subset_def]
  push_neg
  aesop

theorem endpoint_order (E : Finset ℕ) (r : ↥E → ℕ) (hr : StrictMono r)
    (a b c d : ↥E) : compat (r a,r b) (r c,r d) ↔ compat (a.val,b.val) (c.val,d.val) := by
  simp [compat, hr.lt_iff_lt, hr.le_iff_le]

/-- A compatible proper interval other than the longest one anchored at a lies
inside that longest interval or strictly to its right. -/
theorem cut_dichotomy (a k : ℕ) (e : Span) (left : a ≤ e.1)
    (c : compat (a,k) e) (maximal : e.1 = a → e.2 ≤ k) :
    e.2 ≤ k ∨ k < e.1 := by
  rcases c with h|h|⟨h1,h2⟩|⟨h1,h2⟩
  · exact Or.inr h
  · by_cases hka : a ≤ k <;> omega
  · exact Or.inl h2
  · exact Or.inl (maximal (by omega))

theorem forced_whole (B : Finset Span) (w : Span → ℕ)
    (pos : ∀ e ∈ B, 0 < w e) (a b : ℕ) (edge : (a,b) ∈ B)
    (H : Finset Span) (best : H ∈ bestSets B w a b) : (a,b) ∈ H := by
  classical
  simp only [bestSets, Finset.mem_filter] at best
  have member := best.1
  simp only [feasible, Finset.mem_filter, Finset.mem_powerset] at member
  by_contra absent
  have bounds : ∀ e ∈ H, a ≤ e.1 ∧ e.2 ≤ b := by
    intro e he
    exact (Finset.mem_filter.mp (member.1 he)).2
  have ok : insert (a,b) H ∈ feasible B a b := by
    simp only [feasible, Finset.mem_filter, Finset.mem_powerset]
    constructor
    · exact Finset.insert_subset (Finset.mem_filter.mpr ⟨edge, le_rfl, le_rfl⟩) member.1
    · intro i hi j hj
      rcases Finset.mem_insert.mp hi with rfl|hi <;> rcases Finset.mem_insert.mp hj with rfl|hj
      · exact Or.inr (Or.inr (Or.inl ⟨le_rfl,le_rfl⟩))
      · exact Or.inr (Or.inr (Or.inl (bounds j hj)))
      · exact Or.inr (Or.inr (Or.inr (bounds i hi)))
      · exact member.2 i hi j hj
  have upper : score w (insert (a,b) H) ≤ optimum B w a b := Finset.le_sup ok
  have add : score w (insert (a,b) H) = w (a,b) + score w H := Finset.sum_insert absent
  rw [add, best.2] at upper
  have := pos _ edge
  omega

theorem value_rec (B : Finset Span) (w : Span → ℕ) (ok : ∀ e ∈ B, valid e)
    (pos : ∀ e ∈ B, 0 < w e) (a b : ℕ) (hab : a ≤ b) :
    optimum B w a b = whole B w a b + bestChild B w a b := by
  -- Strip the forced outer block using forced_whole. Classify the remainder
  -- by its longest proper block at a. cut_dichotomy partitions every other
  -- member; conversely the disjoint union at a recorded endpoint is feasible.
  sorry

theorem table_correct (B : Finset Span) (w : Span → ℕ) (ok : ∀ e ∈ B, valid e)
    (pos : ∀ e ∈ B, 0 < w e) (fuel a b : ℕ) (depth : b+1-a ≤ fuel) :
    table B w fuel a b = optimum B w a b := by
  classical
  have empty : ∀ x y, y < x → optimum B w x y = 0 := by
    intro x y hy
    have no : available B x y = ∅ := by
      ext e
      simp only [available, Finset.mem_filter, Finset.notMem_empty, iff_false]
      rintro ⟨he,hx,hz⟩
      have hv := ok e he
      unfold valid at hv
      omega
    simp [optimum, feasible, no, laminar, score]
  induction fuel generalizing a b with
  | zero =>
    have h : b < a := by omega
    simp [table, empty _ _ h]
  | succ n ih =>
    by_cases h : b < a
    · simp [table, h, empty _ _ h]
    · have ha : a ≤ b := by omega
      rw [value_rec B w ok pos a b ha]
      simp only [table, if_neg h, bestChild]
      rw [ih (a+1) b (by omega)]
      congr 2
      apply Finset.sup_congr rfl
      intro k hk
      have hk' := Finset.mem_filter.mp hk
      have hkb := Finset.mem_range.mp hk'.1
      have hak := ok (a,k) hk'.2
      unfold valid at hak
      rw [ih a k (by omega), ih (k+1) b (by omega)]

theorem count_rec (B : Finset Span) (w : Span → ℕ) (ok : ∀ e ∈ B, valid e)
    (pos : ∀ e ∈ B, 0 < w e) (a b : ℕ) (hab : a ≤ b) :
    let d := optimum B w
    let c := countSets B w
    let v := bestChild B w a b
    c a b = (if d (a+1) b = v then c (a+1) b else 0) +
      (ends B a b).sum (fun k => if d a k + d (k+1) b = v
        then c a k * c (k+1) b else 0) := by
  -- The skip class and each split class are disjoint by the longest block.
  -- For a maximizing split, restriction to the two child ranges gives the
  -- inverse of union (with the outer block restored when present).
  sorry

theorem marginal (B : Finset Span) (w : Span → ℕ) (ok : ∀ e ∈ B, valid e)
    (pos : ∀ e ∈ B, 0 < w e) (a b : ℕ) (hab : a ≤ b)
    (e : Span) (mem : e ∈ available B a b) :
    ((bestSets B w a b).filter fun H => e ∈ H).card =
      contexts B w e (b-a+1) a b * countSets B w e.1 e.2 := by
  -- Induct on range length using the disjoint-bijection proof of count_rec.
  -- A split contributes occurrence in one child times every sibling choice.
  -- At the marked state forced_whole makes every local solution admissible.
  sorry

theorem table_bound (n m t : ℕ) (hn : t ≤ n) (hm : t ≤ 2*m) :
    t*t + t*m ≤ 3*(n*m) := by
  calc
    t*t + t*m ≤ n*(2*m) + n*m := Nat.add_le_add (Nat.mul_le_mul hn hm)
      (Nat.mul_le_mul_right m hn)
    _ = 3*(n*m) := by ring

end SiteConsistency
