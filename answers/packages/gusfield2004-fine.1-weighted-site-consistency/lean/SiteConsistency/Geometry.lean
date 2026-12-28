module
public import SiteConsistency.Defs
public noncomputable section
namespace SiteConsistency

/-- Formal part of `interval`: oriented arm tails. -/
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

/-- Formal part of `interval`: common row order. -/
theorem gain_interval {α : Type} {n : Net α} {s : List α} (h : Gain n s) :
    contiguous s n.order := by
  apply Gain.rec (motive_1 := fun n s _ => contiguous s n.order)
    (motive_2 := fun a s _ => contiguous s a.down ∧ contiguous s a.up) (t := h)
  · intro n; exact ⟨[],n.order,by simp⟩
  · intro n; exact ⟨[],[],by simp⟩
  · intro l s r g ih; simpa [Net.order] using extend [] r.order ih
  · intro r s l g ih; simpa [Net.order] using extend l.order [] ih
  · intro b s l r g ih; exact extend l.down r.up ih
  · intro l s r b g ih
    simpa [Net.order,List.append_assoc] using extend [] (b.order++r.up) ih.1
  · intro r s l b g ih
    simpa [Net.order,List.append_assoc] using extend (l.down++b.order) [] ih.2
  · intro l a r b keep ht
    obtain ⟨x,y,hx,hy⟩ := tail_order ht
    cases keep
    · exact ⟨x,b.order++r.up,by simp [Net.order,hx,List.append_assoc]⟩
    · exact ⟨x,r.up,by simp [Net.order,hx,List.append_assoc]⟩
  · intro r a l b keep ht
    obtain ⟨x,y,hx,hy⟩ := tail_order ht
    cases keep
    · exact ⟨l.down++b.order,y,by simp [Net.order,hy,List.append_assoc]⟩
    · exact ⟨l.down,y,by simp [Net.order,hy,List.append_assoc]⟩
  · intro t s a g ih
    exact ⟨by simpa [Arm.down] using extend [] a.down ih,
      by simpa [Arm.up] using extend a.up [] ih⟩
  · intro a s t g ih
    exact ⟨by simpa [Arm.down] using extend t.order [] ih.1,
      by simpa [Arm.up] using extend [] t.order ih.2⟩

/-- Formal part of `interval`: embedded arm subtrees. -/
theorem arm_interval {α : Type} {a : Arm α} {s : List α} (h : ArmGain a s) :
    contiguous s a.down ∧ contiguous s a.up := by
  apply ArmGain.rec (motive_1 := fun n s _ => contiguous s n.order)
    (motive_2 := fun a s _ => contiguous s a.down ∧ contiguous s a.up) (t := h)
  · intro n; exact ⟨[],n.order,by simp⟩
  · intro n; exact ⟨[],[],by simp⟩
  · intro l s r g ih; simpa [Net.order] using extend [] r.order ih
  · intro r s l g ih; simpa [Net.order] using extend l.order [] ih
  · intro b s l r g ih; exact extend l.down r.up ih
  · intro l s r b g ih
    simpa [Net.order,List.append_assoc] using extend [] (b.order++r.up) ih.1
  · intro r s l b g ih
    simpa [Net.order,List.append_assoc] using extend (l.down++b.order) [] ih.2
  · intro l a r b keep ht
    obtain ⟨x,y,hx,hy⟩ := tail_order ht
    cases keep
    · exact ⟨x,b.order++r.up,by simp [Net.order,hx,List.append_assoc]⟩
    · exact ⟨x,r.up,by simp [Net.order,hx,List.append_assoc]⟩
  · intro r a l b keep ht
    obtain ⟨x,y,hx,hy⟩ := tail_order ht
    cases keep
    · exact ⟨l.down++b.order,y,by simp [Net.order,hy,List.append_assoc]⟩
    · exact ⟨l.down,y,by simp [Net.order,hy,List.append_assoc]⟩
  · intro t s a g ih
    exact ⟨by simpa [Arm.down] using extend [] a.down ih,
      by simpa [Arm.up] using extend a.up [] ih⟩
  · intro a s t g ih
    exact ⟨by simpa [Arm.down] using extend t.order [] ih.1,
      by simpa [Arm.up] using extend [] t.order ih.2⟩

/-- Formal part of `matrix`: conflict predicate. -/
theorem conflict_iff {α : Type} (A B : Set α) :
    (¬(Disjoint A B ∨ A ⊆ B ∨ B ⊆ A)) ↔
      (∃ x, x ∈ A ∧ x ∈ B) ∧ (∃ y, y ∈ A ∧ y ∉ B) ∧ (∃ z, z ∈ B ∧ z ∉ A) := by
  classical
  simp only [Set.disjoint_left, Set.subset_def]
  push Not
  aesop

/-- Formal part of `rec`: endpoint rank compression. -/
theorem endpoint_order (E : Finset ℕ) (r : ↥E → ℕ) (hr : StrictMono r)
    (a b c d : ↥E) : compat (r a,r b) (r c,r d) ↔ compat (a.val,b.val) (c.val,d.val) := by
  simp [compat, hr.lt_iff_lt, hr.le_iff_le]

/-- A compatible proper interval other than the longest one anchored at a lies
inside that longest interval or strictly to its right. Formal part of `rec`. -/
theorem cut_dichotomy (a k : ℕ) (e : Span) (left : a ≤ e.1)
    (c : compat (a,k) e) (maximal : e.1 = a → e.2 ≤ k) :
    e.2 ≤ k ∨ k < e.1 := by
  rcases c with h|h|⟨h1,h2⟩|⟨h1,h2⟩
  · exact Or.inr h
  · by_cases hka : a ≤ k <;> omega
  · exact Or.inl h2
  · exact Or.inl (maximal (by omega))

/-- Formal part of `rec`: forced positive outer block. -/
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


end SiteConsistency
