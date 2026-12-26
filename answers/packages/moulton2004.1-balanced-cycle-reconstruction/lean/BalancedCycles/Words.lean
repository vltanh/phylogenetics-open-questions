import BalancedCycles.Defs

/-! Elementary Boolean word facts used by the recursive tour construction.
`openCross` treats both endpoints as outside the cut. -/
namespace BalancedCycles

private def jump (a b : Bool) : ℕ := if a = b then 0 else 1
private def down (a b : Bool) : ℕ := if a = true ∧ b = false then 1 else 0
private def bit (a : Bool) : ℕ := if a then 1 else 0

private def chain (a : Bool) : List Bool → ℕ
  | [] => 0
  | b :: l => jump a b + chain b l

private def descents (a : Bool) : List Bool → ℕ
  | [] => 0
  | b :: l => down a b + descents b l

private def finish (a : Bool) : List Bool → Bool
  | [] => a
  | b :: l => finish b l

def cyclicCross : List Bool → ℕ
  | [] => 0
  | a :: l => chain a (l ++ [a])

def openCross (l : List Bool) : ℕ := chain false (l ++ [false])

private theorem chain_append (a : Bool) (l m : List Bool) :
    chain a (l ++ m) = chain a l + chain (finish a l) m := by
  induction l generalizing a with
  | nil => simp [chain, finish]
  | cons b l ih => simp [chain, finish, ih, Nat.add_assoc]

private theorem descents_balance (a : Bool) (l : List Bool) :
    chain a l + bit a = 2 * descents a l + bit (finish a l) := by
  induction l generalizing a with
  | nil => simp [chain, descents, finish]
  | cons b l ih =>
      have h := ih b
      cases hf : finish b l <;> cases a <;> cases b <;>
        simp [chain, descents, finish, jump, down, bit, hf] at h ⊢ <;> omega

private theorem finish_append (a : Bool) (l m : List Bool) :
    finish a (l ++ m) = finish (finish a l) m := by
  induction l generalizing a with
  | nil => rfl
  | cons b l ih => simpa [finish] using ih b

private theorem chain_const (a : Bool) (l : List Bool) (h : ∀ b ∈ l, b = a) :
    chain a l = 0 ∧ finish a l = a := by
  induction l with
  | nil => simp [chain, finish]
  | cons b l ih =>
      have hb : b = a := h b (by simp)
      subst b
      obtain ⟨hc, hf⟩ := ih (by simpa using h)
      simpa [chain, jump, finish, hc, hf]

@[simp] theorem openCross_nil : openCross [] = 0 := by
  simp [openCross, chain, jump]

@[simp] theorem cyclicCross_nil : cyclicCross [] = 0 := rfl

@[simp] theorem cyclicCross_singleton (a : Bool) : cyclicCross [a] = 0 := by
  simp [cyclicCross, chain, jump]

theorem cyclicCross_const (l : List Bool) (a : Bool) (h : ∀ b ∈ l, b = a) :
    cyclicCross l = 0 := by
  cases l with
  | nil => rfl
  | cons b l =>
      have hb := h b (by simp)
      subst b
      apply (chain_const a (l ++ [a]) ?_).1
      intro x hx
      rcases List.mem_append.mp hx with hxl | hxa
      · exact h x (List.mem_cons_of_mem _ hxl)
      · simpa using hxa

theorem openCross_false (l : List Bool) (h : ∀ b ∈ l, b = false) :
    openCross l = 0 := by
  exact (chain_const false (l ++ [false]) (by simpa using h)).1

theorem openCross_true (l : List Bool) (h : ∀ b ∈ l, b = true) :
    openCross l = if l = [] then 0 else 2 := by
  cases l with
  | nil => rfl
  | cons a l =>
      have ha := h a (by simp)
      subst a
      obtain ⟨hc, hf⟩ := chain_const true l (by simpa using h)
      simp [openCross, chain, chain_append, hc, hf, jump]

private theorem chain_false_suffix (a : Bool) (l m : List Bool)
    (hm : ∀ b ∈ m, b = false) :
    chain a (l ++ m ++ [false]) = chain a (l ++ [false]) := by
  induction l generalizing a with
  | nil =>
      cases m with
      | nil => rfl
      | cons b m =>
          have hb := hm b (by simp)
          subst b
          have hc : chain false (m ++ [false]) = 0 :=
            (chain_const false (m ++ [false]) (by simpa using hm)).1
          simp [chain, hc]
  | cons b l ih => simpa [chain] using congrArg (fun z => jump a b + z) (ih b)

theorem openCross_append_false (l m : List Bool) (hm : ∀ b ∈ m, b = false) :
    openCross (l ++ m) = openCross l := by
  simpa [openCross, List.append_assoc] using chain_false_suffix false l m hm

theorem openCross_false_append (l m : List Bool) (hl : ∀ b ∈ l, b = false) :
    openCross (l ++ m) = openCross m := by
  obtain ⟨hc, hf⟩ := chain_const false l hl
  simp [openCross, List.append_assoc, chain_append, hc, hf]

private theorem cyclicCross_rotate (a : Bool) (l : List Bool) :
    cyclicCross (a :: l) = cyclicCross (l ++ [a]) := by
  cases l with
  | nil => rfl
  | cons b l =>
      simp only [cyclicCross, List.cons_append, chain, chain_append,
        finish_append, finish]
      omega

theorem cyclicCross_append_comm (l m : List Bool) :
    cyclicCross (l ++ m) = cyclicCross (m ++ l) := by
  induction l generalizing m with
  | nil => simp
  | cons a l ih =>
      rw [List.cons_append, cyclicCross_rotate, List.append_assoc, ih]
      simp [List.append_assoc]

theorem cyclicCross_append_false (l m : List Bool) (hm0 : m ≠ [])
    (hm : ∀ b ∈ m, b = false) :
    cyclicCross (l ++ m) = openCross l := by
  rw [cyclicCross_append_comm]
  cases m with
  | nil => contradiction
  | cons b m =>
      have hb := hm b (by simp)
      subst b
      obtain ⟨hc, hf⟩ := chain_const false m (by simpa using hm)
      simp [cyclicCross, openCross, List.cons_append, List.append_assoc,
        chain_append, hc, hf]

theorem cyclicCross_false_append (l m : List Bool) (hl0 : l ≠ [])
    (hl : ∀ b ∈ l, b = false) :
    cyclicCross (l ++ m) = openCross m := by
  rw [cyclicCross_append_comm]
  exact cyclicCross_append_false m l hl0 hl

theorem cyclicCross_zero_or_two_le (l : List Bool) :
    cyclicCross l = 0 ∨ 2 ≤ cyclicCross l := by
  cases l with
  | nil => exact Or.inl rfl
  | cons a l =>
      have h := descents_balance a (l ++ [a])
      simp only [finish_append, finish] at h
      change chain a (l ++ [a]) = 0 ∨ 2 ≤ chain a (l ++ [a])
      omega

private theorem chain_zero_const (a : Bool) (l : List Bool) (h : chain a l = 0) :
    ∀ b ∈ l, b = a := by
  induction l generalizing a with
  | nil => simp
  | cons b l ih =>
      have hab : a = b := by
        by_contra hn
        simp [chain, jump, hn] at h
      have ht : chain b l = 0 := by simpa [chain, jump, hab] using h
      intro c hc
      rcases List.mem_cons.mp hc with rfl | hc
      · exact hab.symm
      · exact (ih b ht c hc).trans hab.symm

theorem cyclicCross_zero_uniform (l : List Bool) (h : cyclicCross l = 0) :
    (∀ b ∈ l, b = false) ∨ (∀ b ∈ l, b = true) := by
  cases l with
  | nil => exact Or.inl (by simp)
  | cons a l =>
      have hc := chain_zero_const a (l ++ [a]) h
      cases a
      · exact Or.inl (by simpa using hc)
      · exact Or.inr (by simpa using hc)

theorem cyclicCross_eq_countP {α : Type*} (b : α → Bool) (l : List α) :
    cyclicCross (l.map b) = (tourArcs l).countP (fun a => xor (b a.1) (b a.2)) := by
  cases l with
  | nil => rfl
  | cons a l =>
      simp only [tourArcs, List.map_cons, cyclicCross, List.map_append, List.map_singleton]
      have aux : ∀ (x : α) (xs : List α) (y : α),
          chain (b x) (xs.map b ++ [b y]) =
            ((x :: xs).zip (xs ++ [y])).countP (fun z => xor (b z.1) (b z.2)) := by
        intro x xs
        induction xs generalizing x with
        | nil => intro y; cases hx : b x <;> cases hy : b y <;> simp [chain, jump, hx, hy]
        | cons z xs ih =>
            intro y
            simp only [List.map_cons, List.cons_append, List.zip_cons_cons, List.countP_cons,
              chain]
            rw [ih z y]
            cases hx : b x <;> cases hz : b z <;> simp [jump, hx, hz, Nat.add_comm]
      exact aux a l a

end BalancedCycles
