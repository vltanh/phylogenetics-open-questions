module

public import EditRadius.Certificate

@[expose] public noncomputable section

namespace EditRadius

open Finset

theorem exact_extremes (f : List Word) (m M : ℕ)
    (bounds : ∀ w ∈ f, m ≤ w.length ∧ w.length ≤ M)
    (lo : ∃ w ∈ f, w.length = m) (hi : ∃ w ∈ f, w.length = M) :
    Insertion.shortestLength f = m ∧ (Insertion.anchor f).length = M := by
  obtain ⟨v,hv,ev⟩ := lo
  obtain ⟨u,hu,eu⟩ := hi
  have hn : f ≠ [] := by rintro rfl; contradiction
  have ha := bounds _ (Insertion.anchor_mem hn)
  constructor
  · refine Nat.le_antisymm ((Insertion.minimum_le hv).trans_eq ev) ?_
    suffices aux : ∀ (l : List Word) (n : ℕ), m ≤ n → (∀ w ∈ l, m ≤ w.length) →
        m ≤ l.foldl (fun k w => min k w.length) n from
      aux f _ ha.1 fun w hw => (bounds w hw).1
    intro l
    induction l with
    | nil => exact fun _ h _ => h
    | cons w l ih =>
      intro n h le
      rw [List.foldl_cons]
      exact ih _ (le_min h (le w List.mem_cons_self)) fun x hx => le x (List.mem_cons_of_mem _ hx)
  refine Nat.le_antisymm ha.2 ?_
  let pick := fun a w : Word => if a.length < w.length then w else a
  have aux (l : List Word) (a : Word) (p : M ≤ a.length ∨ u ∈ l) :
      M ≤ (l.foldl pick a).length := by
    induction l generalizing a with
    | nil => exact p.resolve_right (by simp)
    | cons w l ih =>
      rw [List.foldl_cons]
      apply ih
      rw [List.mem_cons] at p
      unfold pick
      split <;> rcases p with h|(rfl|h) <;> first | exact .inr h | left; omega
  exact aux f [] (.inr hu)

/-- **Corollary 16** (`cor:insert`). A failed length cap has a failing sublist bounded by the direct insertion tree and its anchor. -/
theorem insertion_obstruction (f : List Word) (m M L : ℕ)
    (bounds : ∀ w ∈ f, m ≤ w.length ∧ w.length ≤ M)
    (lo : ∃ w ∈ f, w.length = m) (hi : ∃ w ∈ f, w.length = M) (fit : M ≤ L)
    (no : ¬ ∃ X : Word, X.length ≤ L ∧ ∀ w ∈ f, w.Sublist X) :
    ∃ g : List Word, g.Sublist f ∧ (¬ ∃ X : Word, X.length ≤ L ∧ ∀ w ∈ g, w.Sublist X) ∧
      g.length ≤ 1 + ((List.range (L-M+1)).map fun i => (L-m+1)^i).sum := by
  obtain ⟨small,large⟩ := exact_extremes f m M bounds lo hi
  have ne : f ≠ [] := by rintro rfl; simp at lo
  obtain ⟨g,s,bad,size⟩ := Insertion.small_obstruction f L ne (large.trans_le fit) no
  rw [small,large] at size
  exact ⟨g,s,bad,size⟩

end EditRadius
