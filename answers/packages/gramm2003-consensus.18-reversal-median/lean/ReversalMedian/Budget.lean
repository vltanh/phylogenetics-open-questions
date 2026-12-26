module
public import ReversalMedian.Retraction
public section
namespace ReversalMedian

theorem boundary_card (x y : Word) : (boundary x y).card ≤ 1 := by
  unfold boundary
  split <;> simp

theorem edges_append (x y : Word) :
    edges (x ++ y) = edges x ∪ edges y ∪ boundary x y := by
  induction x with
  | nil => simp [edges,boundary]
  | cons a xs ih =>
    cases xs with
    | nil => simp [edges,boundary,Finset.union_comm]
    | cons b bs =>
      simp only [List.cons_append, edges] at ih ⊢
      rw [show boundary [a] (b :: (bs ++ y)) = boundary [a] (b :: bs) from rfl, ih]
      simp [boundary,Finset.union_assoc]

theorem edges_invert (x : Word) : edges (invert x) = edges x := by
  induction x with
  | nil => rfl
  | cons a xs ih =>
    rw [invert_cons]
    change edges (invert xs ++ [-a]) = boundary [a] xs ∪ edges xs
    rw [edges_append, ih]
    have hb : boundary (invert xs) [-a] = boundary [a] xs := by
      cases xs with
      | nil => rfl
      | cons b bs => simp [invert, boundary, edge, Sym2.eq_swap]
    rw [hb, show edges [-a] = ∅ from rfl]
    simp [Finset.union_comm]

/-- Lemma 2. A signed reversal destroys at most two internal adjacencies. -/
theorem step_breaks {x y : Word} (p : Step x y) : (edges x \ edges y).card ≤ 2 := by
  obtain ⟨a,b,c,rfl,rfl⟩ := p
  have hs : (edges (a ++ b ++ c) \ edges (a ++ invert b ++ c)) ⊆
      boundary a b ∪ boundary (a ++ b) c := by
    simp only [edges_append, edges_invert]
    intro t h
    simp only [Finset.mem_sdiff, Finset.mem_union] at *
    tauto
  have hc := Finset.card_le_card hs
  have hu := Finset.card_union_le (boundary a b) (boundary (a ++ b) c)
  have h1 := boundary_card a b
  have h2 := boundary_card (a ++ b) c
  omega

theorem step_symm {x y : Word} (h : Step x y) : Step y x := by
  obtain ⟨a,b,c,rfl,rfl⟩ := h
  exact ⟨a,invert b,c,rfl,by rw [invert_invert]⟩

theorem diff_triangle (a b c : Finset (Sym2 ℤ)) :
    (a \ c).card ≤ (a \ b).card + (b \ c).card := by
  apply le_trans _ (Finset.card_union_le (a \ b) (b \ c))
  apply Finset.card_le_card
  intro t h
  simp only [Finset.mem_union, Finset.mem_sdiff] at *
  tauto

theorem path_breaks {c : ℕ} {x y : Word} (p : Path c x y) :
    (edges x \ edges y).card ≤ 2*c ∧ (edges y \ edges x).card ≤ 2*c := by
  induction p with
  | nil => simp
  | @cons x y z c h _ ih =>
    have a := step_breaks h
    have b := step_breaks (step_symm h)
    have j := diff_triangle (edges x) (edges y) (edges z)
    have k := diff_triangle (edges z) (edges y) (edges x)
    omega

theorem star_breaks {t : ℕ} {x : Word} {xs : List Word} (p : Star x xs t) :
    (missing (edges x) xs).card ≤ 2*t := by
  induction p with
  | nil => simp [missing]
  | cons h _ ih =>
    apply le_trans (Finset.card_union_le _ _)
    have hh := (path_breaks h).1
    omega

theorem transfer_missing (a b : Finset (Sym2 ℤ)) (xs : List Word) :
    missing a xs ⊆ (a \ b) ∪ missing b xs := by
  intro e
  induction xs with
  | nil => simp [missing]
  | cons x xs ih =>
    simp only [missing,Finset.mem_union,Finset.mem_sdiff] at *
    tauto

/-- Theorem 3. At most 2d of the reference adjacencies can be absent from another input. -/
theorem reference_breaks (x : Word) (xs : List Word) (d : ℕ)
    (p : Feasible (x::xs) d) : (missing (edges x) xs).card ≤ 2*d := by
  obtain ⟨m,_,hc,star⟩ := p
  cases star with
  | cons h hs =>
    have tr := Finset.card_le_card (transfer_missing (edges x) (edges m) xs)
    have hu := Finset.card_union_le (edges x \ edges m) (missing (edges m) xs)
    have h1 := (path_breaks h).2
    have h2 := star_breaks hs
    omega

theorem zero_path {m x : Word} (p : Path 0 m x) : m=x := by cases p; rfl

theorem cost_or_input {m : Word} {xs : List Word} {d : ℕ} (p : Star m xs d) :
    xs.length ≤ d ∨ m ∈ xs := by
  induction p with
  | nil => simp
  | @cons x xs c t hx _ ih =>
    rcases ih with h | h
    · by_cases hz : c=0
      · subst c; exact Or.inr (List.mem_cons.mpr (Or.inl (zero_path hx)))
      · left; simp; omega
    · exact Or.inr (List.mem_cons.mpr (Or.inr h))

/-- Proposition 4. A feasible center at budget d occurs among more than d inputs. -/
theorem many_inputs {m : Word} {xs : List Word} {c d : ℕ} (p : Star m xs c)
    (hc : c ≤ d) (hk : d < xs.length) : m ∈ xs := by
  rcases cost_or_input p with h | h
  · omega
  · exact h

end ReversalMedian
