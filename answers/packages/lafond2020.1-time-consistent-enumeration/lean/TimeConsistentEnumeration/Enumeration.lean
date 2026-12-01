import TimeConsistentEnumeration.Defs

namespace TimeConsistentEnumeration

variable {A : Type*} [DecidableEq A]

theorem hasCompletion_zero (alphabet : Finset A) (accept : List A → Prop) (p : List A) :
    HasCompletion alphabet accept p 0 ↔ accept p := by
  constructor
  · rintro ⟨s,hs,_,h⟩
    have he : s = [] := List.length_eq_zero_iff.mp hs
    simpa [he] using h
  · intro h
    exact ⟨[], rfl, by simp, by simpa using h⟩

/-- The pruned traversal returns exactly all accepted suffixes of the required
    length. The oracle contract is a decision problem, not an enumeration
    assumption; for species trees it is supplied by triple conditioning and
    the published GTC algorithm. -/
theorem pruned_correct (alphabet : Finset A) (accept : List A → Prop)
    (possible : List A → ℕ → Bool)
    (horacle : ∀ p n, possible p n = true ↔ HasCompletion alphabet accept p n)
    (n : ℕ) (p s : List A) :
    s ∈ pruned alphabet possible n p ↔
      s.length = n ∧ (∀ a ∈ s, a ∈ alphabet) ∧ accept (p ++ s) := by
  induction n generalizing p s with
  | zero =>
    by_cases hp : possible p 0 = true
    · have ha : accept p := (hasCompletion_zero alphabet accept p).mp ((horacle p 0).mp hp)
      simp only [pruned, hp, ↓reduceIte, Finset.mem_singleton]
      constructor
      · intro hs
        subst s
        exact ⟨rfl, by simp, by simpa using ha⟩
      · rintro ⟨hs,_,_⟩
        exact List.length_eq_zero_iff.mp hs
    · simp only [pruned, hp, Bool.false_eq_true, ↓reduceIte, Finset.notMem_empty, false_iff]
      rintro ⟨hs,hw,ha⟩
      exact hp ((horacle p 0).mpr ⟨s,hs,hw,ha⟩)
  | succ n ih =>
    by_cases hp : possible p (n+1) = true
    · simp only [pruned, hp, ↓reduceIte, Finset.mem_biUnion, Finset.mem_image]
      constructor
      · rintro ⟨a,ha,t,ht,rfl⟩
        rcases (ih (p ++ [a]) t).mp ht with ⟨hlen,hw,hacc⟩
        refine ⟨by simpa using congrArg Nat.succ hlen, ?_, ?_⟩
        · intro b hb
          rcases List.mem_cons.mp hb with h | h
          · simpa [h] using ha
          · exact hw b h
        · simpa [List.append_assoc] using hacc
      · rintro ⟨hlen,hw,hacc⟩
        cases s with
        | nil => simp at hlen
        | cons a t =>
          have htlen : t.length = n := by simpa using hlen
          refine ⟨a, hw a (by simp), t, ?_, rfl⟩
          apply (ih (p ++ [a]) t).mpr
          exact ⟨htlen, fun b hb => hw b (by simp [hb]), by simpa [List.append_assoc] using hacc⟩
    · simp only [pruned, hp, Bool.false_eq_true, ↓reduceIte, Finset.notMem_empty, false_iff]
      rintro ⟨hlen,hw,hacc⟩
      exact hp ((horacle p (n+1)).mpr ⟨s,hlen,hw,hacc⟩)

/-- A streamed output belongs to only one first-symbol branch. -/
theorem distinct_prefix_branches (a b : A) (ha : a ≠ b) (xs ys : Finset (List A)) :
    Disjoint (xs.image (List.cons a)) (ys.image (List.cons b)) := by
  apply Finset.disjoint_left.mpr
  intro s hs ht
  rcases Finset.mem_image.mp hs with ⟨x,hx,hax⟩
  rcases Finset.mem_image.mp ht with ⟨y,hy,hby⟩
  exact ha (List.cons.inj (hax.trans hby.symm)).1

/-- Every node retained by the oracle has an accepted completion, which is
    the property used in the delay argument. -/
theorem retained_node_has_output (alphabet : Finset A) (accept : List A → Prop)
    (possible : List A → ℕ → Bool)
    (horacle : ∀ p n, possible p n = true ↔ HasCompletion alphabet accept p n)
    {p : List A} {n : ℕ} (hp : possible p n = true) :
    (pruned alphabet possible n p).Nonempty := by
  rcases (horacle p n).mp hp with ⟨s,hlen,hw,ha⟩
  exact ⟨s,(pruned_correct alphabet accept possible horacle n p s).mpr ⟨hlen,hw,ha⟩⟩

end TimeConsistentEnumeration
