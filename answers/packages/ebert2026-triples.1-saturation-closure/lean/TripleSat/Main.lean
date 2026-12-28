module

public import TripleSat.Defs

@[expose] public section

namespace TripleSat

variable {n : ℕ} {B Q M : Rel n} {F : Set (Triple n)}

private theorem support_mono {A D : Rel n} (h : Incl A D) {p : Pair n}
    (hp : Support A p) : Support D p := by
  obtain ⟨q, hq | hq⟩ := hp
  · exact ⟨q, Or.inl (h _ _ hq)⟩
  · exact ⟨q, Or.inr (h _ _ hq)⟩

private theorem cl_ext (A : Rel n) : Incl A (cl A) := by
  intro p q hp D hD
  exact hD.1 p q hp

private theorem cl_mono {A D : Rel n} (h : Incl A D) : Incl (cl A) (cl D) := by
  intro p q hp T hT
  apply hp T
  exact ⟨fun u v huv => hT.1 u v (h u v huv), hT.2.1, hT.2.2.1,
    fun u hu => hT.2.2.2.1 u (support_mono h hu), hT.2.2.2.2⟩

private theorem cl_trans (A : Rel n) : Trans (cl A) := by
  intro p q r hp hq D hD
  exact hD.2.1 p q r (hp D hD) (hq D hD)

/-- Ebert et al., Theorem 3.3. Closure introduces no support beyond the original pairs
and the singleton pairs, so every cover of the seed also covers its closure. -/
private theorem cl_idem (A : Rel n) : cl (cl A) = cl A := by
  let allowed (p : Pair n) : Prop := Support A p ∨ ∃ a : Fin n, p = s(a,a)
  let rectangle : Rel n := fun p q => allowed p ∧ allowed q
  have rectangleCovers : Covers A rectangle := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro p q h
      exact ⟨Or.inl ⟨q, Or.inl h⟩, Or.inl ⟨p, Or.inr h⟩⟩
    · intro _ _ _ hpq hqr
      exact ⟨hpq.1, hqr.2⟩
    · intro a b _ _ p hab hcp _
      obtain ⟨_, h | h⟩ := hab
      · exact ⟨h.1, hcp.2⟩
      · exact ⟨h.2, hcp.2⟩
    · intro p hp
      exact ⟨Or.inl hp, Or.inl hp⟩
    · intro a
      exact ⟨Or.inr ⟨a, rfl⟩, Or.inr ⟨a, rfl⟩⟩
  have closureSupport (p : Pair n) (hp : Support (cl A) p) : allowed p := by
    obtain ⟨q, h | h⟩ := hp
    · exact (h rectangle rectangleCovers).1
    · exact (h rectangle rectangleCovers).2
  funext p q
  apply propext
  refine ⟨?_, cl_ext (cl A) p q⟩
  intro hp D hD
  apply hp D
  refine ⟨fun u v h => h D hD, hD.2.1, hD.2.2.1, ?_, hD.2.2.2.2⟩
  intro u hu
  rcases closureSupport u hu with hue | ⟨a, rfl⟩
  · exact hD.2.2.2.1 u hue
  · exact hD.2.2.2.2 a

private theorem stop_stable (htr : Trans Q) (stop : ∀ t ∈ F, ¬ enabled Q t) :
    stable Q F := by
  classical
  intro t ht h
  by_cases h₁ : Q (outer₁ t) (low t)
  · exact ⟨h₁, htr _ _ _ h.2.2.2 h₁⟩
  by_cases h₂ : Q (outer₂ t) (low t)
  · exact ⟨htr _ _ _ h.2.2.1 h₂, h₂⟩
  exact False.elim (stop t ht ⟨h, h₁, h₂⟩)

private theorem run_below (r : Run B F Q) (h : Model B F M) : Incl Q M := by
  have close : ∀ {A : Rel n}, Incl A M → Incl (cl A) M := by
    intro A hA
    simpa only [h.2.1] using cl_mono hA
  induction r with
  | start => exact close h.1
  | fire _ t ht he ih =>
    have pre := he.1
    have hM : premise M t :=
      ⟨ih _ _ pre.1, ih _ _ pre.2.1, ih _ _ pre.2.2.1, ih _ _ pre.2.2.2⟩
    obtain ⟨h₁,h₂⟩ := h.2.2 t ht hM
    apply close
    intro p q hp
    rcases hp with hp | ⟨(rfl | rfl), rfl⟩
    · exact ih _ _ hp
    · exact h₁
    · exact h₂

private theorem run_contains (r : Run B F Q) : Incl B Q := by
  induction r with
  | start => exact cl_ext B
  | fire _ t _ _ ih =>
    intro p q hp
    exact cl_ext _ p q (Or.inl (ih p q hp))

/-- Theorem 1. Every endpoint is the least jointly closed extension, for any seed. -/
theorem least_final (h : Final B F Q) :
    Model B F Q ∧ ∀ D, Model B F D → Incl Q D := by
  obtain ⟨r, stop⟩ := h
  have closed : cl Q = Q := by cases r <;> apply cl_idem
  have tr : Trans Q := by simpa only [closed] using cl_trans Q
  exact ⟨⟨run_contains r, closed, stop_stable tr stop⟩, fun _ m => run_below r m⟩

/-- Corollary 2. The two endpoints in the question after Remark 3 are equal. -/
theorem order_independent (R F : Set (Triple n)) (Q T : Rel n)
    (q : Final (seed R) F Q) (t : Final (seed R) F T) : Q = T := by
  obtain ⟨hq, hqm⟩ := least_final q
  obtain ⟨ht, htm⟩ := least_final t
  funext p s
  exact propext ⟨hqm T ht p s, htm Q hq p s⟩

end TripleSat
